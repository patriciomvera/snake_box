import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38651 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 136347495776280) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013061) (lf 9150539935839179931724) (lf 119311039013061) (lf 119311039013061)) (node (lf 13208400242012188368934) (lf 7674512144379207122956) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 1400971) (lf 100064886702104) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 7527091331768779194412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 137998105378828) (lf 14966972619) (lf 14966972619)) (node (lf 958547) (lf 6494001592850987663380) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 119856096297018) (lf 5570256915) (lf 5570256915)) (node (lf 135802505339063) (lf 918834384642506806) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967054551) (lf 138000118644778) (lf 14967054551) (lf 14967054551)) (node (lf 7986864223) (lf 8191102056431446442020) (lf 7986864223) (lf 7986864223))) (node (node (lf 981870491076804746) (lf 100059450884120) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530505150531) (lf 918844280247222336) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241869853) (lf 675614717875765256) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 7674701315354766327856) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 7822239228152575868956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 1026937270387376212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032777) (lf 7969687071156861091852) (lf 8121032777) (lf 8121032777))) (node (node (lf 7526974222789667537028) (lf 136347495104523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 900814488306450476) (lf 11879702699) (lf 11879702699)) (node (lf 14027399313) (lf 1130496975025029142) (lf 14027399313) (lf 14027399313)) (node (lf 1859763) (lf 855765300040679444) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 9329000512) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399003) (lf 8412634131997808754742) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882121) (lf 909831586185822270) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 936838889426518052) (lf 3285391) (lf 3285391))) (node (node (lf 120956816408716) (lf 125351036928024) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747322053) (lf 981901273039798336) (lf 117111747322053) (lf 117111747322053)) (node (lf 778331) (lf 7674593206973476683784) (lf 778331) (lf 778331)) (node (lf 3408183) (lf 111063023288394) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 58826892337187) (lf 963856087936139292) (lf 58826892337187) (lf 58826892337187)) (node (lf 100344827939109294114947140) (lf 137999716098084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 7010555458514021908492) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 819749699509993516) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 8043699245025388494892) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1130514567479771162) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7969786155846221561878) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1117009265149542484) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 117653516058682) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762026697) (lf 1130525566756962392) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260685) (lf 999900283486847014) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 981894675969933336) (lf 14966579355) (lf 14966579355)) (node (lf 13893181635) (lf 1117018059967332416) (lf 13893181635) (lf 13893181635)) (node (lf 778321) (lf 936849886690279432) (lf 778321) (lf 778321)) (node (lf 3473729) (lf 8191327250706466537534) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899151881) (lf 3473789) (lf 4899151881) (lf 4899151881)) (node (lf 59926672416811) (lf 8412634117704157593628) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 1130514566271811592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 5682272796012252938260) (lf 16040911023) (lf 16040911023))) (node (node (lf 401425) (lf 100064886784054) (lf 401425) (lf 401425)) (node (lf 12349489316) (lf 8486529189186280128556) (lf 12349489316) (lf 12349489316)) (node (lf 117112149942421) (lf 101166210785318) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754200477880) (lf 7010528444612839030810) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5972893705) (lf 1026906483658555416) (lf 5972893705) (lf 5972893705)) (node (lf 1441187619047702576) (lf 963886874261880890) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955624935450) (lf 5682263782215928414216) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227927) (lf 909828291207708714) (lf 3227927) (lf 3227927))) (node (node (lf 6644129827) (lf 116555346771992) (lf 6644129827) (lf 6644129827)) (node (lf 44535120437257) (lf 8486466154184659615816) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304280644) (lf 936823496263729160) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 7379472334386467536924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211803272) (lf 8486529206778466173004) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577847527) (lf 8781316788803793485836) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 9328656408) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 819749697295401004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 1130493676355878932) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 7969741118750436147220) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 7114014731) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 1026920777310011446) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038163) (lf 1130514568956166192) (lf 14967038163) (lf 14967038163)) (node (lf 210014640652382) (lf 7969759141945038684196) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1946378253) (lf 954863182198259736) (lf 1946378253) (lf 1946378253)) (node (lf 55531042086981) (lf 1026930672914726976) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 6272631650169745866760) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 8191327243009885143088) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (node (lf 3288653833) (lf 85766202408988) (lf 3288653833) (lf 3288653833)) (node (lf 927853687049044106) (lf 8412697199984778100822) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076801099) (lf 7453223273088327909388) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 139275) (lf 85771235573788) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 981879282807078956) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1130514567211335702) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 972858890352525332) (lf 958565) (lf 958565))) (node (node (lf 117108525670533) (lf 963880280748900424) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 8412670160794827784246) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 1130522266477199422) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795))) (node (node (lf 253979) (lf 109955995140120) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 1117009263874179136) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610245099727) (lf 8781397851398063046664) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359035) (lf 118759604682840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 85769021030428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 138003608412254) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941709) (lf 909828289194442764) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 94567328645164) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 1130534358689366042) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 7231979443291280621590) (lf 16577781975) (lf 16577781975))) (node (node (lf 117659959222418) (lf 125353654567012) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362592311) (lf 7114063930) (lf 4362592311) (lf 4362592311)) (node (lf 1117012018962530504) (lf 1130534363252768862) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211535) (lf 855775195645329446) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 1117002666804314136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909065) (lf 8043699260418551283784) (lf 15503909065) (lf 15503909065)) (node (lf 1859683) (lf 7231979435594699227144) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 936856481612562500) (lf 3195205) (lf 3195205)))) (node (node (node (lf 109960827576452) (lf 3383707) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055082509) (lf 8043735265026314502172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 137997836943368) (lf 1695823) (lf 1695823)) (node (lf 17248936145) (lf 7969669061156398088212) (lf 17248936145) (lf 17248936145))) (node (node (lf 11879456909) (lf 981884783653765174) (lf 11879456909) (lf 11879456909)) (node (lf 12349374612) (lf 1116987273641803820) (lf 12349374612) (lf 12349374612)) (node (lf 121510330671253) (lf 1130517866820010022) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056411) (lf 909828290133966874) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 819749693805658136) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570650179) (lf 116555346772026) (lf 5570650179) (lf 5570650179)) (node (lf 122610245066907) (lf 7010429355525432049672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 7969849217236121141290) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 1035945568885194776) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 981894677043822664) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678076773038304034852) (lf 999873891047030792) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342675)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 6912663591) (lf 8412490002516081475612) (lf 6912663591) (lf 6912663591)) (node (lf 50032947060803) (lf 9150621000632472748108) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755045) (lf 7674521151578461880332) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293082253) (lf 119856096296984) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 918828887084318764) (lf 4228259887) (lf 4228259887)) (node (lf 5436448785) (lf 138001058529300) (lf 5436448785) (lf 5436448785)) (node (lf 2056439) (lf 7969786154746709934100) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 116557561364544) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 138000521297968) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 7969786163542802956324) (lf 2105593) (lf 2105593))) (node (node (lf 4093878293) (lf 1035927976698888216) (lf 4093878293) (lf 4093878293)) (node (lf 97926681115941660810297348) (lf 954875276826345536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832853197) (lf 7674584199774221926408) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 936853188446388286) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 7046832165) (lf 963856087936090140) (lf 7046832165) (lf 7046832165)) (node (lf 44535388921925) (lf 1026938369899003990) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164705535475754) (lf 7453232280287582666764) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 385035) (lf 918820095219302428) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 1116987273641459756) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 137998776467478) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 7969732112650693017622) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 981896878281670732) (lf 1237015) (lf 1237015)) (node (lf 11584834534455803985946) (lf 8412679167994082541622) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426865689) (lf 1130534361507938372) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 7969786164642314584102) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 119852807749656) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 117654858416192) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610177982622) (lf 828759097586614280) (lf 122610177982622) (lf 122610177982622)) (node (lf 3506491) (lf 7674728344649111994430) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 96218878664867) (lf 7896107269240841109532) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886871693) (lf 1130488177992351752) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 7453367388276404027404) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 981879282806915083) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 954857686116761644) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632852) (lf 1130507971080994852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 7674728322658879438870) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13745439023113) (lf 819740897712504856) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 981894675969933370) (lf 105015575691422) (lf 105015575691422)) (node (lf 52233044189259) (lf 6051162634893771505672) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 8191327237512327004198) (lf 3326223) (lf 3326223))) (node (node (lf 532505) (lf 1026932871938015256) (lf 532505) (lf 532505)) (node (lf 117661570236610) (lf 9150503904843137646664) (lf 117661570236610) (lf 117661570236610)) (node (lf 15504023779) (lf 855758702970912776) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 972888577166475338) (lf 3408201) (lf 3408201)))) (node (node (node (lf 109960827576452) (lf 3506559) (lf 109960827576452) (lf 109960827576452)) (node (lf 90673421238059478307602444) (lf 9150539909450900865052) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 1130488178260787212) (lf 6375989323) (lf 6375989323)) (node (lf 17248690353) (lf 6272586620770541846548) (lf 17248690353) (lf 17248690353))) (node (node (lf 14027202705) (lf 9328656442) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 954863182198292534) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990909030104334484) (lf 1130534359494672422) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1711431637323710524) (lf 8191210137324945391642) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85232590957989897477251082) (lf 918828887084204056) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 117654858416186) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956933029675162) (lf 666607518621007880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326235) (lf 936842187961401386) (lf 3326235) (lf 3326235))) (node (node (lf 12013887651) (lf 1035947767908483096) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098123517960) (lf 9150611991234194735176) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 125909249589412) (lf 6051198665889813790732) (lf 125909249589412) (lf 125909249589412)) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 100067236438178) (lf 819740897981153308) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829979607107) (lf 9150548947436481200212) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047274569) (lf 828747003226963980) (lf 7047274569) (lf 7047274569))) (node (node (lf 112710479093893) (lf 7113736199) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 1026915279751823404) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 1130534358286712852) (lf 14027448521) (lf 14027448521)) (node (lf 2056419) (lf 101165002719252) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 125353654517824) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 8486403093894271664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 138003608961118) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 101166076461092) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 112155286781976) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571876035) (lf 1035940071326974016) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832738461) (lf 8781388844198808289288) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 1071961177267748926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 1333122667527847972) (lf 1116978477548388380) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 42336231399437) (lf 137997837049864) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7453250294686092181516) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590002182) (lf 1035913685531148316) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 8486403088396713525292) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 1130496975293464602) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 7969741119849947774998) (lf 974935) (lf 974935))) (node (node (lf 84023517546404981246148614) (lf 981901273039798283) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 1116992771199942710) (lf 4362575917) (lf 4362575917)) (node (lf 66526426767385) (lf 1130534361910591562) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 882806693175001126) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 136347495432216) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 119853881704512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376104025) (lf 792708308187611144) (lf 6376104025) (lf 6376104025)) (node (lf 3350935) (lf 8191264200311683235902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 95668988559498) (lf 900805694495195164) (lf 95668988559498) (lf 95668988559498)) (node (lf 130306155323533) (lf 1130500272620437512) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960527) (lf 909804097522712588) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957261) (lf 100059450884103) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 8412697176895033917484) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 137999715991588) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956299961) (lf 972859989864153110) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 48929945346057) (lf 918820090991050776) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015575691422) (lf 981896874993221690) (lf 105015575691422) (lf 105015575691422)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 7010555475006696325162) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 963886874261880856) (lf 2617548835) (lf 2617548835)) (node (lf 126458200178882) (lf 954873079279550536) (lf 126458200178882) (lf 126458200178882)) (node (lf 15504007331) (lf 882780300735184904) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 999917871512141912) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 85763786211339) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 1026906484061798428) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712335) (lf 1130507969470382092) (lf 1712335) (lf 1712335)) (node (lf 1153052362329948336) (lf 7969687075554907602964) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1812111379) (lf 116557561364538) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1035927976698921014) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856315822162) (lf 1130514568553513002) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2105581) (lf 828753601907441700) (lf 2105581) (lf 2105581))) (node (node (lf 120407060603027) (lf 1026915279751708696) (lf 120407060603027) (lf 120407060603027)) (node (lf 1859779) (lf 1117012562409111610) (lf 1859779) (lf 1859779)) (node (lf 1810525) (lf 828744803935240200) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 999892582744703018) (lf 3277089) (lf 3277089))) (node (node (lf 6778363941) (lf 125351439925272) (lf 6778363941) (lf 6778363941)) (node (lf 13490495625) (lf 8043735291414593568844) (lf 13490495625) (lf 13490495625)) (node (lf 61029942616103) (lf 828743704692031500) (lf 61029942616103) (lf 61029942616103)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 6715389547731715719196) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 963882477557563468) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911075) (lf 7969660049559096819724) (lf 16040911075) (lf 16040911075))) (node (node (lf 1663115) (lf 3892510731) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 7822239236948668891180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1130534357749841932) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 828753600833699860) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 125351036928011) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 954863182198341686) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1130534359763107882) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986864191) (lf 747687705076613156) (lf 7986864191) (lf 7986864191))) (node (node (lf 981871590588432522) (lf 100059853537304) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 954873077803057216) (lf 46734412161093) (lf 46734412161093)) (node (lf 761941) (lf 7010456377123196321800) (lf 761941) (lf 761941)) (node (lf 3424553) (lf 7969849220534656024624) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 3288653861) (lf 8043600157037493141532) (lf 3288653861) (lf 3288653861)) (node (lf 120410416455883) (lf 9150611997831264501844) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030211084363) (lf 8191048000041778364428) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7527046280383705464964) (lf 136348770959384) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 918828887084367916) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 1130500273559961622) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 7969876226739257507860) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 136347495432203) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064422427) (lf 8486421108292781178934) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106505241) (lf 1130514569895690302) (lf 48934106505241) (lf 48934106505241)) (node (lf 3318163) (lf 972867686445547556) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 126450682773528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840344261) (lf 1026937269984591936) (lf 125907840344261) (lf 125907840344261)) (node (lf 778327) (lf 7969741112153366380552) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 972891881070067792) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 981870486714056732) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 138000118751274) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 7453277316283856453644) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 94561892663307) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 8412634126500250615852) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1130517866014703642) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 855785094336987158) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782210711) (lf 119853881704459) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356244527) (lf 119852807749690) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117012018962530504) (lf 138003205652568) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293453) (lf 101166210678822) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 1026930672914726936) (lf 12819095703) (lf 12819095703)) (node (lf 14430052547) (lf 126450951569472) (lf 14430052547) (lf 14430052547)) (node (lf 761945) (lf 972878683709308936) (lf 761945) (lf 761945)) (node (lf 3522881) (lf 972881980096708670) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538124898341) (lf 8486421093999130017820) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 1130517864806744072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 6493929535256949604372) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 663569) (lf 900819990360948790) (lf 663569) (lf 663569)) (node (lf 12349489300) (lf 1026915280154820652) (lf 12349489300) (lf 12349489300)) (node (lf 121510599237829) (lf 138001058676774) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315055288) (lf 7674611231267590848538) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269787) (lf 1035913683047514136) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 981901273039798330) (lf 1597507) (lf 1597507)) (node (lf 12765561280206010400794) (lf 6124985639985762959368) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277079) (lf 972878685991010346) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 1117009263874179096) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 963880278534307912) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678076773038304280612) (lf 8191327221019652587528) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1026932872340865100) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 5682272791614206427148) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 109960491499544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1130494775867523092) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 747678908983590932) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 9329000506) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1035927976698970166) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 1130517867491098672) (lf 14430134423) (lf 14430134423)) (node (lf 210014640652350) (lf 765702103586127908) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6241361947) (lf 963870381587218456) (lf 6241361947) (lf 6241361947)) (node (lf 55530505150469) (lf 1035937872303685696) (lf 55530505150469) (lf 55530505150469)) (node (lf 6241820701) (lf 6493992579054663139336) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 972874283515314224) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873787397950750852) (lf 3359083) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7046832167) (lf 900805692213379100) (lf 7046832167) (lf 7046832167)) (node (lf 981897982156300426) (lf 8486484176279750525014) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030076604459) (lf 7969732107153134878732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 85766202163211) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 1026915279751872556) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1130517865746268182) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 999880488116797460) (lf 958549) (lf 958549))) (node (node (lf 14295474325) (lf 981894679258415176) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 954863183674900534) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 1130525565012131902) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 7453250308979743342630) (lf 3547567) (lf 3547567))) (node (node (lf 253975) (lf 112155286831128) (lf 253975) (lf 253975)) (node (lf 125907571875973) (lf 981902372551442496) (lf 125907571875973) (lf 125907571875973)) (node (lf 122610245099679) (lf 6494019600652427411464) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391803) (lf 1071975470918910040) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1116978477548437532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 1130480481410842632) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 972878683977744396) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 900814492802809900) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 7896161321232462676012) (lf 3691405347) (lf 3691405347)) (node (lf 46734814781461) (lf 1130494776941264932) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 7969849206241004863510) (lf 16577781943) (lf 16577781943))) (node (node (lf 117659959279767) (lf 1117018061242564708) (lf 117659959279767) (lf 117659959279767)) (node (lf 34638576148527) (lf 136347495432250) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354006221000) (lf 138004682096744) (lf 136354006221000) (lf 136354006221000)) (node (lf 3244303) (lf 7674728331454972461094) (lf 3244303) (lf 3244303))) (node (node (lf 4362313753) (lf 954875276826345496) (lf 4362313753) (lf 4362313753)) (node (lf 14430101699) (lf 8412634141893413404744) (lf 14430101699) (lf 14430101699)) (node (lf 6913040483) (lf 7674701293364533772296) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 972885278631592004) (lf 3227973) (lf 3227973)))) (node (node (node (lf 109960827576452) (lf 3408255) (lf 109960827576452) (lf 109960827576452)) (node (lf 90673421238059478307651620) (lf 8412670146501176623132) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465227) (lf 1130534357481406472) (lf 5436465227) (lf 5436465227)) (node (lf 17248936113) (lf 675621314945531924) (lf 17248936113) (lf 17248936113))) (node (node (lf 14026940557) (lf 1026920779927552054) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 100059853570102) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 1130522264866586662) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 893021) (lf 972878684917268506) (lf 893021) (lf 893021))) (node (node (lf 50031738707987) (lf 94561892663320) (lf 50031738707987) (lf 50031738707987)) (node (lf 6644392003) (lf 1117009263874179130) (lf 6644392003) (lf 6644392003)) (node (lf 122610245001371) (lf 7453151213295266594824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 8191210146121038413866) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 117654858416152) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 9150566955237920948296) (lf 48933703852041) (lf 48933703852041)) (node (lf 125909316706469) (lf 1071931485487693832) (lf 125909316706469) (lf 125909316706469)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8486276978811053899804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829040083011) (lf 1117004865827848268) (lf 58829040083011) (lf 58829040083011)) (node (lf 7047274597) (lf 6051225687487578062860) (lf 7047274597) (lf 7047274597))) (node (node (lf 112710479126669) (lf 125353654517784) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 954857684640153644) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 1130507970007253012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 792714905257377812) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 117653516058635) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 7822320307239519846454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 1130534360165761072) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 792723701350400036) (lf 3162371) (lf 3162371))) (node (node (lf 6241361933) (lf 100062672109592) (lf 6241361933) (lf 6241361933)) (node (lf 97926681115943860034904068) (lf 963882476215304256) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832853149) (lf 7969732104954111623176) (lf 14832853149) (lf 14832853149)) (node (lf 3375405) (lf 972881985465417790) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (node (lf 7046733833) (lf 981870486714007580) (lf 7046733833) (lf 7046733833)) (node (lf 51132727140427) (lf 1026940568922259546) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355938164705535279146) (lf 747674510937079820) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 647179) (lf 954848892238331932) (lf 647179) (lf 647179)) (node (lf 16040583343) (lf 7527172396562072010796) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1130534358420930582) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 738672809240461334) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 1026932874555457612) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575931) (lf 981884781439172662) (lf 4362575931) (lf 4362575931)) (node (lf 8120901705) (lf 1130517869235929162) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 8191147093527231856678) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 125351036977176) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1117010363385823296) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610177917086) (lf 7010555456314998652936) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 7969876249829001691198) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 8043681221830785957916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 1130493675550572552) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7674755338759085572108) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 981879286095626284) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 9150539918246993887276) (lf 1466531) (lf 1466531)) (node (lf 102762974726246480931749908) (lf 1130514568150859812) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583272) (lf 7969876227838769135638) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 48929945346069) (lf 85765799510040) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819284142) (lf 1035937872303685690) (lf 12819284142) (lf 12819284142)) (node (lf 51133398278171) (lf 6272523563778688778248) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178773) (lf 972868785957175334) (lf 3178773) (lf 3178773))) (node (node (lf 532497) (lf 1035940071326973976) (lf 532497) (lf 532497)) (node (lf 126457663258818) (lf 7896161336625625464904) (lf 126457663258818) (lf 126457663258818)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 972891875701358672) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8043744272225569259548) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 140753462198480) (lf 828747003763834900) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 936845489248239752) (lf 109960491499578) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503578646) (lf 963870381587251254) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573102740) (lf 1130500274902138922) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105595) (lf 8191327230915257237530) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957989897410068490) (lf 954857684640038936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 1117010363385823290) (lf 15235326147) (lf 15235326147)) (node (lf 9224371956933029609626) (lf 6051207670890045292552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178785) (lf 8781587021274110623786) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 119853881704472) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527527676485861384) (lf 1035937872572366920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1062975421309026468) (lf 6124985642184786214924) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 819740898383806492) (lf 126455515504802) (lf 126455515504802)) (node (lf 99739700883462732043010058) (lf 981901274113589332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 7010456379322219577356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 7113736203) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 1035922479140782124) (lf 4228243495) (lf 4228243495)) (node (lf 14027432137) (lf 1130488178931875862) (lf 14027432137) (lf 14027432137)) (node (lf 2056403) (lf 7231979442191768993812) (lf 2056403) (lf 2056403))) (node (node (lf 10182728842672787832836) (lf 126450682822667) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 900819988146356278) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 16845832296) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 7969849213937586257956) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 116553870163992) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 112157300195392) (lf 117111747289283) (lf 117111747289283)) (node (lf 995415378645057692) (lf 6494001586253917896712) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3522861) (lf 936856486981271620) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667527831560) (lf 900805692213428252) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 51132458688525) (lf 137998105485324) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742821) (lf 7969759128750899150860) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187979) (lf 85771235967004) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 900814490588217388) (lf 4362477613) (lf 4362477613)) (node (lf 14698602707) (lf 1130500273828397082) (lf 14698602707) (lf 14698602707)) (node (lf 974903) (lf 747680008495218710) (lf 974903) (lf 974903))) (node (node (lf 84023517546408279848181766) (lf 981901276328181844) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362575901) (lf 109955995140154) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 1130525566220091472) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 918844280247222296) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 1117012562409111616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778333) (lf 8781442887394336833544) (lf 778333) (lf 778333)) (node (lf 3375425) (lf 7969930293024530235454) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 9150485866255372320796) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 138001058430984) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 8781559983183671934988) (lf 7449927759) (lf 7449927759))) (node (node (lf 139273) (lf 100059450884107) (lf 139273) (lf 139273)) (node (lf 12416606373) (lf 8486484153190006341676) (lf 12416606373) (lf 12416606373)) (node (lf 119311307530389) (lf 1130534359360454692) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 6272640667264605274138) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1677893641) (lf 954848888546885656) (lf 1677893641) (lf 1677893641)) (node (lf 105015575691422) (lf 1026932871938015290) (lf 105015575691422) (lf 105015575691422)) (node (lf 50033349713947) (lf 7674476113383164837896) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 7969786166841337839658) (lf 3326229) (lf 3326229))) (node (node (lf 2885984291) (lf 981901273039798296) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 1035953273856082082) (lf 7674755336560062316552) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260747) (lf 1071975465952804952) (lf 3260747) (lf 3260747)))) (node (node (node (lf 614411) (lf 85771235328024) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 819749694074175532) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1130514566540247052) (lf 14966989007) (lf 14966989007)) (node (lf 140753461969072) (lf 6272631656766815633428) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1812127763) (lf 117653516009483) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 100062672142390) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1130517867088445482) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105565) (lf 7010510435711887654948) (lf 2105565) (lf 2105565))) (node (node (lf 711654513434574986) (lf 1035922479140667416) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 125351439925306) (lf 14161633475) (lf 14161633475)) (node (lf 761947) (lf 7010438362724686807048) (lf 761947) (lf 761947)) (node (lf 3162407) (lf 855785096081817648) (lf 3162407) (lf 3162407))) (node (node (lf 11611185315) (lf 1117018059967332376) (lf 11611185315) (lf 11611185315)) (node (lf 14564335817) (lf 8412670172889455689804) (lf 14564335817) (lf 14564335817)) (node (lf 13208400242012188368994) (lf 7010429357724455305228) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 774704901707366428) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502109321) (lf 981896876067078220) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 9328607256) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 8043600165833586163756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1827023) (lf 1130485979774369812) (lf 1827023) (lf 1827023)) (node (lf 974931) (lf 7010510426915794632724) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 125353654517818) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 963870381587300406) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667287) (lf 138001058758704) (lf 16577667287) (lf 16577667287)) (node (lf 7986733119) (lf 8781397866791225835556) (lf 7986733119) (lf 7986733119))) (node (node (lf 1286173) (lf 900819985864507416) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 963880277192015936) (lf 55530505183301) (lf 55530505183301)) (node (lf 761933) (lf 7674539163777948139528) (lf 761933) (lf 761933)) (node (lf 3457321) (lf 855780693203468336) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 2617548809) (lf 8412535038512355262492) (lf 2617548809) (lf 2617548809)) (node (lf 120410282221763) (lf 9150621005030519259220) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084331) (lf 8781343810401557757964) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7527046286980976582794) (lf 774704907143184412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 954857684640202796) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 138001058545686) (lf 1728595) (lf 1728595)) (node (lf 1126035161941164210) (lf 7674755343157132083220) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14295408787) (lf 136348770959424) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115755) (lf 7896161326730020814902) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882073) (lf 1130517868430622782) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326211) (lf 999889284209819684) (lf 3326211) (lf 3326211))) (node (node (lf 120956816359564) (lf 7114014744) (lf 120956816359564) (lf 120956816359564)) (node (lf 112713432342661) (lf 1035944469373550656) (lf 112713432342661) (lf 112713432342661)) (node (lf 778271) (lf 8191102041038283653128) (lf 778271) (lf 778271)) (node (lf 3473719) (lf 114361558171728) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 1026906483658850332) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114897932) (lf 138000521404464) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 7969786150348663422988) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 94567328596012) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 8486421102795223040044) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043744303020015894674) (lf 1130525562596212762) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 972878684648833046) (lf 16712130775) (lf 16712130775))) (node (node (lf 100066162565266) (lf 119856096428122) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362592315) (lf 125351036977210) (lf 4362592315) (lf 4362592315)) (node (lf 119311374647496) (lf 1130534362850115672) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326221) (lf 1071957877524906022) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 1035937872303685656) (lf 14966579351) (lf 14966579351)) (node (lf 15503794371) (lf 1117019159478976576) (lf 15503794371) (lf 15503794371)) (node (lf 729169) (lf 999900281473581064) (lf 729169) (lf 729169)) (node (lf 3547567) (lf 999903577860980798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 918820093004709916) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1130522262853320712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960209) (lf 828744804740546580) (lf 16040960209) (lf 16040960209))) (node (node (lf 5436219409) (lf 918834388870463542) (lf 5436219409) (lf 5436219409)) (node (lf 101167016476820) (lf 1035922479409578028) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510599237781) (lf 1130507971215212582) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708208312) (lf 8191120065332397817882) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 50029859676187) (lf 85769020735512) (lf 50029859676187) (lf 50029859676187)) (node (lf 5033730115) (lf 1026937269984591930) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287405265141786) (lf 6493920521460625080328) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 101166479114282) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 981902372551442456) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 9150548940839411433544) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678058756990325784612) (lf 972852293282758664) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 3691307043) (lf 7822194192156302082076) (lf 3691307043) (lf 3691307043)) (node (lf 50033081294923) (lf 9150611993433217990732) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 7231799293808627335180) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 112159514787864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 94562295431212) (lf 3288719403) (lf 3288719403)) (node (lf 5436465229) (lf 1130496974890811412) (lf 5436465229) (lf 5436465229)) (node (lf 679987) (lf 6494019607249497178132) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 136348770959418) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 100062672191542) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 1130522265537675312) (lf 14967038103) (lf 14967038103)) (node (lf 210014640521278) (lf 828759099465662500) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15944730714125) (lf 981884780365135896) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 109958276907072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 828752500516749320) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 8781623053369664536624) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 7046750217) (lf 918820090991296540) (lf 7046750217) (lf 7046750217)) (node (lf 981897982089117834) (lf 981902373625217110) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 738667311682322444) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647185) (lf 85771235622940) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 1035922479140831276) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1130522263792844822) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 6272586621870053474326) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 954875280517398604) (lf 14295408773) (lf 14295408773)) (node (lf 11584834534455804051498) (lf 9150539923744552026166) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426865737) (lf 138001460822078) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 828759099599880230) (lf 3383707) (lf 3383707))) (node (node (lf 516127) (lf 116553870213144) (lf 516127) (lf 516127)) (node (lf 125908377247941) (lf 1026938369496236096) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610177982670) (lf 7674611221371986198536) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440955) (lf 122058139566174) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 7527172387765978988572) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1130484879457419272) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 101164465848332) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 954857688331354156) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 8043735273822407524396) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 1130496975964553252) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 8191210135125922136086) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851410) (lf 136348770959466) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341815) (lf 954873077803057210) (lf 4228341815) (lf 4228341815)) (node (lf 136354006204616) (lf 5460866824533992112136) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260687) (lf 7969903258232626429990) (lf 3260687) (lf 3260687))) (node (node (lf 237593) (lf 963882476215304216) (lf 237593) (lf 237593)) (node (lf 15503909059) (lf 8486421118188385828936) (lf 15503909059) (lf 15503909059)) (node (lf 7181475939) (lf 7969849198544423469064) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 999906876395864132) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13422895236) (lf 3441023) (lf 13422895236) (lf 13422895236)) (node (lf 90673421238059478307651596) (lf 8486457122796149047324) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 16040730801) (lf 6051225691885624573972) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456905) (lf 100064887128118) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 900819985864540214) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217428) (lf 1130525563401519142) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 892989) (lf 101165405372442) (lf 892989) (lf 892989))) (node (node (lf 85231410240267290920763402) (lf 94562295316504) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1614019) (lf 981902372551442490) (lf 1614019) (lf 1614019)) (node (lf 120410684874907) (lf 7969660047360073564168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7453367404769078444074) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1117010363385823256) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 8486529204579442917448) (lf 57729796874249) (lf 57729796874249)) (node (lf 129757741859012) (lf 5534689831825006821388) (lf 129757741859012) (lf 129757741859012)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 774704904928591900) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 8043744303011894837332) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 6125012663782550487052) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552868493) (lf 126450682494987) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 963864884029112364) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 1130514567077117972) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 855785094202769428) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 119852807749643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 7896107283534492270646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 138001461477438) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 8781442902787499622436) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 4295442456) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342723) (lf 981896874993221696) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832804045) (lf 8191093033839028895752) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 999903583229689918) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 7046832137) (lf 1026906483658801180) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921869) (lf 9150621013826612281444) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355929156955920744490) (lf 828755799320117260) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 647199) (lf 981870490002604060) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 7822320301741961707564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 1130493676758532122) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 828753600967917590) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 112159515033676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124077) (lf 8486529194683838267446) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 1130525565817438282) (lf 5973286937) (lf 5973286937)) (node (lf 3260681) (lf 792724800862027814) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 126450682822680) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 1026940568519524416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122609909481630) (lf 7969786148149640167432) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244351) (lf 8191237178713918963774) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95669055742090) (lf 8412616103305648078876) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960551) (lf 7969903243938975268876) (lf 7449960551) (lf 7449960551))) (node (node (lf 139277) (lf 94567328989228) (lf 139277) (lf 139277)) (node (lf 1466515) (lf 8043744281021662281772) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 1130517866685792292) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 936831192845123606) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1677910025) (lf 85766202163224) (lf 1677910025) (lf 1677910025)) (node (lf 12819284126) (lf 1117002666804314170) (lf 12819284126) (lf 12819284126)) (node (lf 51133398212635) (lf 6493884492663606050824) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 999890383721447462) (lf 3195157) (lf 3195157))) (node (node (lf 10625612833327407104016) (lf 112157300195352) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 126458200129730) (lf 8412670170690432434248) (lf 126458200129730) (lf 126458200129730)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 999913473465630800) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 85771235328007) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 981870487788011548) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1130496974353940492) (lf 7449862223) (lf 7449862223)) (node (lf 140753462198448) (lf 7010456383720266088468) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1204243) (lf 112155286781963) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 981884780365168694) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 138001058709546) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 972862188887408666) (lf 2056429) (lf 2056429))) (node (node (lf 87421711769747) (lf 963864884028997656) (lf 87421711769747) (lf 87421711769747)) (node (lf 1663171) (lf 1026940568519524410) (lf 1663171) (lf 1663171)) (node (lf 9224362949183415074970) (lf 6124994647185017716744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211553) (lf 8191327239711350259754) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 1117012562409111576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 9150620998433449492552) (lf 14027399365) (lf 14027399365)) (node (lf 129757741613220) (lf 6272559594774731063308) (lf 129757741613220) (lf 129757741613220)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 126456052375714) (lf 7379517370382741323804) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291179273090748661770) (lf 9150566961834990714964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032805) (lf 7231817308207136849932) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552966797) (lf 9329000472) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 94565114003500) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 1130493676490096662) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056371) (lf 7969849205141493235732) (lf 2056371) (lf 2056371))) (node (node (lf 83418980732527781374738436) (lf 126453166161984) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 7822338321638029361206) (lf 16644513974) (lf 16644513974)) (node (lf 8120901719) (lf 138004682702958) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 8191210142822503530532) (lf 3252619) (lf 3252619))) (node (node (lf 86321998758028) (lf 117653516009496) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311491) (lf 1117004865827602496) (lf 125907840311491) (lf 125907840311491)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 972885284000301124) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 918820090991345692) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 137998776573974) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 8191120057635816423436) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 1302673) (lf 1302673)) (node (lf 4362477585) (lf 9150485875051465343020) (lf 4362477585) (lf 4362477585)) (node (lf 14430134467) (lf 138001058578458) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7453250300183650320406) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 1026937272601968724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 112155286831162) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043093) (lf 138002668781648) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195149) (lf 936849888703545382) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 954873077803057176) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 1035953265466703936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376071249) (lf 855785093397463048) (lf 6376071249) (lf 6376071249)) (node (lf 3408193) (lf 8191291221909447508030) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 7822338307344378200092) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 1130507969201946632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 972854492306014220) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 100064886734902) (lf 3288473609) (lf 3288473609)) (node (lf 12416606357) (lf 981879283881033772) (lf 12416606357) (lf 12416606357)) (node (lf 121510330785989) (lf 1130496976098770982) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956054201) (lf 828753601236353050) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5972893717) (lf 963856087935844376) (lf 5972893717) (lf 5972893717)) (node (lf 4362592317) (lf 1035940071326974010) (lf 4362592317) (lf 4362592317)) (node (lf 12765570287955625001034) (lf 630578721601978376) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162391) (lf 792726999885283370) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 1026937269984591896) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 8043744296414825070664) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 7969903241739952013320) (lf 1876069) (lf 1876069)) (lf 3293515))) (node (node (node (lf 1155211) (lf 94560952975371) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 819749694476828716) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1130517865075179532) (lf 16040730831) (lf 16040730831)) (node (lf 140753327751344) (lf 6493992585651732906004) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 5570224147) (lf 117657073008698) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 1116992771199549494) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713788950) (lf 1130522265135022122) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1941725) (lf 7674593222366639472676) (lf 1941725) (lf 1941725))) (node (node (lf 8043492070650799079562) (lf 94565113888792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 1117018059967332410) (lf 15235375299) (lf 15235375299)) (node (lf 6241869909) (lf 7674521149379438624776) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 972878686393663536) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 126450951569432) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399305) (lf 8486457149184428113996) (lf 14027399305) (lf 14027399305)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 774704902110019612) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013001) (lf 9150566957436944203852) (lf 119311039013001) (lf 119311039013001)) (node (lf 15504007335) (lf 666609717644263436) (lf 15504007335) (lf 15504007335))) (node (node (lf 24740152582149) (lf 4295163915) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062944631225090188) (lf 8412535047308448284716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1958095) (lf 1130488178797658132) (lf 1958095) (lf 1958095)) (node (lf 974899) (lf 7453232284685629177876) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 7114014727) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 981884780365217846) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384919) (lf 1130507971886301232) (lf 14564384919) (lf 14564384919)) (node (lf 7449862207) (lf 7010528450110397169700) (lf 7449862207) (lf 7449862207))) (node (node (lf 1946378261) (lf 918834384642424856) (lf 1946378261) (lf 1946378261)) (node (lf 55531042054213) (lf 981894675969933376) (lf 55531042054213) (lf 55531042054213)) (node (lf 761885) (lf 6125057697579801018376) (lf 761885) (lf 761885)) (node (lf 3522857) (lf 8191291214212866113584) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 7046750245) (lf 819740901202378780) (lf 7046750245) (lf 7046750245)) (node (lf 8043708269824413548682) (lf 1117009263874359380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 59930564976683) (lf 7010501415318493364236) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7527046286980775231620) (lf 819740903416971292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 963864884029161516) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1130507970141470742) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 8191327227616722354196) (lf 991349) (lf 991349))) (node (node (lf 10537312389) (lf 954873077803057159) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115739) (lf 8043735279319965663286) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385289) (lf 972881980969123902) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 1071946878650482724) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 136347495383064) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 116555346772032) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087639) (lf 747672311913824264) (lf 6376087639) (lf 6376087639)) (node (lf 3522871) (lf 999917876880851032) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 58827831861283) (lf 1035913683047809052) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082885) (lf 138001460928574) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941733) (lf 792710507210866700) (lf 1941733) (lf 1941733))) (node (node (lf 1695883) (lf 94562295316491) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 918828889097732140) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 137999044902938) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 101165136936982) (lf 16712130743) (lf 16712130743))) (node (node (lf 117658348609682) (lf 1117012563684425818) (lf 117658348609682) (lf 117658348609682)) (node (lf 35738356211759) (lf 126450682822714) (lf 35738356211759) (lf 35738356211759)) (node (lf 136354006221012) (lf 138003608305758) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162383) (lf 7969849215037097885734) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 109958276907032) (lf 14966841503) (lf 14966841503)) (node (lf 15503843529) (lf 136347495776320) (lf 15503843529) (lf 15503843529)) (node (lf 1585318752055656528) (lf 101164197412872) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3178821) (lf 7969930296323065118788) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9664798852) (lf 3359103) (lf 9664798852) (lf 9664798852)) (node (lf 59926403964941) (lf 7896161312436369653788) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 1130525561388253192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960177) (lf 7010438369321756573716) (lf 16040960177) (lf 16040960177))) (node (node (lf 9731940489) (lf 981884780365135883) (lf 9731940489) (lf 9731940489)) (node (lf 11946721428) (lf 9150620983040286703660) (lf 11946721428) (lf 11946721428)) (node (lf 119311307415701) (lf 1130514568285077542) (lf 119311307415701) (lf 119311307415701)) (node (lf 140754200232120) (lf 765696606027989018) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 50029725442067) (lf 1116978477548142616) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570601027) (lf 1035944469373550650) (lf 5570601027) (lf 5570601027)) (node (lf 122610379350171) (lf 828743704423596040) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162395) (lf 7453340383171314171946) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 1026938369496236056) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 8486484168583169130568) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076771388835266596) (lf 8781623031379431981064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (node (lf 3691372583) (lf 8043555121041219354652) (lf 3691372583) (lf 3691372583)) (node (lf 58829174317131) (lf 1035940071595622476) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108016365720846502) (lf 7453160222693544607756) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 116557561364504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 900814488306401324) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 1130500273425743892) (lf 5436448841) (lf 5436448841)) (node (lf 13651122103079349665842) (lf 7010555462912068419604) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161207443) (lf 116553870213131) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1116992771199598646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1130525564072607792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 7010555471708161441828) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1946329101) (lf 1026920777309929496) (lf 1946329101) (lf 1946329101)) (node (lf 97926681079912863791333380) (lf 1117002666804314176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853205) (lf 7010501413119470108680) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 1071953475720249392) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 3288637449) (lf 954848888547131420) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535475786) (lf 828753600296828940) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 253963) (lf 900805696709787676) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 94565114052652) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1130525562327777302) (lf 6107586579) (lf 6107586579)) (node (lf 991351) (lf 7010501420816051503126) (lf 991351) (lf 991351))) (node (node (lf 954848892909928580) (lf 981896874993221643) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834534455804051482) (lf 8043744286519220420662) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 48933972287513) (lf 1130534361105285182) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 7010555472807673069606) (lf 3178761) (lf 3178761))) (node (node (lf 778271) (lf 117653516058648) (lf 778271) (lf 778271)) (node (lf 117111747289221) (lf 1035945568885194816) (lf 117111747289221) (lf 117111747289221)) (node (lf 1004422578034032798) (lf 8781415865796572561416) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473723) (lf 130854232637544) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 7822320292945868685340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 1130485978969063432) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 7453340366678639755276) (lf 15906676909) (lf 15906676909))) (node (node (lf 927837191354318986) (lf 981879282806915079) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959840787) (lf 8412670155297269645356) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 1130500274499485732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 855766399552307222) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 774704900767711256) (lf 1677910037) (lf 1677910037)) (node (lf 96111964126363120197550110) (lf 963880277192015930) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 936839988938145830) (lf 3293455) (lf 3293455))) (node (node (lf 532509) (lf 981896874993221656) (lf 532509) (lf 532509)) (node (lf 15503909071) (lf 918844282260521032) (lf 15503909071) (lf 15503909071)) (node (lf 7181492323) (lf 8191210127429340741640) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 8191327257303536304202) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13422952585) (lf 3473791) (lf 13422952585) (lf 13422952585)) (node (lf 90673421238057828838834188) (lf 954848890023739420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747535) (lf 1130485979237498892) (lf 7449747535) (lf 7449747535)) (node (lf 15906513073) (lf 6125012668180596998164) (lf 15906513073) (lf 15906513073))) (node (node (lf 14026940553) (lf 4295442443) (lf 14026940553) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 918834384642457654) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 972894631594852500) (lf 137999850209318) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 761917) (lf 7453340374375221149722) (lf 761917) (lf 761917))) (node (node (lf 85232590831888008332066826) (lf 900814488306286616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1026938369496236090) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956933029675210) (lf 8191020976244990836744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 909820590197129258) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 1026940568519524376) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 1026930673317609544) (lf 57730333745161) (lf 57730333745161)) (node (lf 129757741858980) (lf 5682263784414951669772) (lf 129757741858980) (lf 129757741858980)) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 9150359765465805717532) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 8412679184486756958292) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032807) (lf 6272586616372495335436) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293049477) (lf 126453166161944) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 981879282807029804) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1130525562193559572) (lf 14027448525) (lf 14027448525)) (node (lf 2023603) (lf 972878684514615316) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 125351036977163) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8043681236124437119030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 138002266783818) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 855785095276511268) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 109955995090968) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111478853827) (lf 1026932871938015296) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832803997) (lf 738665112659066888) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 104465953521726) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880531165192) (lf 85769020981276) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 59928551710789) (lf 1117018059967381604) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164155175485482) (lf 7010528436916257636364) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647215) (lf 1026906486276390940) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 7896107278036934131756) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1130494776270176282) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 7010510428015306260502) (lf 974951) (lf 974951))) (node (node (lf 84023517438318590189256710) (lf 1117004867103031372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124061) (lf 1026920777712959542) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 138002266128458) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 7114063896) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 1035947767908483136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1004422578034032798) (lf 8191147077034557440008) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277119) (lf 882809987549134910) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 94569476931722) (lf 8486403079600620503068) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301325) (lf 1130496974085505032) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076833871) (lf 8191264172823892541452) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237843) (lf 1130525563267301412) (lf 121510599237843) (lf 121510599237843)) (node (lf 1693419988130267224) (lf 8191327228716233981974) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5972893719) (lf 900805692213133336) (lf 5972893719) (lf 5972893719)) (node (lf 12819218590) (lf 954875276826345530) (lf 12819218590) (lf 12819218590)) (node (lf 52232909905995) (lf 7231754255613330292744) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 1071947978162110502) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 1117004865827602456) (lf 1335331) (lf 1335331)) (node (lf 126458200178888) (lf 8486457146985404858440) (lf 126458200178888) (lf 126458200178888)) (node (lf 15504007363) (lf 7969876220142187741192) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 1071971067906293840) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 85763786211335) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 8486529180390187106332) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1130500272888872972) (lf 14027448523) (lf 14027448523)) (node (lf 130857723101360) (lf 7231817312605183361044) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1543675923) (lf 112159514787898) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 1026920777309962294) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232775720983) (lf 1130507971483648042) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056413) (lf 6494001601647080685604) (lf 2056413) (lf 2056413))) (node (node (lf 120407194837147) (lf 981879282806915096) (lf 120407194837147) (lf 120407194837147)) (node (lf 1728707) (lf 119853881704506) (lf 1728707) (lf 1728707)) (node (lf 9224371956382669815962) (lf 6493929528659879837704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 972870984980430890) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 1035953265466703896) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1117002666804592712) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 126456052433063) (lf 7527091322972686172188) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385855918090) (lf 8486529211176512684116) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047258185) (lf 7453178237092054122508) (lf 7047258185) (lf 7047258185))) (node (node (lf 6346382602072256233604) (lf 136347495104519) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1116987273641410604) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1130494776001740822) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 8191210134026410508308) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046451145187332) (lf 7114063883) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638710399019) (lf 8043699250522946633782) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973401625) (lf 1130511271360757822) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 855774096133701668) (lf 3260675) (lf 3260675))) (node (node (lf 120956816408724) (lf 119852807700504) (lf 120956816408724) (lf 120956816408724)) (node (lf 125908377182403) (lf 963886874261880896) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087639) (lf 7010510420318724866056) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 107764488405060) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 954848888547180572) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388872717) (lf 137999045009434) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 765688909446594572) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 819749693805658123) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 7822338316140471222316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 1130507970409906202) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7010555464011580047382) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 116557561544788) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 116553870213178) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 1130534362313244752) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244301) (lf 972878685722574886) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 963880277192015896) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 125351439925312) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 778329) (lf 882806691161735176) (lf 778329) (lf 778329)) (node (lf 3440961) (lf 936853183077679166) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 8043699236229295472668) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1130511267736879112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 999876090070286348) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 100059853537291) (lf 5435957257) (lf 5435957257)) (node (lf 12416491669) (lf 9150566939844758159404) (lf 12416491669) (lf 12416491669)) (node (lf 121510330785941) (lf 1130500274633703462) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477912) (lf 828755800259641370) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48929945329673) (lf 981870486713761816) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592305) (lf 112157300195386) (lf 4362592305) (lf 4362592305)) (node (lf 12765570287955625000986) (lf 5534689829625983565832) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211543) (lf 855785095679164458) (lf 3211543) (lf 3211543))) (node (node (lf 3422904355) (lf 1035944469373550616) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874309) (lf 8412679177889687191624) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139018789) (lf 7969930263337716285448) (lf 57731139018789) (lf 57731139018789)) (lf 3342667))) (node (node (node (lf 1269899) (lf 94567328481304) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 7379517379178834346028) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 1130525561656688652) (lf 1695947) (lf 1695947)) (node (lf 958563) (lf 7010501419716539875348) (lf 958563) (lf 958563))) (node (node (lf 3422773267) (lf 119852807700491) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 900819985864589366) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384979) (lf 1130525563669954602) (lf 14564384979) (lf 14564384979)) (node (lf 140754267504860) (lf 7969741127546529169444) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 981871590655615114) (lf 1116987273641295896) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 1117019159478976570) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 7969669054559328321544) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 101166881767472) (lf 3260711) (lf 3260711))) (node (node (lf 15369281699) (lf 1117019159478976536) (lf 15369281699) (lf 15369281699)) (node (lf 14564270217) (lf 954875278302806092) (lf 14564270217) (lf 14564270217)) (node (lf 13208400238713586335782) (lf 7453151215494289850380) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p38651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43dc0f190fb21ee0abc12290f521ba069c0e381c3037e0d4c175910ca213442405c5111908a1d82886c07d1a3a3414886804b00cd43fe1498ca5197a016407d80e1026a43fc887c761108a1d2a886d103194a442e62d80590526037465e90ff02aa03ec884c74d207a04d23cec0b90e9e0afc391c7230f39441e8838cc50372326a883c1b1036a32ba882c62b1951440e03b80791971440642a875ca1bf016486f47db81721f6c39750ff994a346402c8475017143f615790fb85fa086287cc8350ed943de34e835305fa0b8287ac0bd06ad34760f58258848b091438a8d1ca1a30fd41dc50cd83b601e422a844b1a6234e401f836500291c5617e8352848b091466d8715213e33c411290cca12b0aac1ab42458e2a427c122827d0096344c84a90d119e143ae1758352a1bb0abc1ab5095855e078c84a8218a17706c409a477b855e0c5238cc8550ef51c5638a80c321ed1c56641824521e2035415280750dea1c54681828721d643dc0e381c3037e35246598cc903121c640aa814f21e91c6607d8059216242ec86e80b9052a33c410c82eb026a1d7c38c87690b4205ba87bc24521ca43c287acc9918d6013c82350eb848a43c415283571906091401290db1992062438a8d030dea0a1c0f18cf1052a016c01480d5217601d437480cb038e070c2168d49196634e485880fb0ab243aa879c8570ed11c56641824521e2035485d82a500ea096c374827304b2336c01280290072436c664818901161cec38a876706ae032c0e381c3085a35246598d3901f615640b750f18dea0a141448081055643b284fc0bd213d43be14490ed83ca0962875c16f017243a63b490e790ae1d22872c2a506ad09161228d1ca1bb03ec02c90dca1c71ba4870c07f02fd42d685a818900fa320a86fc0fb017243763a4874b0e321c743b4876102de167c09b50db837e426286cc763106a1dfa86bc75d10aa1cba122d0d7048a430468186f706ae02f406181bf058a344c12e825f19b6320c16f804b033e027a86bc35305fa33c412290c11a0602fc1528d1304ba097c66d8c8300964346033822918d5233e42b8754848b09144678356848b434412248cf817e0abc1528cf11a2608a41118c6b19b61c860228066848b1ba446988cf0e42430468180bd038e070c0df8d491966332407d8245215d430604090c0a1ab112c215502f810640ba869c7230f0143460e385a11a91433e2ac90aea19b31ac865c04100cd432643590c790ba20b2862c2ff0289430e3c080b90e461d3a85bc6e9216d43061558254a17f0bfc1a950bd880a01b2390c1a70e420d5a85dc1a70dd206a40d58cc9196642e603f90b68e43069c37480c5019a1c8437481b9036a32cc66490b78216060a3edc8550e8d1c862d98d48848b332485a90b100ee1bdc374855915ba2a5c1228a0f02de06840cf87690eda012405187190e4210bc3a487db083602e41b280e31a62115469f50b5830a061c0c48c99190642ce024809ea1631ba423890afa08634e2856d0a719b542ae05e80bf06b542a615790a783c60862852c31b0dc1428e15790a183c6086a84fc0bf06ad4276357870b1fe61b4284dc047202d4266374909780fe060a7fbc6af1fed425617e8d1c86ab03342d9435386aa03241a9509381960d5a848c3a10f4f1654275472b8e561e9a847c1ed03de1a92394c5410dbd1b5626887f30daa1ca4428508d8126119a396c8470e5a219c845c6af0e19417682e87a88e4f212c39387bf06c1422616882e2a10f071c8358356a1071b1c84150858d8e1c44841c31b0dc542060668356a0ff1c4436f507da06a00aa83dc72d0f7541e6396886720e541de0f2804b041141d6259853d20dd41ce35d870ca0e312cc2cb906f825613b2836c7bb0f3f21a43cf506b819a16d2834c5c70fda217440550678d4e1b52832c5910dfd418e09982f2a0c3166432486fe9083210434747ef909a1fba82fc7eb0ffb21a43fe505d90d2211a82dc7270f460bca3fac8690fe941663529057804a009c2ed50558d82147c09984faa0a70aa4129480d8b8e212c426880ca0a317b437e84eaa09f1aec1a482f0a09b1aac28a84a7099d412e00c8027076d412628685090229411e0768066a08b0dd480e5043810611fc1ba842ca083300430e8bfaa07f40b437245af8a1a16ba81ec8350ec540ee063802aa0731aa42f490378de22064426885ea06b079c0f486a4a0671b2423f83d2a06311fc1e8502f890210b2816c6c50b5940ae36f86c30d8a0f62814c489019d409e08484c4a04b1a4c34f850ea0471b0c37250218ca21bfa80fc0ed00d54076041847f084d406e630855918cd4056041836f202916c623c83f506da0f4a2d6c5b1019616b280cc47907fa0f4a80bc0ef080601a280ac44708ee109a809c47907fa0f42808c6f106c2216c42e87bca01f081c0ff802aa01b1ad429b86d4a017166437f50098afe105431e855d0de21ff4803c86910b140161568254a0071a9c36985e32003212440bc85d102d3ffe3788799107621827fec6a30d2a06f40df83129ff71a8c09382e29ff315ec2af4ff78da63fd63858ff3908e3fc643488669fdf1a9c35985250da93fb6089817c9fd71a9c35a86d49fd312dc25c802a9fcf0b241a08fe586660cb27f1c57b0b3e12ac2ae4fe18a3a14cc5c24fdf9766146c5c74fdd842208e2368c6a70da1) (ReplayFast.packedGroup 6 0x268287ec1e321f932b68d28caca393015c069808b00c6471e8a1873ea38b03ec09a51c3865209228e0c57b0956167c2af51bf837e43923c2c079049108e68c582390f0a213a8c5c6a7231546e632f86f30dea46e20bfc07f0dee1ba415182c5017a03a40bf9099020a06928dcc4790ce5468e15182c4a32b0ccc1a28360a31f0a8412c516190d61eae42e87aa9a3b015c06d81ab03aa04d48888776990f20d43c7471d987e32443d6869d0d221c741898315037e437238ecc3f0f5a0bac64391b9134a226c4db83331a3a0d8415b823504520c6c50086a71fee462c32988490e3a21748c887ab065e0cc416682cf2329347637489f3134a1ef43e1885d0f8a1eac439832f0d0e32f62d0870c990f324403f86e90d3a1a4437a8c8702b60554642918f194645d4082831903060a8c05e8d1d058a0b7c1434c87845e056c0aa8c8505be327261fc7ad234632ec61f8c51045232f465b82fd060632fc64d8155237130fe8d18c3f22c2321a8d1cc3f190e46248d18c508e8b1f9c3dc8744a347468c66347438f2220243a151bd996a46de074827d0589468e61f8c870466468c65e512580fa03a413e9124987f32f48de8cb5022e30fc62891b7008a4504033915b017e02f45248a3706ae0d1465f4c3f987e1eb418d815b134a26dc5008345066632fc17e8cb7045208b41b0918b10961efa8dec1170d3a46ee0fb82e6a37326941a289b6a36f1bdc0d19117228146d60f582a904b146ce3838cb2a3630a8c10c51af8da646b6378884910ba216a3c2c83b0f0946ae02282e6a353006402091a7834a06028d2c15702c2313a656ccad02aa31928d1c2df1969468605e90f6a33f16842af47ad8f5a45fc8c246d58d4e12a4298857d0da941ee15190a68f5b1eb483d51998dee032405e919d05891eb63d682df06a646623d6c7ad06a64644649814f1349462e35786d28f5b1eb48c583531a2a464416f8c93029e26da8cec27d0349466e38e8cdea3171eb434e918b05cd466634e82e70dd232fc668807f020a060484c8127017a019c62e82331a59462e1a98921136e462c65f519790d61ffe42e87fea3171ba4082915d030242648c88127017a019c0aa8c5ca0f71a748c58d148f5b0ccc8cb82c9065e1ecc3e2887306a641cc8cc833305920cbc3d6884d0f4634548c8907b209e088c0a78cd105be324a8ccc6e90b4227ca8cbc353197e01fc8c886e91326465c69581c1030604140a78c92a32f1ba42d08b32a32b01641b082bb057206ac125813522221e32425c84d1095464e3a780b8a32332fc6488ca6a31f326c8ae8c84a31b1fec40988708fdb21743f6518b85c6457465e518981da43da8c0c25919ed45fe8c0917ea30f2a741a28aaea30b46045a451838e0e33128c0c34d068a2c3283dc33322e61ea61b0907b0f5145fe1a48afaa2fb1ae42d1870ca2f7348c2398d2ea2f301fc12b8255004a032484c51778c22400a648c1bd192145d603f86e9020a06540c0517385920d341975171804a006410482e68eab1d5442b8730a21732e43158cc099130adc885830d1912338c1158d1aa037406c628510b85660d5c1598c890196070c331860b221545b623e80cea2d712242d94c89856e322438e916b22da0d4c17e916118aa08bc16f8ccaa2c3010c8b0516f88e244ea8b6c2b322da45bc17e860b043d45be37b819f193e32dc645814f030e253a8b6c1c305fe0d6a8b5c2b70e3a45a61599167837e0d5a8b2c22f1995458e073911aa2bb041486d50b3817a030c859515ba2b631b40c38c70a2b7063c0c48c869913456c15b91610032010c02290db218a45741118c89029e32728aec22322b9458637986f500ce03bc33e515d92d61ba44bb8045222e32d40b4894ea2b7456c8ae90c5838643128aed15b21b608a48a38c4f18a245740a7915f85be31328aec6f70dd225dc4b58169129e0b7c0cf515b8d3a1a6c8ad81c3037e045416f9146a2b745548acc2b306ad455e0d581a91935196e02d874d0efe02e432d8212a2ab0adc8975153849602e4873878a8f1321543c451518dd2410c67c514f805e02328a6c8450ef9452e6508c8d18ae45260a88134a28f088c1148c52a287211439951378dd2410c630471da17e0c3487f9137193e06ac38e50ff80e601dc03c8cb719ba06fc87f513781a244da38ec30d193e0164122913d052602e43a5871d0ec2450c0aa814f02ae31546458ceb228b010c1ff806ca28744cc02c86e9026e13d42d685a319d945060738066a27f05540ea513d8dd211cc89dd04319cd44e602c80b9221e04f289bc0dd01ae31548658c72a26703d407d9132a26b21a43d45133a1b632da898c6e9208544be37a86f30ce944b642b873ca00f1a3c3789007107944ae38688678de2401c43351298b5e34ea893c0eb224b012c04f512390ae1e2a890c3fd00d116be24285aea23f06a40c480b9011a44763a388550e75446e03e8041013d446603491178dee010402181a2a1ab11dc86a51158e9602e2889c4810b6d435603e86e921a9442e34e8691062a0d4a2d7c6e90b5d43fe84c82ab21eb009412c50b78dd211cc682d0431a11324603f90b6861b43d487890c10e2a33d41228715055e01e4682835306ae0bac18680bd034e071c0df8ca521fe442c0a7806700863242886d043198143ee072846f0f39341638a8d04a1ef010c03350f5855e)) (q (ReplayFast.packedGroup 6 0x1ba42d684f5026e1d7442a872f199a47cc900c5011a5147ce1ed80cb017a171469283e50946115468f4ccd8dee0d1c0d0818505d60d4c1768cbf026207242ce815501b6015c0318033045233348f751ed8dd21dac8f5c8450ec2474609b91bd89ea16b289dc34305d60d4c1a48ce48687055406d8131068e069c02b8343082632dc03b91c50eba1d8c42a88350e761d3489d80b9237a332c1198ceea37b0d1c65b807701b602f406482b919be44941628c7304b645fe01791bca2771ba434e869122de33b40e3831919ca48148bf84172275104e1a384130caf08b46634413834e08a40aa80db00ae01dc8e28763106a1d343bf8657044a104a32bc657044a08b490051bd8312022a8d9cd0304e6336a32bc05702aa069c8e28763106a1e3c3bf874d00ee036c06580bd0192077414a80b9042617dc162866304b6092c12491ed0cae0ca40e38d2e8827069c06580c9199e077414a80b9042642dc2fb86631a250d0e1a386f703420d0c8d980770dee0d1c0d0805702aa069c8d991c5044a08a43b088450ed603ec0c280c9082605bc0b68559199a333c687823d038e473a666c0c923ba46dc66b8ccd038e47ac66851b3868e03241148225237a32ea209c6f7068e06840648229044a44c466991b71a110d0e1a3818502aa036c09881a700ae1ba465b807701f647143b18761106a21143a6876b02da05bc89d8077034e1a74348855919da071c18c8ce522fe0d0c20b80b8868f069c06580c901861ba434e8691192206fc0e0841323660d1c8f9831901b633946769219243633748bc825904b600940148181085a0614673807b23a20d7c9028cdf2406477441a8c730e82022a8e8c1552432036c0ea8d1d0ef2474441a8c8b0e8245d40458c72a3e7032c06491cd23e6435490a9206a1ab01e403a807b18ea33e486a9222a40f47cc8e681bf034e015c90f8cf701b6489490380b8a44b473414f82911a0633cc33692238b8233ea903d1b302aa481c8f9521fa366055406d81bf243e48848f981a700ae481c05c5221852e0a34683521fa3e606fc0d3805701b6481c05c8297053234bc90ec66d241717046925207868e46cc0d380570e9621143b09206a3e747341a391b3038206fc0d380bd0192030c02b86e91a5633fc06d815500f20a5c90580b90e8e1d2c42a88450e761dcc3b091f3026a0d7c07a800301ee343c0c08c97058a06148ba825b011631fa905c1c10dd21dd63ba91fda08634d23bac0cb019211cc8fa8d48868f0d1c0e082eb082633b49058cd70466351a39ec62b1a690d1e8d98413037e069c06580c90186015c37491fd01b633940aa916f2432486c66e917904b2096c012802903ca06042168ccb030a339c03d834710ae1cf40458c7323ba08bc66f43478e921dd405c834703a9486e209921922de46cc0aa81bf19ca036c0b1871d034e015c03c829701721d1c42a872f2262339c3158cf119de018c11a83ed19be19b46745219805e00c463991751915485e02b803507ce018a8b7c6e922dd47f606580c923fa485623a91f52161484e14f8d02a423036c05c520f8dd2410c66951fda3fa473417591b3037e069c06580c90186015c3748219004a00a40c0842d030a348c67c80db02aa01e414b80b90e8e21543b9834903a947f68e682eb02c61c748fe862b2416483666682331a01482e06490a6a3fb0bac8fe50ad85d6032485651fd8192086410f81e30c16336c1198d4aa36732440e08caf037e329c2098c9f236647de06580c923eb182c3314413838206fc64881a70196032402b841323fa329c65780db053647d490591f701721d2c422877d044a32741398ca103ba084c2fb86632365482e64891fd0452328a8fec0db23fa104c64881bf0d3a1a44105831902c61c740e081a70196032402b8229044a341c6878ccf23da20d43b18779240648148f9520988ea42c2903c5a3027547f60df822d1a5a47f40648225045a036c2098c91037e1a74348820b0632058c38e81c1034e032c02b920123da20d490281c12406351a902c6e9068a2bd2901c763034e015c0aa859f027547f6112822d01b647f4900ccd923ff09cc68051fd8826058c38e81c1034e032c064805723da20d43b1877923e7069c06180570dd2055409a81d501ea47ca209c1bf08260bb48fdc22d1a59104e0df8c91082647e611491eea3330d34477441399224664637802f038232bc8fa81bf194e0a6c06d81a700ae03248fb80b90e92215c38b874710aa1cec0b1871d017a030c374820d082606040c2808b04b60b12209cc910196030c374802701ea04142168015190a32a4209818f011946666489175044a32748cc9124a3ef01e403a8ca123ba31ba8fac6e908e2410c65451f3830a06028f8c471017147be68382ed194546666489199193947b614a81dd00f21d343bf80b9042617dc32b8663216235228f5c0fb036201e419482ed02da47148f4d1110ed5479e8bf8b48a1cf005405c90e70e2d479608182e2a3c720243c84ccf999e33cc876c08121d94786153866284e7079413951df838a140c0a347cb908a1f2a8eec07d04ea09528edd11d0171476642b91d78e9202e2874c329017243a40b651d5854e19ca8e9c03100ae036c0c380630eaa046a8e8c0f901ee32dc6488c9ea39f33cc1948d06a39b02048da51cb81d20b12139c08104e6095a8d2c98f069a) (q (ReplayFast.packedGroup 6 0x6148fb83472206069c06580bd00ae061c0c491bd08e644c46548c9518f6055489290b319a6096c01981db04921e34422871b0e661d8400a8063247a0d8c1ed84f507a146f60c480b702ce05a485790b5190611ac20b840d04b609f469f8b5f049a336c866878d108a1c6a899d15108e6340a642cc97038e0c8c8e68343190a43ae9099242990b325c1a38323239a440c0d3805701721d243a58857108a1e2c3b0816702d206140e291f7068e0c8c8e69103034e1ba40c38189237a321463791252265335e1a38323239a440c0d3805701721d2c42287610e8e21543b991f719ee340c91691252419325e1a38323239a440c0d38057248a1dd466b81c90686091414c80b90e9621143b08c9721d632ba64bcc9706464734922834719ae07241a1824505321dd488181a70dd215648218ca902aa437a64bc347064647348818775034e015c9228cd703920d0c122829901721d2442b878b0dd206140b48c9702d206141a38323239a440c8fb8775034e015c9228cd703920d0c122829901721d2442b878b0dd2156482181870312325463d91252166096c9074cd786461dd48e69245068e440c0d380570dd2070c9238329052e02e4925874910ae1da43c5834302da003c127924919ae35223bac0cb01921ba48fa92090ee9492e0c28323239a49140e19247052e0ca41a39103034e015c37480b90e92215c3c583432496352464bd043030e062469a8c9718fe18ac859825b0499492e92392498ab21c1c857c6e9215d491e3748d2b208615646915245a2a2156467f524399ee0a64697521ba43646f68de923ca1d7055487591c4a41f0d1c19191cd2206092412681db19b618ac9075241a43e340a91fc4e70a9944ce6508c6f193a42cc0ed9132a47b015c0aa8136a47702f406482c4a47307840ef8645200d48de19191cd068e48d638e9233a2163322918c62b084148be1938321200d33361a38323239a32e40d38057199948b619191cd068e32e40d3805718ea06243838cff199b07146508155238a33341a081d4a4270a5c909522b85d60862914c1551999346638a8d18a44f0cf48035225852e0ca4008801302e6106412752238e0e343a90fc70719fd486e69581c5194d48563a380b8a4070d7c1948a8ca3ef1bcc37a83430ce9433e910829119ed0d0e8fb8323a19e44ec867920319da0d0c191517fa08611ac69a50cfa19e480c8a750cf864608a41168d110cda170469e50b1a086348a1a1c66d0b8233a2191c34303860c8c667cccf053a0a7c6724ccf99e20a6c697432381b60d0c0e192030192030c1918cf11a5e35246678d0304b207941128cda999f0d1c6648077034e015c85880b90e92215c3c58769017a1ba419481dd0492096c85a90cf02e10c8e06d83430386480c1a386e9064633b46958cc5199e33fc194917f240f11cc8fe517f999e33fc0ee8347198a01dc0d380570dd202e43a488570f16093c66bc62b23f9333e06480c304b2104e0f2822519ad0c8e1a181c322fe0c8c20980c9045208946674323a2fe0d1c1919205996e08a465d517f868e1ba48bf871d196e4814821910aa40b0d1c1398225196945fe23a80db034e015c03b80b906461d1c42a873b0686070c38380770192030c67b825523ba096c8bf8c789a531c1c67b432388ea036c0d3805700ee02e43a488570fb21e2c3b4834303861ba4821807708ea069c374870719ca34a46238d230ab2062e3158b770496107c210832306561c040c552018c562dda1a1c3432401062e322801106d20dac803818b02dd480e1a181c52403327c1168cb0a3f3032406181d703ba096465051ed84b609528f5c5a115e947463158cf6a30304ac278516f90ba20fc347514f845a351a899c25b049143fe1a48af29a3b0d24902475d8dd22c1c1a68b4288271c1c67243438eba43ac8a783430eba104c0e38ced22de44cc87f8347196e055406d81a70192015c8e28d1d0ec6062441a8c730e9a477405c8cdd0b820a64674866d19e1453e3ae84132277337c11a8cee99a308a4645c22d1a21104e87584128ebb322c3ae841299171d74098834703920d0c0aa81a70192015c65b8ce501f647146688d1d0ec231cc0c28187108a322c3da90b32276337414b834f86520d3a3aec131068e07241a1815501921d7465b8ce519a231cc8a78185030e322c859913b19ba0ca44ca513ba3ba09dc89d514f99a231cc1a38cb702aa069c06480c300ae33341948cdd04b247740f2913ba2ca337a668c347196e01dc1a1815501b6069c06480c300ae06240ea8ccd0ef20ca441a8cdd0e82095412d802f0115333607d807723da05b23aec131068e07240aa80db034e015c37482ed197e03ec3ae818523d607523aec2ed02621d721a1c13106860bac1a9913b05da33343aecd1f0eba00bc0198c7919a244948fc475d868e32fc07d81310392055406d81a700ae1ba4031872f10aa1d748e84d298192030c0eb81dd2301347e098834703921ba41ed92011a4a453c68f83e51a5214042d6520187d64804901514f868e32fc07d8077026207240aa80db034e032c05e8057240e04dc3ae88550e764854251842f08aa453c63c5215817a030c0c38189192631e402484550141481e37491bca3d747ac3bb520387b6032c1f08d1f23e70db41e84ccd8dee0d1c0d082eb06a60bb465f80fb026207240aa81a700ae) (ReplayFast.packedGroup 6 0x104e20992368e03020412a84338586033a209c1b300ee015c14d80b90e9208b411288571a6e33643b4878b244a47fa003c16700ee015c37480c7019a11a42098d2b188e06d482184871a46333c69780b90e8e1d2442a88570e761da43c587d91a62001c008801306d20dac0b9816f066e493467b832b0c56092c20f87010c8a10cc803524d8822095463c825b086a023a698d231083633dc21a841118f1104e234816700ee015c37481b3090e333c05c874910ae1f648218d3108263504925d23123ed35063838d3519fe106c208843518fd104e02b8167090e11a403b81b3199e02e469880b70e92215c3b4924908260fac1ed874b108a1df41b18011002605cc1948d4109ea0f5491cc5f7069a084a6a0c469019a031c1268707195e33fc6a082590a0e48e2698c74910ae1e2c3b481b300ee42bc88292251a614926676870719e1104e37490430e92215c3ec9243082634c63a488570fb21da40d984690182031c0b38077215e441420d8329085e10c421a81711a62320c0c2804d0141104e23480cd018e059c03b8707082634d49188cfea4871d2442b87690e8e215439781b3248549162e08d48a487059c03b8057000e004403181cd02dd48e60128146a46f1704676522d81f648f28eec0b9221e04da0b3c1670dd202dc8ee85b2a4531bcc37a8678a43703a469e520f8dd2480e041842ca3bb059c244847b238b1bcc37a8672a2530bb43158afa9a7b0a8c0674c7d98fa104467d41df8ed21e2c3ec81de99eb0ac48fa4c418dd202dc23485b2987744a4655424d836601dc67a41e18cda08b469e41df86520a5c0d980770ab61554912862b083a093c485824d085e191400781db03c2077c12d870302da061419e8089200e30ec620804b014d20b6416885d237b21ac38451b388f6122469f519b816e1ba42d94ceb816e015c37485af090a327c2db80fb09ea140409b815919d5343602b91ef1a1a328c0ac813aa29f1ba4899c4850b6544166818081236a33c411291b29a3302dc68c4d1f85220a6c66f471b8de61bd4156871b0cf93466374916a99eb03ec176913882cf1ba482180db02cd104615091dc82cf168469a81671a56104468c8cec882316842088ccd816e43920b3ccf50b423524239807700ae06cc14f80b90e92215c3b4878b0fb2059c8e68cff0c560ca4666824f001e05b20b3ccf50b42352423980770366015c14f80b90e92215c3c58ced02ce33fc315832903ba093a0b3c5a119da33d46a4847300ee06cc02b829f0172059c208c2291a1d059e040874910ae1c5c3a388550e76168403b80570542477412a825918fe096c0eb802f1a3e022c2088167002943368cd8ce2a15b020c85650b586de03a423350ad88ee03c40674d2f848a34ba68fc02f011d345e3838d3899eb168467a82a70562343c1148cec99eb121c2d091f5229e33b2209d1b50825329637986f50cf9321663d828516db097c901471b8dea020412a8259019e079438d477584ba3222209c259082633b2399c5f7090e198a38dc0eb05110d1e2d18b6c864747dc69c40b781b60c8c06580c90dd202dc82191f5246d0d0e6598d2f01f60ca40b940b7816e0d1c19191cd2206069c06580c900ae1ba43ba81c7038a32141a1871b20861ccc652876910ae1d2488280b8994b05bc0b880fb0652329a399c0c901960c8c0e38c85068e473488181a700ae44cc39980b88e370d0c3ba81c5038e02dc1a38323239a440c0d380570dd206146528cf5208646f48bd80fb06522ddc0b986590ed642bc422818902aa11ac207871b0ec2320c8e28d3f16b243348564cf5830a32941a180c901960c8c3ba81c7190a071405b8347239a440c0d380bd00ae1ba405c87470e92215442b872f0ed21e2c3ec90b52086335c07d81730652348c68f81552462001c0314cd7994e32a49129230994b0d0c06480cb06461dd40e38c85239a44cc66b4775864647343ba83430192032c642824505321c5467a477586860c8c3ba80b7068e473488181a700ae02e49078715038609141a38323239a440c0d3805701721d2442b87d9016e1ba490d9043194a004407d92311951329690d86e920860d1c19191cd2206069c02b80b90e9621143b0874910ae1f643a388550e5e02dc652923d02aa13d491492311a2d48a6065805706c6001c1e883db00c5486e19191cd19e9483e3a488570fb21e2c3b49103034e1ba4907817102de004490683291a5e410c9188d22a41f069c05e80c30dd2061490690b5241e410c0c381891a46324c63c862b0092107c21780a0a41f1ba41948b7720861cf6383873ca16b34bc85a832904b605cc0078248a41b490467b47518ea202e28fbc7071a6933362c083290c5615642ad9225049a093c20e8c490e060cf491c4c97995e1564654416b9a92156485740b78646069c06580c90dd2325c0e381c5016e32140b58ccd208647d4882d17b065244148deccb308e632a2882c057245133368e691f5226532166428297053247d46974c85a39a33dc8fa921282d702dc64b81c5068e0c8c8e69103034e032c06480570dd202e43a488570ed21e2c82191f50e6605ac0b6800f01f6093c8828cb282d7325c05b87330e9621143b081c70b3a069c374816b0652486a399c74b108a1d843a388550ee6071c19191cd199a33da05bcc97038a32141a18323239a44cc05b816702d2)))) (q (q (ReplayFast.packedGroup 6 0x9cc208825500f632d4638825b017200cc21a911d011d311e0db8cb31952195e3158ca0861b0bb48a441bb800e02dc37b86e9054e0c342438cf50376001c34e86910eba0c646488657196d310637b86e90dea01fc03e808318e2118c6a28cc08fc70a6c66e41bb854e001c05b86f70dd206ec186ccbf00fe438c0c18105090e0c320ddc66d054e001c05b86f70dd2121c0dd8cc3068701fc8718183020a0c3618680ce8377121c67a86e901b6410c15381bb052e01e400380b700ae453c07f834301721d1c42a87e31882339c69b83ed19b1310606d80070e3a105424983ed0b82351a0ddc66d000e02dc37b86e90376473465c807f21c6060c08284871a7a0c3607481a482cf001c05b86e9197e33dc03f8166837706ec1538007016e1ba424390430e02454467d8cdd1a0201ec235829b07da453c07f8cd88377034c06f8c7c82e3001c05b86e9198233e40b3d0f5030503fe0db81bb195e324466240a599f209cc669400781b6001c05280ff02ce0914186841f045244f20b3c17101ff029400381670dd203fc623841f199602946239209188234aa623c0a508d233d46238d11188e03fc0b386e919970ca4652c35f1685311e052846919ea001c68380a502ce02dc34e86911a0a11c468785af06321d7207fc0a5000e03fc904841f0e3611cc6208c458dd247f238dcd03010246d41148cf0883f42dc68940ff814a001c05b80ff22a211c468c8cfe81ff11a438d40a5800e03fc052841f061a433220fc0a502e302dc8ac40a581fe311c003816700ee02dc02b86e9035231148e690cf01721d2442b87690f161f646528ceb02e2349469790431a4635043159231083e0044009842f02de092c0c2825b04be31e407580a482e3433c0d480770dd20ca4480817302e248a400780f901f60614124825b04be09748988ccb19ae1c1c2d7917a999732646418cdb009e332a675cca5188e06a403b805701fe001c62291cd219e02e43a588450ec2059c05b86e91a0633dc39e8ceb0b6e481a675cd0302ce33f4903475d9a3a1d72652cc45000e329423e8cf4988b03fc68881a900ee015c6228ccf01721d2c42287611a1a33c467591d09a1b08a407f4ccb81d6027a622c1a901fe001c66592211a1a3114688c22919c9311603b805701721d2442b878b0ed203fc0b386e9065224040b98171001e0614124825b04be09741148c449a1b311c07f822919d1332e24380ff000e45fc645c22919b931166399127199503fe00380ff188a0c346458cde988b03fc62380071a1611f41598d1123ea08b466f40ff800e03fc6238d0b1a6211ec8cd40ff800e311c685847d19ea311c0038d0b08fa341c0d98c4502ce01dc05b80570dd2347c66f80b90e921d2c42b88450ed21e2c3ec87611a0a1c6c6868cf3239e03fc687522386520bb457a4d058dd23412866c229219947463838cec9a1b02dc37485b70a1a13d42808d0ca2ff02dc38d4d319a0e34a69118d12988f122c6528007800e0a8c05b8357188e001c15191cd02ce02dc39e91f523a245fc6988d28a3a3349469780f1215a47440674d318dd234c2694cd291a051cf6242848724021cf4903c70722f5480624384791a7d47ee23c8cfa9a630ca44808707019e03c469f4c479a62311c00380b70b8233d48bf914f1a5547466a08d22a2ff47340b380b70dd216cc8bd4cfd89ea015c2868501194233f407d8159026d45ee3748cff1a92410c19492011a6944162ce87072489351621a8930868f1ba41a34d31800e02dc1518356988f121c24591c483c306cc0da8d2a800f02dc872800683171a9c7fb40078dd2001c0f08d25031619b4821917a8317001c0f08d2500ee02dc02b86e9031634ac23d81a90cda16dc66784f501721d2c2d78845194e1d84916418b800e078469280f1188e33940b38077016e015c37481b51a6219b46678d2f01721d2442b87690f161f648218d231a82033c1508cf703ba062a6a0c6e9010247444a24d31800e078439ec4791a49078600380b70dd2078423485b30dd21cf490492071a911cf637490430cda34ec2388d3283c3350400381e12492001c6a281e1199e059c3749043220a34c4194873d16ed34c605b87071a7633fc0788d30a20b06cc03b805701721d2442b87d90f161da40b386e91a7e441485780f106520774912841b120205c4124842f0112061412d80a51905078633681e119d13516003848708f234ec3838d3e81ff07749128b7702e205cc124841b0c4e18b4382858d020203fc9134d41816e453a209c8570fb1001e00380b70dd2104c2d94d3181020a840674c81810610aa209c485000f0d0c00391fb19c90d0e374846d22fd001e0038413199e4924374904300ee06cc02b80b90e92215c3ec81671a620fac6a08c81249606cc03b81670e92215c3b4832902e603d405b83431a8a47fe28381469a830f6c03b81b300ae02e43a588450efa1d2442b876902ce0d8c008801307a648e40b94d318dd2410c3a488570fb2059c03b92431a62492c9224d318dd2410c640c74910ae1f640b380771a824412209c167016e1ba4153866320861c042098c8119da33bc66e83ed06522d441e48346990306cc0b38077016e015c374829b01721d2442b87d919b20fb469b8d01083610d41948c81120203a40674cd980ae02e43a388550fc6124c11682251a6e336421a91b71901) (q (ReplayFast.packedGroup 6 0x34e402d81dd01f60bb457d87070caa34d410984850b6e1e0427a88090eca04f2016c3290d3a1a4418c82450dd21c0c076802d0832021c5bb86570c560bb4678408786521c0c076802d0dd216cc04344198d3a1a4418c84850eba021e2ac8c9705da33b2016c3290dd2236446e8af515f6105c2ac86570c56106407d8cf11a9212140ee85b709ea093409e87630ec220d4422871f0f1e1dac00a824902da00b4043825b030a027c641470594320d245144703800e3154627912918d510b60b88cf71a06453c90f442b808201aa1a1c45d07f201aa193c3270642156c2aa87030c52188c80341718d3a1a440348319000e1bdc37a82a70cda0d0c61f8cbf1982314465b8c9b198603b41768487019e01f40b88c40864b1c1418f832508590d0e0348343090e453c33682a70d3a1a4418c86f70dd21bd421580ed019e01f423187471a46491c6928d4518f11d1e374832911ba240448588f7192e10541768ce688571a743488319000e1ba462a8c4f18ba406c91143438cda0a9c34e86910632001c37b86e90dea315c67b8cf919ba328407682ed090e033c03e88ed11d205c6231841511c901a603481710e3616bc21580ed048a1ba43a38d23248e34bc315818307fa44641a18a75031231e23a3c5af0e36440c3a38c45065216bc09886e908e618ac4838b770ab2077c42b8749017203540718c7f18760ff41a14747865216bc07686e902d61c741fe911906861cf6519818919051c766a491051a7d1c6e9198c3e8b7b038c05c432388f20c8c23482450b7a34ac6768d491a7645ec02d80e323b2077a2dec5590b821cf2191c3231a4510ae00386e918ba318463583290c562ddc2d7901a82e319b42158cc30b5e05c2215c2a700d2001c24385af0856319c07680cf002e001c0338c66885719b421585590aaf1704699442b8cda10ac194920a885719b415380070dd224041a380cf0a0e03b463285bd18c50c3600380e318c501a6034830c8687010480f430d8b5e4832038c04700e101a60038c5701da0a9c2438663019e005c00f80690792051a122c245052e0a5467242458fc633da0c1cd250b8234aa0b3ccfb0b8233fa05bc8350eb1001e8988167016e4374003871d0306059c18682ab0566322c12283430c5610aa186c0b706ae059a0c1cccd02cf1ba418690b1000e0c348c88cbf0dd201fc05b8183020a324c0a880f5004a059c06d871d00f6155c67291cd19ee06ec3158d2f05621c6c0d5855180ae154405c471b88d233d22a8c0570e9621143b0922b02690c363749043000e1c7463e830d239a31c46488c4718fa0c348e68c710dd201fc05b8183020a03d4013802501b63244003871d2426015c2a890af1952325467c803102a201e438d865901711c6e02b87470e962154422872f0ec2018c09b813507b613d4175871a8aa331f418691cd18e21ba403f80b70306041407a8027004a059c06d8c91000e1c74645921300ae01ec32b8551017211cc20b8c9902a20d7c4d84551800e1c748e6865700ae01743a3874b10aa211439787610aa218ac646914b006205441758063026e0f6c27a871b843203341e84551846a352a186c1ad02ce0c342158d04861b31f466781670aa2331411e830d083e11cc38d430da2f2096c03d86e900fe02dc0c1810501ea438c0c280db1922015c05c87470e962154422873b0ec20c341149219011631cc13b9164861b015c6518c8f061a337a662ccd319ad03fe0db80ff0b5e326a65cc35f03a9195e32b8cb299173424679862b1a2531f62438cf502ce44ec2abc16719a115460039204885b155c2a89006885708a46734343991633ca0ddd221219e33ca0b8c5c11989059e003871d0dd206ec0b88d2f02ce18ac858416782e2059c1508cf682e306ec05b86f70dd21bd40b88c7d239a0a8c1a18cb918e2122c041842b085a42d469e4c7d8dd2410c0dd8ccf02e2001c38e80b700ae1ba4664807f1922060c1a180f5020a0a8463e85b709ea335c66c862b19ce32a464a81dd05da054409c8763106a1dfc10985f91a6d33666488cf9194206dc6694cd799e208b46a54c7d8542001c07f8c7d188a334e374807f016e060c08280f51922001c38e805700f611cc3158cdd191a32840a882ed19a604d263ec00701fe1ba403f80b70306041407a8c9100ae340c6a48c7d00f24824669c763106a1d349084cc9800e02dc664914f23050d0e37b86e9068531c6003923482e3001c38e86e918e205c48e6920123f618ac82184791a6532e6003871d016e330c66490ad221505c60038c71197203fc06680c7037602dc3748ccf19a632440c1802501ea041412c904302e1334e23c8cc29973033406380070e3a02dc374847b236612046618d33030618ac012825919f505c606d817098e3031c0dd8007016e1ba424280ff197247349098c711922060c08291cd2426001c07f80df08d21c7402b924100f202e43a388550e5e334c3158c458e0e3112669c0df00ae32cc64c8d4b006205441f680629973001c24280ff0376333c06f80cd018e02dc3748c711922060c01280f5020a0964821817188d2001c38e805702e201e405c874b108a1d8463e862b19ce32a41868c9498fb015c6598c99061a33c20b8c469019a031c02b805d02e23374650807b05da02e4887914a98e3037c23480cd018e001c38e80570dd23324821910b1982) (ReplayFast.packedGroup 6 0x6cc6788d0305da0d3a193cc8b239e479a191c02d00d20c9c6944167805a01a468f81b300ee1ba40b38ce71a1234e41af83231a2e34d41aa841f0b650c8e684835f000e318437986f5056a33e41a3832900fa039c215841882cf00b4034816706460c9c37485b30de61bd41a1441f80b60204066847b04aa096c13b90fb044633521aac6e906aa16f2193c069064e02940b843278dee0684374835f083e1c1c6248c7f0312290c51483271491107e3748d49190615640c48a428647347c66f841f1a261c1c68783230dd231dc06a85bd019a16dc27a824d0b5e328a2dec0810dea43bc12a442b819e0d0e23d867882cf453c0b340698de600b437a806901020ab412c81e500360d0c05e87030b7a10aa381c01b000e1bcc37a85bd18b10d0e37a8081055a095412c81e50512006c00383430912033c073842b18b10d0e1a191410857001c8a38c548687001c62c8d0f01ce033c23e85c11a1501a6016806919ce34241158d3680d301a405e802d0d3a1a4437986f502ce071418c83430eb20ca421580410b7b448433e442b800e315462c8c4f06be0bb45754343805a1a743488069019603243318167038a0c643ae85f71a3e06cc03b86f70dea0a140d0842b06520d0c2de8b6d18e516f602d81dd0b7a084c11582ed196116f60ee805b0f021df440488450e9e1e34127841701c202e21a1c69d0d220c6466f91ef068631da215ccf319ba08ac6804069805a01a467c83291a121ba41af916b08331ba45a185a11a690d1e67c8d090dea3212034c06908fa1ba42d981668647001c0528c588493405c23242458e9a02e20b3c02d02ce029437b86f5050a0684122832904920c8c2ac8b6d18fd0c8e3748ca484931ba463b8d0f0312156451942458dd233cc63a8cff03120d7c2ac8a4282cf001c3748c5718b2406c665406980d23374194802d19be1ba41af8b430ab245ac67640a580824502034c02d00d2347c37480a522d6016c0d9807702ce0ca40ee83230e92215c3c5824904b60912191c3231a1634ec07091f0864711ac2de42458082039c03e86f70dea446c051911907f21172052c6f70dd21bd423181a122d61ba40b383290ec6156451981cf168501a6374916b0e8d00b60168cc7196e001c6288227011e32d2016c02d00d2001c62e80bd0d3a019c8d091aa811f011482340878082411a034c69d0d2201a40438ce7011e0c6465482ed048a029469b42459a721a64348832915f619543078af8811f01a40438d39083200b2043c069199e00b406480c30dee1a7434c8691010e0c640478273082209640d080290646091403b80070dd231546278c6b18a6312c02d82ed08e600e40c480d5144e447c20a8a22864701a48e2408f805a1a743488087063201a405e808f238a0ff4215869d0d220c6404786f703420c8c19483470c5628dc8d0915a868f33c46418cb305da0d0e0c48a1886471ba46818c4319ba31d465082ed0312288c50c8327144d09163079018810f01a401680bd0192030c0e2808702e20ff488c82450036010412c816a848b02f4035416b8dd24904194816b22f61c1c39e416b8ab205ac63f862b031228da043c02d038a01a466781a70192030c0b8808700ee059c19482451a9245ec69d84730c56077c07188570e92241c05c42458e0e1c72034c077005a069c06580c90cda198c2fb806919ce34dc02d829b048a32a407d82ed014a0ca40ee82130f021df440488450eca1dbc3da813502da072c1a740a5844e0292122cd33038a170469a4069805a032433680bd0186001c37b869d0d221bd40348319048a09cc208825908c6006c0d083230686019c62a434385da32c41138c9c86471d7438181690645091634e869100d20c64016866d00ee069c05e80c3000e1bdc37a8245068e1d6419487e3193e3154674805901f6010423580e301721d2442b876902da06141a180a08fc702f400387e305da432c62747e383ba016c06480cb0cc617dc33681a70dee1ba437a870315f62bd4109845d082e1e0402688090e9e02e418683f9203d1d6605e80072196315a1a3c6f70dea118c0d0834706521c0c3f182ed19d21d6463947e399561d64637434799f6337463a8ca1086a06241768a1e80d300b4064866d017a030c0e2834704e6104412c801b00ce01dc0038c551896319c631830d18a6016c14d8471086a01a21a3c02d038a19b41a38747017a432a1a3c1c50cda1bdc06580c90cc602f437a84630342059c19487470ec615641a383c900dd1d8e63f8d3b0eb3062421a8a2c8e8f001c63385c118c51c0e3748afb15ea10545774419838a47da047c00718ae0ca438140698072447a016c02d000e1064628402d805a001c20c8c5c805b01dc047802d01020a8412a825b082209cc0d987010832001c0348c608e0303c4216c479019d106601680810542021e043825880d3001c635847318aa016c034432394320d1450d41e181e211ec067408781da021a0b8c00718d603fe3838c66811f00b424382a10e01021e00d806680d3001c62a8c6318a6312c14d8039086a03648ed808e805b00b403480ff197d01a60d981b103c216bc653402da206001c374806902e21c6c216802d18ba348c69780ed0c56021c2d98183800e3174374924703060ff403580430082445c8ad8a74810f1214191402d8d3a1a4418c82450dd20ca40168ce71952))) (q (ReplayFast.packedGroup 6 0x1eb63e287b28f371f143cd47878f8a1e1a3cec81310211e6640988048f23204c3fd478b90261fca3c0c8130fa91df641d88308ef320ec413476d90761f823b4c83b0fa51d9e41d881a8e3f21a438f476390d220aa3b0c869104112c63dc84b08ebb1ee441c47598f721f9a3a7c7b90f9d1d3640488368e9720d43bc471790ae1c5a3a4c8570f911bc643286f08e8f218c378473d90b61bc2399c8590de11ca643086f08e4b217c378468f90861a3a38fc83d0d1d12c63f484b0802b1c9400a471d8e3e005238bc71700291c4e38980148e3703ec02c90ba8e071b0c39446578b2e41d2316c08120a5109e0418426814f01f405340a380fa028a214c08308510966040825884a7020412942558102095212bc08104ad15c637485708ae71ba42b945758dd215d22b7c6e90add028603e80a0813f01f404f462980fe3fb20bec07f02f905ee03f817a830301fc0c045778dd215da016c40b0059189e00391368c471b0c83f45bd86ea40c22d7c045203d156e0038c668aaf001c6324555800e318221ec00718bd10ee0038c588857001c62b4421800e315220fc00718a510660038c4e882f001c6264411800e312a1b5c00718a10da60038c5c86ab001c6344347856645b2195c77703a90c9e16f8f60864b20ec3cc43238ca20a0a186c53f0d8a1b7a124c189030e37fa0bfc07903660ca40bf816c83bf194422e417f849e321c3b6402d802646fc009802d06a5021e2d18ad4805b021c01680ed0d3a43dc17140b98f721f7a043c34f005b0bac00982a500f642fc1ab9157018602f40e3802d02fe004c1528357017a021c86580b88377126c22e40b980260a941ab80bd01720b12043c2eb010e004c1528357038e001c62a901b0376001c8db8c53044e31a20ddc007187e1bdc37481a11896062453a4087805a004c1528357038e02f406190bf22ae01ec043817f84e61044860918f04b6006c033800718a2406c6298c4b01f600e40c480d5011605bc39d817190aa1d9a043c013054a0d5c05e90bf22ae030c04382c5219602e637a808f050d021e0038c5518ae0a54315808718d500b600982a506ae071c06580bd217e455c0c182b700f60cfc3748c9f193630f48fc8caf192e11c4162825b0172328401682951772092c5bb83330f1a1e441958361108a20243de877d0fba21741098421107e1adc1b4836b0d1d02e60038013217e313c1528357038e326c64b8c3d01860adc19f86f70dd210448c781a118de006c0c480b9148628cc52f8333087a10ec808402d80f6328432b82950cda198c65585f701c6430c1094013805a004c0bf834e81731bdc37a824908c5004e0168007061a00b400381df002605c48e681bb005a05fc03d8c91000e31640708c4f00b206dc1af8323189a03dc0a783250382319c23880b90e9621143b08135026e0bac2cf875c864b001c6488c4f00b201ec37490e3030a07543bb8779108a20d43b0874d026e02e427a846908e216dc6334323800e315c62c8c390dd21bd48ba810518960a1484c825f230e2aa40e08a8d0c4e18b41928c6682e300b40038171061b05fc62e4171805a001c0b881df82fe31820b8c02d19221a743488319002605c40bfc17f068e1bdc0339141017a0c9a0bfc105234242620b8c75d02c61eb420b807b1a3e32440c1800718aa31640708c4f05da06dc05c874b228e21143b0915f01ee053c09a4013805a0c8c00980ed03be00b207fc0270779004e0b882a3005a001c630816718d6004c07f807f03820782009c007239a315c3158473052e32446278059035a01ec1518c63061a02e43a488570f161f640bf825b0496004c0ed841d18a610d48db8c4a869f001c62d4171805a05c4191c007064631721a3c04300fe1bdc37491a8864f06948714171805a324434e8691063205c4191c0ed03bf01fc37b86e900ce432c00c8043234d060e02c805b193d05c60b187ad192201fc0038c5518c2313c14d81ad05da021c635862b18ae0a8412c80252132070407f408780f6016c00382a70cda318c186846b01721d2c422877d010e084c0eb81dd04b2315a043c2a70e6500b6043802d239a059c38d4087805a021c0b3912e82d7078c1044087800e021c0b5817118b905ae043800702d605c4630416b805a47348818087064605ac0b8c17108f603b437b86f507fa01ac020804708ca128a0b8c323238905ae0d991cd21d60a8c00386e90d321bd46358c5708e618ac1948b77120e077c42b8749106602e4186865d18d217dc10d85b103c6317c2f68c530bbe2dea043c02d239a001c0438c5d1a4633dc076816b1a5e18ac0c1416ba43a34aa043c0871a6a345c69a866d0aad021e016832302e2473437b8087034205aa191c02d02cf121c67a406981024012016c02d00d232dc65d822b198d01a6034802d02ce3392126c04500d5059e683822b1a5901a6034802d1a3e06cc03b869d0d22059c06180c9049a339c6848d3900b60d7c0708d171a6a071418c8ca9230a0bb457583290cb233e48f6879c849b059c05e80c9018600b40348323038a093412a825904b61a7434883190eba347c0d980770e060d7c0709185082e0c9c64f80590f390c9e02d879c849b1a7434883191a3e0c9c3ae85550ab606cc03b835f01c2461420b865700b202e43a688350f6e0d1c31586290c46310c66e82ed049a2bac35c922e868f) (q (ReplayFast.packedGroup 6 0x1e2c64849358c7e24d286fc4150ab9437629590cf89521342861c08300fe163c86150638d82418a866c4a70a321342795c01f002e04ba75ec243082a3d9c75e82ed1e55432e20a8634a18712d42ba4e618dfa0682705d0bb05da39840c78e0aa17701f403f8e6f031e385285bc7290ece1782738c07d010201fc70b818f1ce142d61a6834511c142c6101828690cf219c3855019866a4062857c6a105cd40ce03e807f1ceb40cc73a50758d6a41d282dd05b10d941d617990670e56214a837c08300fe12ec2ba506d8a5224fa371c6c50dc5414e00f80c302891f263e4886c992b325439250519996133a63cc6a718f139d673a818f1c3540ce0c381891bf540c690b9029a1ae04d280fc2a32141406e02680a2a03318fc1218733226a0cb20f8c1f103e61a9280bc42924061644679500780f611c43db5005846a3d0a7f6c0e904ea028a7f0c6b70e153f7e24383d69ec340043694d4b896641ba6a4c5cd0bcd351e02988449a8b1a9c7f583392359350670181591bd90bde8cb855e85df0bbc34382f69a7f10d404647858ab2106a3a1c25f01161d0c3c24d3b8c16088269cc1b101f605b21acc2a506b1206e01e881a9a6f020415580ce8eab0f94266875500c534d607b80fb1bdd1d563aa811c88b3116432580a29a67044484b4d3180b24772697c053005534ae0ed82650f0934a62eb8d258d961a92691c28d03b609741254d1f837a042c0a64d1d8a02346624283d699bf11fc66f4d1781d2028a689c34d1fd63fcc3864cb78b3232da688c6ef1a12168c3f58d0f9fe21c22686ca2f06762cfa685c5cb0bc53426253851309a1341e3b088149a07129c6814d058f3a21c2681c51322fa1344680c7ef10d933f60ad8dcc99f71b1c67bc7110dc133d635786d499e712ec2b84cf1820a05ea676c6910dfd33ae2758ce98d3e17b2673c4b52121339625a84ea997f0ccc65f4cdf86ea0f4a66ec64b0dfd336e3dc882e99b3332c26a43bf8c8e19f21dac3b5003a0efa66bc7110dfd335607580a299a701342268cd186de0eda667c6df0d2617ba666c6a10be5332e3c587469993191c2f686930dbd331e2c784b509d931c631d8c70998b1fb440b85e10d12133a661c6470dfd330625a84f0997f0d141984cbb84060b9a65bc09d034932d610185ee99671b341894cb1874e32be25984ee99570e9c2794ca98e521df431a43718d3e17bc2f6805306e20eda653c4b309d932963b1879299470eb42f94ca18ba617b264fc7ed0b46327640585c699370e9c828491b8baa00aa44ac89503a2246a2b0c5a10ac132664289066992f200464ac7ef09a1324e35790668fcb0e3c3a487e49923212c268868520cd323e09484f0991b17542e9802a99171d8c3994c878916171a642c52909a2320e08b81a498ff12d42b74433858210ca63ec12b05cd31e68d686d090071db44014c778a8241fa639c1e504a531c603d807918cd31be425882e98d72004634c84b20cd319e2e6863498cb01ec23987b698c716442ba4c6186da0fdc1e84c5f809a028262ec041014116a62d484bb0add316e0de810b02f53166328846498af06f40a24c55836e0bb409a4c5384120b4c171483b86da143441d4c5182f64384089856e989f199c37f4c4d880e01ba17dc50707f6052417d88349897071c2da4c498a9e16b2623c027020e04241ec8c458c0618243524c438bb61a92620c07d034530fe2cb86fe85f70bec1838c3d86f20ddc3524c3b80f20a5c874480988f20f4a13fc27f101130e616882e096db0ffc0354ad58386033a53ac2a50589289e01783e1087e288e0318a1fa38e0232483c6490cd61bfa476d06d06c123a600c806691cb15ec39248d9854e0b12434c6710cde1bfa432c2992229218e07882c510c30334251485f8b2a1bfa42ec64b050d216e15281c703c121660e3884090af04bc08382e090ab14ec2599090868f070c1a3484d828e009c1e8484586e60eea421c5890de121061599028907f121428683d6907b1d5c39f483b890a0f42410c821023514568a18757222214540314839887e023241bc59509d920d623c83d0906711e4251483181d6066c22b80a090570db41db482780520ee2412d0350411208688087529037133408e481986da0f62409c4f50bee0f62408c47907b1202622c80a2900b126c33e47fb814616640cf47f9a06e179a3f9c0eb08aa028a28ac11d0a2a04da1b9c37306e21a923f4c46f092505fe0c6817e8fcf1d1c3ce85c6862f0c5c0a3471b82aa1c6a18bc6cd062105fe07c817e861f0c3c34b83168fc706d486f465b853a196a3f0c0d5223d1f7e819850e82ff0a5c0bf47dd80f2470a3ecc07b24611f5e07c91d28fab01d48e447d39fc23f7a3e7c1ab2479018e02b80628bcb1aa42f245e78d52179a0b6c07702d9092e03c824a82df01dc0b7417380ee05ca045c0750115107603d841c8427016c109413d80b204f209bc059026d04e602c81388277016409d413580b204d220dc07b0835023603a808c89ab1aac26a44d38d56134a268c6ab09a1093e03c824e8da71a9c36946d78d4e1b5a267c6ab099d17a635485e88bc31aa42f045e38d52178a3e4c84d10811f1642688248f8721343fc47a3909a1e8a3c1c84d0f051ee642688188e7b217439e479590ba1e523abc8450ead1ede42a92148e27215438947b590aa1f5a3d9c7c50f85) (ReplayFast.packedGroup 6 0xab495d52bf86fa0dbc2f652bd83e607942f752bb84b200a49014c6b8d5e14a463592b0a54b4a9443652b98746452a0bec1bd021605f282fcfe320be342295bc8490da5325e95884a90a52325a95ac2230bf930562d085a318294a5629592949f1b3e247c687071f054ace28e853317a54ac62549146a55f12fc352509d9496291c32a909ca55b16846ed52ab8a521352954c72d20cd4a9e2e786550c6d2df61a28b7c874b0e9423352a59096462a951c73d1092462a8bdcc6f22f54a863579002a53f2124368529d839a26ca8bfc6a922fd4a6e293851317094a6629385290a262f9294ac5270a2626fa943c51d13b149f68b0870aa2ff18ec2e68ca88e830a443a04d138d76344a61dc1b318753906308917e9c4f3904713512f8c2e44ba688c6b91a21311e2438c46a4f718ec93e52438d6649ea420c07d108146ce02d9242a1bb15f486e41b5836a46ca8abc63b22ad116607584589073036441c45618af61582402c6491009289e06c8a268fb311cc3ec47d782b61f5a3eac02f0fa907b60f69286a4cf11ac933521d83824872920c037248148662cc92189a9318ec6a44d3b856234ea949c34920e534262c18d0898af042c62b427f81d609fa886c0770dd201ec886510b8dd2060401390e10196480c0df8012a01b1a9c8064569838215a2418c64522151146024883084f7114413d9293252a028a94bcc81085212d41b784f0a52b006c00e8253019a10a2949c0bf0182094c0148428a523122415680cea51f12142808c60a51b14ec275426d8f2a09b2945c61303f2190c68552898546087a943c2f904394a160f1821ca507071c2d9467b83ba19ea686cd0d06660cdc51f528186660cdc5204a5f8afa297a93fcfa11f5e18ac7b2527d8712352293dc517094e13f252fc58b0b12297a93cc95b12ae14b44b352778d9a1b2c1ea4569822615a2420c0e7108149d6203919098bb039c62e527383ca0822938c4b50ae149be0e08cf0a4db1a941b9926b8bb200aa687c6af1a1d49a61b68834a4cf0d94218841a8c5b07ac3165265822615b484b521d89024872931c10b2189498632582c4a4bf0a8c10d525d809a027a92dc06f00da030400e83d0a4b319042f0517f8d62172c8bf86d2a4af190480152558b320692929c2d105cd49462ca84f0a49f15f425484cea49b1c247f990668e4f1c9c36b524b8356038469852498fda133a710c18f030e3882923c6950d460c62922c447202a331c1db4c99868a376a3c8c6b309f21e4464c5241831e4902921c07903ba1c5a920c0d5011920f601b80d5107948f62f692398d3e13c291bc595096613c291ac28f052a36aa919c647229548c61218fe69bb71cb48c547758eea10aa2aac02d0aa9356e6ed84391ab548be2be90ce9a1f1b446878846a45b173431d85e2a45717442f74db99b72369a914c35706311f8603b87e0a44f172c2f052258cd21bfa911c595194d20f60c7883ca4431b5c2e6863b22fd487e3578708a43b15ac2d952198ca202742335215868a422a909c597230148462c786fea41b353c6a681891ac1353e0c781871a9d20f6046883d0239482e3248428a413191c2f64e118c863842903c57b225548161c38dbea403129c26751fd844608946da51fb8e920e328fccdc302ae35e28fbc14f1af147d60aa815b1cc947c610990d9027947be0a78d6ea3db1b0c67b51e7869241cc8f1c36123bb1ecc4394db9844636e277ec5930dfd3a4e7498d65045a3a026c8cefd045a36428edc64f0406333417051d9844a37828e9c69f0d4607d28e8c5930349473e2cb84eaa32301048c850bd808e42f28e4c01d004600a48e3cfe909dd471681d83d2a387121c1e951b5818202fc33147dd86de109a2b4c569212d1d0e84782188e830ca412f874102da000c00787428e831dbc87c91e30e821f74002808aa36715640b94743851a1d0a8d6c1b101f604f28d5c37d0d4946a62b590448cf70a5410946778cee1be433d51a7832a33c28cdc1b7027916a62c884230b514646073806aa31f1ca43be862ea30f058c197518384360084067517f9092205c2f0517b8d621b428b5c4b322cb1b343524811902210228afc04300d9456e2a09090a2af0e1c8a8c5cd0bc120b6416862e8bcf0e1c66244cb8d12132c2f34d038b06340a8a7c6fd0342067c02480a2a29717442f64cd18bde17b40298cd0888b1ca43b68444a2930b5409282e6a28f15ec2d0855ca283194404e8284a27b0e641d5802a81ff006407f513b8c860ce40fc82bb04e144de02680a6a26319542fe512f84223d0a4a5d105129538360998e0ca253160c35590189da317bc35082e09c2307e42f446e38a7e1b8a706ced11c2210c47064ed1886a10e476851278d861b82890c6a305c5332e66590dca0330b241a69018a23f1e2c267468f8f161a3a88ec63f1175446e2cc8462926b191449a51198e7a445e42486d69ce739cc0c48df8a21f1bc43d69172a21718f446a510580fa0204858c64f216140ce73890330652382a881c07d00fe165c09581a2a1f706246f84ff78d4e0d347fb4e0b80fa01fc705903298d331a43924e4184ca097472050f5818e030c041807f20de16d42b94e279c4e097c78750ef8b9a178a738ce71031239c403e8081030e37d2875c0c50186020c1ad80129923160c64850e98e4a438e4258c9299231a9c29487470e4a))))) (q (q (q (ReplayFast.packedGroup 6 0xf242a654298a6e279a7fcc51d182d1a062d086bb25260d24435912b0ffe1a047fc54278d3e12dc9b854258d921a94935c5d724d506ee32483a10375508e9ae802aa8431ad4992541f873613c2a0ec0530772506e0148208a8331ae40999293231b463427d54178d9249b2a0ac68d0abd47069d791c0a80318ec0fc9400a64b173431d9324a8271fb498452a98d5e4aa2979d2f30bc5438e8be90e310d9479e19c91e6a7fb18ec9fe54118a3a14dc4f2540f8a76329a401c4ab100550360298824a64b1874992540b8c92119aa04c7950f79501e1c492f124f5465e2c185a1233e465c83954058b4227d2961d2c3249d500e3da873aa1df07e487786d6a80318749fe4c0b8d52302a9ffc6430c762b429fec6d121df400487753eb902e1fb487793eb09a14fee3fa884690071b040998802a7f30c7417148038b3e200a9fbd2c324f54d9e2558803a6ce157a220c80308814fd61a48360a7e70c6c81153f1813249529f7c61f00c21e0470853ed8a7a329a9f5c11723754fa6362853f20fd429638886c721494f9e2cc93dea7cb0dfc23253e38a7e1b92760c1511d812b362c18acc810f168404353e18b42168c4f253778b424dda9efc64919ad4f762e68630a7b740dc8a853a38a564e8a2fec2110bf94d9e9b384faa597120c8d59202892b125496553a390024e8a97fc53d0c45302e97f87248f0320743c083f295872b0c60553d983f22aa29ebcc3d07b14b9e35492e6a23f0e2488f53d5822e144426853c1a266143a5e9d3c117a6147c4de53d3818216d27facff520cd4f4629a8bdaa79f032c25153cd897a403a9e5c1d112ed4f260878148a613202c4359308a5a715ec96953c7897a1a929e2c40b06fe11729e1c31b21114f0628d853513b14136093820705cd327e2938c9f20994efe37086e70d8a1512834c383091e149c834924e900320043f7924ea6131ae42d19308a77b44f42f653bb8d6e2f829dcc3ab0be14ede34a8574a3cf0aec8f351bd8e7a46f29dac73d10d61c3a9d9c48108514ec625d9370a75f058c0cf53ad8ba217c29d5c64724554ea632385f4a74f07444e5539f8b064e7a969d2d3228d1fc625484150a4e0e0c24784cf08821db43f8480d901a419a9d2d3a50c8a18f456853a597fe18fc55f53a389523fe29d0c01b00520eda9cfc5850af62fe2692c5d11a494e7620a8c6aa7371674995519f8952467a9cbc617272d4e66295938ea72f18845eb539585760d829c9c53317054e4608b9254a71f272429389e2a717108c22e52b3890216d294cd29925664e2a955c58325554e367e985c11fb130762bd8c1ca717306428d8bda98d31a9c63453898a9613aa8c0c5970c8e17b434f9180a70f25fc28f8ad6a70b27d428f8c2e9f8314dc28e8533137d3e1e1af8f869f7b16fc2e28fbc9f773eec2e08fc0988301fc62053838d6a1acc58253818b0a15ec4e752dda5ba11929bfc3ad26fb0dbc214537ba6f618f431f8ac8a6f72ba43228c12a6f31be436f53778b462eaa9bac64719ad4dce34a84d90dbd478e8f1870aa6e3183c9b7c48707a14ae632692b8a6db058c2b1536b86fa17b260dc5830af6306a720ce4115c94da61b7901ca6cf1f0c40053658092027a9b1c6530ce929e653c8643142908e615d8238a5af168496b5361869245f29afc2a30ce9301e2bd8585180d4d7636585d90d494d6e2ca8099075e119a9acc48f0b8d4d5e2bd858517294d5631f8ad8a6a715ec521535186fe13c29a7c4eb06fe3d829a6d0010da143a635390e8a6971b2435253498c7618fc50853218c764c8283cc4830ced170e2e183491fd6211c2dd9078a68f16142c38a60a68b16142c38a3ca6871b2c93653418b1e12d499fc053009e13c299ec34920214cee15d9010a193195498190c91fc14c163239304a67315ec5934acd8af62b3299bc57b0b0e29a299ad2610ced3d8631d8f6122a145ee31d93030c2245ea999d30321924caa998c6430e79447e8a8911f103942362cc908ca6131c2498485c6a65f19041c49050a65b1ee43df532b8caa1adc384532989524142993c38919894c960fc9002a647126c90c53218c7e2aaa98fc4830ce54bc6978881ca63b168c384531b8b121ca298cc2c50ced45de2e586b122ed4c5e2e793158caa17ea48dc5f50bde0ec448d53078ca64c1a8ead1d50cf947868f0867ca627168c89553118d960c52987c5450dbd4c36362907ea0a31aac828515781d219da30dc61b22ad4c2e24d8672a613122c3298672a5db1ac49765307856e19da8d5c37b23554c163888672958718ec56153038b9e1954317530181e20b1297fc7b924f5302e60586430c822b1a605cae30c8a302a561c63f0c7a2b0a97ec5830b0e161452e52fb8096028297cc2b705054bde31e863b18194bd607580a0a5e7400436b52f18f161352977c47708514bb630886d2a5d7190472052e986ea11fc21452e78b9a18ec972d0370bc5463e2e6863b231d4b8e091802aa5c31ae42d3912aa5bf34142e352dda40611dc233529da53a291296dc5330a6e270a96cc1cf12c94b5e2d18c28991f16541d78c8ea5ab00940138259019a480a95dc0c901964aea969c7ff19394b46077806aa59f14a464286d6a59b0e8c90c52cb893a033a964c4bd0055319e31d8c66a58f1aec1a4870aa58b0df49014c858b3221243f68c84a5871e2c40e52c18906) (ReplayFast.packedGroup 6 0x3e4a9e7c0bd279d536617b91b50ce935fe0de814690c716642cb86fb1afe081c43194d7905648ca431c8630c8e535aa30c2d528c1535ea6986729aff165c37d80930c8e48aca698d7ea9ab427c53a54d3a36a2362a68c0530bd9533e32385eea18303041624c89a182322412f842a907300ec41c54cd83ca095a3f8ca0113ea278c4e487f113ad532e6b693e0a99306fc84b4e6986de00aa5a6c529169935fe2cc85930c8e17bc2fa86730cea174c82580f109460edc065805128c135b66bf8d6d02aa39a2a4ec0f7026d35fe0a7815b1afd4c66155825895bf2b2456f8ad3293a4c623bad0c10ee9531e315824aa98b00a401286e9212e436c06594c3a41e004aa55c4b30a95505e18a83110386051a9e6d483272b52bc9e65319a0d22af2959c33927293286157821a83cf4acc2ba4093812632840f386470bea164c03e900f024252b2965c2b30cc54b1624283d281273284a0b81e72466191ca558599012617b4350880925893e269bb8f888c2b2d1c30a8b3aa58b1a4c34c845d258a4b2c0669318a95752ac025941703ce48cc66a80a3297b03a4a5cd1b50ced52ae0f393a8a9331a9c88c4ca183ce191c6504f73961a2c0453e947d15fe090c2478f72a90f0ccc8b9548385a24592a38c42508b93e266f18f8904523d4218bc317061d505e0f3937f8c8e49f610185f4a3d720248e18676980f164c261817916722dce9d985749673164ca2f8571085205e481d4a8b82ee15c2483c61715710bde33e94990ce9079ea5586472456013403e89071516096c3f994ab0ba2191c915804d00fa14442a68597075a0e7c27384d9203602f406080e90cee19f432986f326fe067c0b181e70056528c0bc86a51a4a1ab43649417180e2ce45d982f717752ce65b9833523d649f443582430f562ce2a0bd067108e3fc48f59470951752ac323922b009a01f45458907920e0e7c0ff946e99a7403ca5194bc920f334ca5585d10c8e48ac026807d06da0edc8078121282e1664a4191b7120e03341518b7ea82f521c32394ab245601f43f9836d201e048402683b7012619dc33e86610cbe1bec0678175033d2dfea2283d0951752ac2e886472456013403e85110a9a165c1d6839f09ce1364a4387f3203602f406080e90cee19f432986f326fe067c0b181e70056528c0bc86a51a4a1b245bf8ab1153e4dec56f8c0715160ccc3404b7f810e49320f3c02503ce425ca0b8b7f2971530636594970d4952fe32382032455522657e9488a97b048417154bb868a2bb29cbc529272d2ce68b98b38a8f72ea45878b4b22522f1a57dcafb28f552e625a945e969b14cc5a654b797520d145b554b5862a52ce08786a4a9570134a4394ab01d2028c162839d019a0f4aa54c621295152c655081d112dd52be36692aea95b05e40cf54aba90e1fcc33b804d236a028c1ce91c2a953186457354a78bde1a842e985d505ce5296090802aa9470b4c16a802aa9170e7ca45549785ae525a3f9c04d0fe5528625d945ea93f513c9c7549d8b422b7a5bfc5ad096a2dfaa4dcfdb1f861c1c7ec549988fa128aa4bc2d90055525623d84a2a90f080ca4354938cc619da799cf851ba208a47a44db79b6e3ccc11a8da49b6f08ac1168db6a9230ac410d548f8a5214dc4de4ff58d5e3fd2a46cf771f860ca477a4b7f8b5a164c2ba81770b6a122423d86768e1f1c2438786b716fe0d145e2524d8d5e4932a45c12b28fd521ea43948b0a9604ac2cb864709da1a7c2f7548ba90e41c4273946ca9132d2c1a68b0e9f2317147c85487809a027432383b727a3174c2f74c2f8b4630ba9ccc59d28bd4e3e9cc93d1271d52160bc8574a907004c8df819ea9030d14199870d22c20cc293ed27d16e551fe8a482e705a600aaa3dcd0f1bb651f41a6947aa8fb2c3432a8b0aa8f72d2432a8b4695f7462c6ed8847068a0d247f88afb26562be23f8c63d0fe151e609582e8a8ef4af412c5451a8a65142a3acdc71efe08a47a154738d9a12fc16c86a4a8e34ddc38451eb8e1647ac384546f8b2e3fa4015812309d92de69cf8b78a8db0ba417382d1063947ae963834523d551ae57e8f92a8d3027488d527d868a0ccc93e8330a1ff0d1487f54598a522bc29c9d295171e149c5d452958a524e4a5bccb7928b13f961a28fe497a74a545e95467967e0d345814afd86920d1457e54658b2605dc2ba4b798b422eea5b9cb7316f1518e3d1886c820f041c08486a4a8ab0b641884db1a8aa3cb41168db098b3166462c5461a12e06725b9c2f716e5517e2c9856ea8bb4f9c66b8593084d516e164904f8422413aa2ccb9d17762ea48348b8ea5a716849695457898615c2a2ac22b046a3672952d2a5243d4a6e94d8b9f1706148c4d65451a8a22ea2a29d4530a2e514c29889aea8a72e7c29289aca8a32ecc28c89b8a89f513c296853112dd513e55a853912e551362948bd90a722782a25c33922555126a2485170a6225d2a24cacb0a4a25caa23c38727b55116364860ea8872b4c56b851912fd510611e943ca87f1a54275543d881618d2a1dc36d07a918be2e6862ea87304ac9fc54018d5e5002a1bc57d0b122c7aa1ac1331d8950ce365860ea8630e24a18518d8d72463438445a7863a0b8217bc6b90b4e12ac17b8708a8630e1c5e84e11870a187c7084bc987120e1c5e4542f8b2e13b2a16c5cf0c6150a628e9428a857)) (q (ReplayFast.packedGroup 6 0x294e2d08a529f773ef47dd555583d60aa410c5553820646840a24d7f821635faaa8c47f06ea0f62aa7c5a32a9b55340e881cf12b955364d7954b839a290217ac05900b60bd2aa4c1030291551e158821eaa8b11ac24953e38d8a4f8a871c51d21c5550e2c5811909a9550655181d112e154fe0959088aa7b1ac432a870886fb1a7c2b8857506fa4eca3e4c7c90e1954ee374859319ad54e60958cc6aa6f14dc2948972aa6b2b4c295897ea8875124a2155338b2a119aa98cfe909d521be3bc886eaa5f0cdc39e50658dd2419288cc6a70b1a0cec88c552d80a639a2a86c5172a1a324aa95c5591db930de61b8641182554a6847821ca56300c407c818701b605bc9588062a7af07b41ec93d700520c1410e5527837213dca4e552587ea20eaa91c0f9035205ba511c3e50872288a3aac0310ea9398e0ad81551cc549c62c792709d63055475855218e6a018a82dc6b920b645f28c3c2c9230d547e2c2873c895b03dc25684faaa3b172c92b551b85920bc2a8cc4a709f1545e1d39208a06f40dc92c5515858e1c7aa89c2c906820bc2a88c63b102e431c68593dd03ee08f4141550f8d4a136c173550d9092542e3f69200aa13191ca83c3a722955416325866b0511540e0f88258aa03182ca4854ff829e53faa72c59329c9316604e8c588c5f18ec31753dd8c764f720ddc59503754cde2c19336900b1c4440251518c764542651c64d194521060e38840a8af164ca2b41fd8c9e07f2672c58f19c9442682180128a2b054c28a47e380b24422230c0770fc5117e23086fd08bd53fe0d5949ca9fb0f8401a8062a6631aa499854fb8b8e341438654f982c604ac0cf54f78afe1c92825c051209604baa7ac04300d553ce35985250da153c602883b6a9d307dc2f451e1a3c219caa73ce971b860544762472d8e5a1b5aa71c5a120e552a602680510339527e03f807d0341522e03e808308c951ee03f80830ae951ae0a092c50a1d512e0a08314a7a3525ca5753c786021a929cbc07f00fa0672073c0e701451d062e9839f0bd9035e06b8740a65315f4994537b82b6053c6bb52bd8a6614dc44552b1a1e61cc2957c34513013df60e3835686e311dc251409381260dc41018f7ca4db0ecca455255a12a06fc0d041fd8baa07f42f751f7a39a183c8fac66104b130be2d08c2ea0f332040094f7d8c8e0a1c95e8ae69eb71754a674cd38d9a4f1a620cf231bca08947a94679a36a19e2573c28705120b0412c4863840e334a400c80125610dc6431864706e2144457392332456014c7ad81ff025613b46208fe89eb7191c573922b0126218c1b8923303fe014c94c8f5b073a2ba60d281a102422ba27adc647245648cc0298f07879a0eda725c2d11a512b9e5738371271e0dc4431809327264e5c8c588490f5606840b1949f289a2d34693c243197d327e18386a4993b090c1354c898c2e2e2a5bcd1f523ee359a1f8c06107e1104621d8c8908212bf6322858926750dc61b88ae790c604ac04981a495bf0e7c56bc4b709e1241e322863f16bd232e2bd858516b11856322863f17350dc630a88630126191c573923324560dfc10381ff299a0dc41ce890708c6122c84d88cb040e174446b8ad3157a528c8078583193e153456b85570fe31b249574371840e17449bd8e3b20960dc466883b700462b7c3f886e928be16742a68afd05a20b6c1a9946b28f52bf6692926d06a651ec57e86ad1a4e512a56fce3b153e2b4c5588abd15922b7c3558333091e517c39e859d19392b9e43180930c8e2b9c5bc846508ce11dca734b7995ce185443180930c8e17b42fa83710ba617541038f5b0fe253942ba8ae980fe00aa573c61510c6024c323837f15ce2de41d88ae903fe533448384632136232e2a6855710d2232c16f9254920f191c48390c129cd2ba6a53808129da2ba25bcc6471c96081c41547f19c762de40e887f09c974f44a744ae98a9a38aa573ca9f15a62ac45748ae7068a1aac2c183330d6e1954385886b0fda1cf426a939126f538ee2c185851801232e7b18f7d04be392a30ac0930a9a18544658e3b05be457c7d48f7d046a370a71dc09310c60692483c647120e3c24a73490799a2174c7ad48cb8c8e48ac2f786a10ba61754826854d05ce38ec090915f120e00ac6f2887f00c2232a713ce271eb238dc1348f069eb7407421494e5207539a60418e689c7738ec2f74907a952241a784c49720f1391637494e29c77175412b8e2b9c563d6c72282651e2138ae715825d04d238ea715ce2b04be3c22a77c349068a29eaa75c345065d538ea4b9164a9c310ec00987758eea107a949c58315493dce23d85b495f7160c2c28b908c2b218c049864729aa4304a71801310d2118ca768615246648ac825836d201d1856a69923b034253b4231837129aa004ca6f90c119261abc4238ff129d6009c2e9909728be16742da870d29062bec30a9293068a538230ac615069a3dcaa75d4eb29d153b605d80c5058953ae8078121034953a62f785f50d4241341db54e38c8e538ca73d4e70ba60e742f654e78106480ca72900f1235539609081790345538e21485d319a1538630b8af8a7631a549d8545782f2515aa6fc2a104a9459625d9164a183033486054dd84860cb2a6bc04700d9218e32388630b32537410385970df6535ca6c54dd90c6166437d864724565362a6dc54d063a) (q (ReplayFast.packedGroup 6 0x248412188c8914b229445a88bb91fa092245ac8a50492353c124861d0396224a458c2431875229649e8d5504921a9c8828831116a35ac45488b1117622941218415066a1ccc65487fd0d12451a6b5cd6b039a21fa6b5cd6b1ade07344424d6f8486073444e4d6b987607344464c3b810601f4040807f011238e470b841502d2242a475c49b11d524f63248249010601f400f80171ad6118c22f859506fe04bc6b783a31c1624f461d824920da18ec6aa86a71c1a1ca43b38d4903ee0b9c1688daa9c17020c03e8d6b08be192423185951ade382c45ac891039a22d2705c08300fa117c00b801f0c92118c2ca812f0df619cc1bf807f1c160fdc6b04e0d86760cdc4784e0b8ca60924459924f0fd63fc4ac44d6f802e007c097837f04921b3c03e802300fe4af42a683bb1ac2441445a88a9114a22cc19a911d265135ae24d8d6b111607344574d6b8c4209226b0ce211cf1355603e8023002e00842bc8d550b0e2ba42bd88b49aab01f403f90c3129606746a9c5870b0622ca6a7c61d116d30ee43d8531116524f64498531127924d62ca83ad291524ce48088f7082a242a498c5850af624c248cc2490c3a24ca42ec07d01022172418c9351062550247ec61d1231092612488fd128e228c03e807f129606740e688bc9297430c03e8023003e005c010812f0b262ba247ec24911fa22f4486857b114601f403f8925293e0ccc0ce85970b32045c4a089370d5643743c58747106219044a548fd84923552475c08300fa0e8c22f48dd8c924c2a124c0c70046007c00b8021049247149f483d884931b0c47588fd0dc2092405d88eb002e008c03e802100fe067447e8ae90b3220cc73080c50102237247ec6fb293d23ae063802304920f4436180c3003e23ac861853d09664f046b0814491d7005c00f812f049202ec03580c3018e008c1e880c500fa008403f88fd1ac2051410c835118760b1488288eb1aa6187c6a788ae9ac31b0c168831b1b120c4c28390229877188c0628021043223f400b8249017601ac063802307a2020c03e807f09fe14042bb8d531b6e353c2d088b491fb005c00f812f049202ec03580c700460f4447e90a5018a030c1a880210432007c0a28017025e188c2808d53010601f403f8d6b1ac235346af8d6f1ad211c406a818900b203ec61d4cf7845a08d474048fd9ce2463a124c3c90d86031c06280bb00fa0204010862307f615046308cf70dfa1bec370831b043209249cb88dd85be0a1c162867c84930314061835100fa007c00b807f025e463c73a8249216a2372124c08300fa117c061801f028e382c819824911fa221470688f6a31f21ec0e888ac99ef0f2431183ff0d86463c67b4dab818a030c1ab807d00fe36ac73a518fa1d60314010831b0432005c061807d00462ba406385b52a9e36da6a9c22d1aa543ae18d90eb018a02ec9308cd69b5742d46d54e7d84ca097c73e50fb8d52463a829c65120153ade0a88e949cdb43ec7364d53803e005c097807d00fe354c06280c306a2414c45688a9114e21ec1a08eb702a23a1277bc22d046a08cc77b55cb8486243285dc4ab0abd35560e789249aa742ec0c38e6e9aa3354cae58d5104ba3552ae5c25f04ca362a475c07d00fe067447588b720662412ae4cd9f044e363a6d5c8f1069223726c4c0c501860d5a6a9cd531b1209a46d5491b8c9a246aae3c64d0bd957163258cd6a47316541d692391945570e31e858d0e794dee2c38583145d318e01384c118c64dec2b755c18b0e28fa9a6d34d22a156fe2c18a70ab7b161c2c18a6aab7715ec2c38a32a6a7161c9a955b9850e56de07480a0ab6b0cf42c3873cab670e248a85001a0021792ad8c0f7037204daad7cd3d0c1d20a63958828ab5b12c400a55aba25a4902ad4c45518bd569e06f94fca7b718ec9ed55a58a6e277aad1c6cb06315686287853b238517f635f85fcab3f551c9448674ab3b3d0c76382ed1f2d566e19983411fce0d8411e92f8ab330ccc808559780a251b2acac1f92459564e28085bca4df318c937856e993b0cd464e5591998a4a7a413c01b104d563e16982e0ab1b193c2f753d18b2a0eb42754f35a7a200aa781c2112a352f0e5568bc304862d1a6dccf031b72365a781cf03045208947894f039e0608bc79a558b8dea0a0ca7052118dd24842ac4c5a1243d561e2cb953081cf01040735585a9860dbc009558380a213aaac0c34d05920cb286fc4ab21bd55fe32685f4aafb04140848570aaf7165c278528d89664a328fcc18f23f138560c781871c293b9e03c80771dcd55e65a3834d16150ab61568258aaef11e41eb4f7f9fce0d043d44f0d9e1a3c647bf82231e853c367868231044e3cb2786cf0d04563be2abac59509e555ce1c29258aae31aac2c5873c9c3b061c0c78e1c9cdf39bc6f9556f906a55b600e806a9cf3380c0c48e789cef062473b4e6f831239ba8fcc1871c313ac68fc816102aa3b126b9cd7302c23ac26b9cd9302ae35ca182c21f04360c14847403980460ee2017c02f0072365aab5c0fb026d55a60f88252823f1d5c08f47dd89021f72ab3c28d057d49a61fa9268aacb00bc031537d88ee4df2ab1c40b0add5586044897eaab70064aad555f85920cba9bdc1c102f5398e0e2814a9acb398c9bd8d64aabb01e403b8e16aab7009c1dc4c4d81de3132aacc64f0bd9555e4b181d1148d) (ReplayFast.packedGroup 6 0x20d28a7c077217e03d43c7912321f2475c0b984730a9e410c6ff4e719ce2453a306c6070c1a1a928a7c025043142fe85f828b004a086485f938f1c120a7c8a7538fa17e0a2c012937d8c16086a85fcdf3034e0a6c6fd8295212a37d2856d0bf1bf1252e0d381468b6f11bc2398e01215a37fa001c1b700b2038c0aa80030b6e1cbc8a19101129604d427a800b26fa252470445b781c600ce2db8062800706dc02c80e30002000c01981351be2444480f860b1c124df6237829f2229327e16c810f193d45b6153916ca55f036c0b08062a4470a64a634e7981de01ba504ce071cf20dd41b68dfd2446380422f8a0907be26ea911ce7901de55b273cc48507a2140470192231be617147008e070492069c077824d1a7a39e2911ce07044e08ac6f885af1bed16de1f68e06834f069c6f985b723d347a46a651f982ae380a8f8cdf323d308b470351c5845a37ca7bfc3331efd463e37e867ca29f38846fd50f382aa35320d3c1a71bda02f406490f31a9a019c00d8e71043143ce0d38ded019237e42a88303214d069e2db8d4d02aa069a2dbc0bd1c0e16dc6fb82310e4237c20d3ce071a9a03241198df11bf2429c18182fd034e37b22a8cdf10466381a0d3cd4d034e382411985511be1069e6a680db1bf6069c6f781c11b711546064860b2141069e6a681a703c643ca0d3c0fb229e35342a8846f08e638046ff90f306ea069c06580c90492353463690a705d640c46fe80530b620fd473494970c0e52bc1e8455181f601dc0d380c90aa1453e6a68299052637d46fb827321e708cc6f84d35890e0f623aec291053e37dc70480f108fa34f22dbc5b701da3f9c03747518b8238122dbc0ed083b0ff403742b186161a941b9810f1fd21312154c46b06ca1072072c2a91bea01e41518df70562382402c828b019a0324072846f0ea2475c3ae90f30cba18ac3838dff1c0a16dc2a7856b1bde34d41948172a28f06dc02c82ed001a445489c914d001e084a006c00b001a47c289fc21321b246b232cce0908ea11cc7028dff0a02380c28083c925d2488c3118659289a2fdc2938c26a23b0434a5950dd9c0203bc836cd4d20bb08d4703501381de3f9e70083ff1d013db607680ce9def06140bd4ea586ea404a697c3731a5d3a4e0e281469d0317147014e799be208c46fb4e738d9e51b2738c3031bf139861ed85bc9c430bf46fc4e178456381a706c44726f9382e7038227011e37c26dcc7071c0934e68d691e91a7136c6324914e9b574e3c6cdc533291d36364ad852912cd362e17090891b0f013c0974d6f896656826b5c5291745358e8fc8e7298d70d1454f8a9318d62a5a5becb7d1781353e6a78b09069a2d126a7c349068a2bda456d579069222b2282c50509fe1a9267bd4ef14fa0d345464ccb99960d141a49458999714a4a334c9783020722648c0db227d322e5528529156130eea9b953495f3525c6594a8b8d9a143a533c5931515291e2cc845c9413282475284391c01282621f84311bfd252e0aa813a9293121ca80860b00520f624a2c053077924fe21895448e8b06c481e90f9026e167c0b744938e8a124a49ec44b25d124ee49d8f191e8608946e3493b927608b41138d8c92773be41198d9c926b36c4a3a492da55e260a48ccc4d1191242e075845729292416113822d1b3116ce2d990f5019d233674988cd1ae208a474548cd99ee08ac6b148c99b72233477b88c91b72233477b8d8a91fb086c18c48f981de53d247bc8f714ce14bc52848f78a46146452748d58bbe2f52469c349297523366dc82310466089c6cd48c98456361a462cb990112291a45dc33b066628aa45cc6b9277522d619c833b141122ce680924e915b0d1457c48a981da01c2453c0ed00dd2296259934a91270fd42f6488d8d4e4042193c4a70a2e1342131c64d1269092603e807f112606744a58263128a0924449801700fa00840118ae904c6166403f819d0256045c6aa86a7064e4414485893f113a20c446a833519950c9e13182490c3a2522131c3271126005c03e802100462ba42cc8d55049222ec48c807d00fe067408b894b0256005c010802315d2166413183330c7a229431e807d00fe067408b894b0256005c010802315d21664131833300fa01fc0ce812b0d4e1d1c3c5888d03a2223a446c117095214a42684263802e008c1de8083010223e4442890111ee241429884a907121904a0384151eda41440fb826310ba2312193c893002e01f4010802315d2166403f819d0256252c08b8d5504920c9c47c8901111a23da193c893002e01f4010802315d21664882807f033a04ac4a581171aaa092419388d32a822334446c415192d0c9e449801700fa00840118ae90b324414418807f033a04ac4a581171aaa09243538335114a0c9c4468ccb12592296648893a864f090c19a8893002e01f4010802315d2166488288311aaa09243538c8b0106020420a807d1126005c010802315d21664882883100fe067473086350b920c9c2f74893914a252c12488ad114e22a445981cb0c3a224c882889d048621fa459c1cb110922a6452894b115a074443d48a7849222944a588ad21863554738887b115222cc1998531116a229c45bcfeb20ba3f9a45ad0c311661ba416882490c3a188430b88b7115e22e432391051a4a452c95c84a506fe20c482848ad915a39c447888bb220a)))) (q (q (ReplayFast.packedGroup 6 0x1d762cb84ed080255ea38dd2b9012519663fd819c899f129c1c48589099d17e61d0854a8b6f426c2a8c08f0cf91076090819e8443080409682e683d7161cadf41a78b0630720b9c0eb013d04f63289468821b1a84349831082171014a3740e5925a0d241a6899481a3010c5b6400b80163d741328f12801709a412f8f0a800b1bec0d240038896335400e92ee8003042c06080bf017605cc000810b017604f46a681a7000a37ec148875d1bee3804001800a8003000408580c1017e02ec0b9810b027a35340868df101a204f46a6846d08de3814704860b01c904360f1810b017e04f46a6821b0bf2042c05f81a70b6e182c70440059c4204f46a690a90aa10006000810b017e069c1ab4001827a35348f880051bee0004005c13d1a9a41ec2a84005800204f46a6822f045200146f881e31be5001608580bf027a353411482191be500066fd810b027a3534002841d1be61c6c03c807b1bea37fc0f580011bfa54b46f8800b01a33804078822f1bed002e085813d0916196407940018e36002c00082eb021a37b40db810b01a204f46a682211bee03c470083e102aa40a4031471b85d604346f681b70216034409e8d4d00ae1edc88a877322221c6c32c85f88e3704346f681b7021604f46a68005034e38040788df70e360d7c6f78ef719211d460f18d2e8cb304f40018d4c883b04f48f4410d821a143470285070b7e380a127c50d0b69042e0858221827a41b2109c2db1a5d042e6fb810b1c0d0786aaa907b050d042e124813d1a9a069c085822d046637cc6f88df91a7a43f46fd8e09090a36e20dad08f0435042e12481a7015a0a9c700810b019d04f609e84851c0a11e42e08e00827b381c124800518da04f46fb822b046237cc6f88df9008a078c015837706f20b6c30686a5043a1b349eb413d9c0e09240d380ed1a7a382c6f9413981de1072086c0051295042e244875081cb069c24285f90546460c94480f11c02000e6fc82eb06060bf46f680031bf503760d79006815b03c48b640338222044c3064005821637b400280ad1be60bb46fd80331a9a0bac0d38351054a08a46fb40ad8066353400282eb004a46c42fc4033806617dc00282eb021637b401281ab01ba37ec1768df3015a08641e483fd01ca380206ec0ad0066007c0d383c72026381c06782a5055e37dc1158df2815b00640364033821637b407a802700660f641e984f5027238041fd83fd1a9a350406e80b5015a04dc86b824e81bb009c01983d3027238041fe8d4d0216381c6f6801f034e04f470281b9021a034406e80cf1bee0a8c8e2413d827238040198005021637b400f81a7027a37dc42d80f11bf634f41768df2827b009c01983d3027238041fe8d4d021637b407081ab021904e6013803307b2170470285011d010436013803307a60f6c1ec84f5021637b485f80f5021a04dc698903d00025482086c02700660f4c00282eb021604e40868df28273009410e4033800a0bac0858ded217e03d400c8025019a0304234848508fe11e41108e051bfe38046f981b900f6038c0198d31021a01ac879410d9bda04348f4403388f23804071810b1bda016423484851c0a06e485f847f1bfe01ec3db872f000a009c27a813309ee0f5470183f707fe37f4a7e8d4c800b00142428e05021637b423481b908f2380407180f5217e11fc6ff807b0b4644e2002c019036a0014700803325a23532019c5f9000a380401381b507a60f4400f81a7006603c48b68658800b009c0da83d30bee0f440858ded217e038c0f08e050a02380c4098d4d20ba04e46a083eb1bee1d9481e813d21a61cd46f98063000a084a409c157141107860718027036a0f4c2fb83d1097e13d40858ded217e03d463681b908da44e403b800d1bde37cc088860c836b06d46a681e11be604f42fcd05d1bed093e1fd83f51a82381c90b8dfc827b00940d38033054604f20f0d1e9036b0ff47f34139821637b407a84f50a02350409c410d87fe47e2019c10b1bda016485f80f5004e00cc15382a3054a0a847048df31bf637d40db8079021a44540718e01036a0fec70385f90cf6434c1fe87651a9a350462a41b587a20f4c27a85f72336436433d4033821637b485f80f5003e069c06787011eda03447008d4d02aa06ac09a87e3207a000439a8032827b16dc9be8e08821b44448a6813d102619ea085c10b021a37dc1518df31c1647a2086c10b019a043c0868027004a31b470b8df30c1a0f640a0821c82e737cc0da8e068217042c8568dfa821705cc2438173021e04346368c45021506d60d3822b045a37dc7b68d4c8217009c0b9824f021637bc013810f03c243e407a80251c0a39c46ff81b5065209646fa4e71a40610a42c88570849f143469a41e182e6093c0858def036639c46f9805b00ee043c08690bf003e069c636824508d2033c8248e0503c211ac6ff850d188a55420f0c173021637bc0d98077217e39c46f9805b049e091400f81a708d2033c8248e051c0207840778df704523532824c46d1c0203c486e8df6849f007c0d380d101c6033c23e8e0082e7007c0d38e0902e6034407180cf1c0211ec6dc41739c12042c6f781b31ce237cc02d8077217e03d4013802504b237d40ee8329229e093c3158dff2092091487c81730a9e40bc6dc5049821a042c013801f034e11a423a846f0852381470084952092) (q (ReplayFast.packedGroup 6 0x28a2ac4c5310a72293a6afc1571abd4ef69de85ecaaff050408a55798c3a18845c453bd991a08142fa4af983fa4ef2514c1690b0228a23bdc0c5292e1dea382caf90e09035e0c680d695f30d14abc477b8d9a1dec57c5579869a286aabac473227155ce08a926a8d0f0d14399912b226a1a1ca3845278d560e0c247852719b2063c222556daad60d149bd53d789764f5aab5c5832b8155964ee863b13c155765d28655174d4f5e9eb856eaa8b07445de55379d2a053c761553585360a5c794552792ae548e0e88a3aa7af12ec9eb8cf2aa430d149544c5b8a06316c67954fd8d2e1a743519502a86b1a8434b869d0d4607c48fb50afa15e15d2088c11103014fee1a6917c89f30d3483944ab8d6612ac2cf86d127f613e2220c59f091e1102a0fc58f28694c9e32093269fff1adc7ff51138352444a6fac5371be94c7635c931c98c710946314c9d8c7e327286fc57f21bd301e0128c06a7631a7c9d840d78366035a154c431055141963289064a0ef09dc83b50f18b2a507a208d0f10821486e03e921aa9f7034cab254ef82a6549aa75c1872a4532c629d8cb0a61719249854c7f8b1e31fa47cc40711f153a603a955ca17306f485c54e781d656a2a63c6f50de619cc1fe86e9079216b42ad83fb0b7e155a9cac2d127291c3e90f870e8d0315ec340451581ee1452a5ac2d9296951763258ae6a417482ca2e511f8c76447a605c64118155046361860e980f006460353b189824ec29c2d411270941a62c19068a8e30ccca75519f8b2251c28b2c6e922c915f62be919ea6bb0b5c9ae530b8e224c2a56bc36d15ad2f762d18bdc9acf0fd4419456b8ad6359a83ec04f20f952ee0d8956aa96701341b7844d077152be0df8d36a91f04a4091926aa8eb0e8c22e50d186da43428ddd1bb0bd14b6696c81cd03a2292296cd2d9136d4ca62c283890a5256422aec61d184110de3a393290f3210dc2ae54698b4653eaa2cc6c50a7a1b7aa26c64b187d418e1a09062a2b7456c34a8c76a5c719341d6874124121a7c2ea957b191e4b8a9d7c7a305e13c0e35f8f02a03f086c80f85d50bdd12b624784ac901f04cc9d747818b4253ea256d573070a1e02195c769101d03ce25386b30a52160c8338849108e21443f687f50f3a0c9c90084fb095a171c01e81ab029e046c07187570655024604880f2a88f206420453af869a0b2482d41f5842a07d28eec68b05e1418e1649062992b1aac64a50cf8d720d148ca91dd0e19157e25490cf0abe045c9d753278b124c9a951c6a7254550d66728e0d18fd17f62e585fc8a4b1494a1a4ea3876a3a8aa1ec3ad24654d0637484b526822092898c63b0c862aba7ffc5cf22611cb60d781ad0e59299e2d58a6681130cf4044858d1ffe09c25eac6a90d562f52a16c5d904b1508e101946ca82b1914ada5407874648228a9c07922a54f5e62d87de9f233e447c9534b8ba24d2a82ac5a320a94f361898315055e06d29ddc355083e089c21053b98af24f7a9d0c3531f254e3e75a81551b394e2618d8c3889bf137c37f537d8b96382a9acc2d1279928362c38a0ca5eb0b248b752d18f8a17f2964c30d132d4ac61a290e9250f16ec95452598a6e324a8fcc655285947c6345943ca3d307142da44cf8a26133a8ecc34522f947162cb81a4a3370b44352516d8b0a4d62627c2df062919ae3358c4ea29f057440d511382b64ac2879c5031cc5437635082d905ae436689e9208a17f18eca23508b874655fa514d08b10d61eac3ff9415065d28165148a0706662812514c339066a28a266cc6ab19b142be0bd8181038215ba6e9cdd5086a374a856cc3d07a142a600d8025025d41ee01280292742246c1dd506d824e0484935505d80a22112824c04d108940c623385912406117a814c1d1167510de21884370fcd1d5607c87548f0b11c43c25013834201240cf500782124b22414cf03105217f27f3c2d11edb392ca114f5d991a55627abc04925e93c4e02480a09b7330f41ea4ccd8dfa36e466682e69e17130c260900e9e0b528ca6186a49e0343fc5824ef78a5231e26d8c64b1b613a06012801904113996022806c9c8f0cdc6344e3f8b2a4f7a6d4c6410c763012482c9051eae3c9c1128dea920b24146d482331e09364671f8e471b2a17046c84d959e0208b46ca4e478466089c6d285c11b4138fe71f8f250b823c8271fce211c7e08942e08f549c7f17046f44e21a3b23d3a70bd4a305cd17c685785f09c170e2492c4e09875e4942703c5d12771381637d84669c070804700c12705cd08ee30e81f90c860aec2f192f3103e1e1c0b0823a9bff3e5c7b283291dd937f616885d1279a4eaa6fdcb43066e290a6fcc33b066628ca60cc5371831097629495a48017002c7238e2d04ba38fa60cc51f0a563062615c5a3185537de6fa89e30a2627b26bcc0db2061359e0e0911282b3539c0ac8e6502be35e20acc15902a6359a6fac529250d37ce4e5852913ad37c6064821a9bcf378c6f387071b9911062bf863d082a110486f4def896a1abc66384f10a220dfc9a64ded89664f426dcc39f076613a4a3f4d4d85aa048465d4d41874255d269ec3a709de1a7c9044cd58c9e17ca648c3f50ce531b617984f720e5315612182c9069a0cd41964c1d86924aca5b6c6970d2a04acabd8a0985ce252e1bf94e8925b0dfc9914813867e3fd23fdc5972711) (ReplayFast.packedGroup 6 0x2b0c39e82e7022e52942688d0cac9f192c1444791ac9e18743c88bacac9f1e4430e952116dd593630e8baca3cb0b4417f91e5028d3d4634f85d72ae213b26f1cf51045a378aab8c12d2ae1587e2da8bef838215d25e5cbcb2c3e2fba51ac61d1469412622e904908c5498633980c124c1592e19d8a04ac3b427c0375579aaf21874310961cac93459ca6a95730032025caed4b5195862d42af4d4a503492d4636786a71092212c5a890410aba3434534d5c329ee29a25a8ca5f16a257a25e5d61f0c7a2f2aac1d58309d92036357857b0b422032b23c6fd0df619d2b22d07d09e1590623c90acabcf04140c040f38b4603ca044c645011155c6092802aaabf0aec8ca44fd8d9612943518319026213f2a7cc12720da50cc72554db825251baa59c1792bcd4cc637484b526ba55ec1d483a1072e301c015525982463cd25fdc5850b062fea8c3c6531fe9438e9358e4aa0eb13047f3502982060c526a5d4b5282d344e2d1851d24992d4619d9570897b12f4a124b4d820a04ba527c5830b0e293a52aca57067a2ae2529c339254528ae0b4963c94530cdc5144461867a4cc20b4c4612c762d34b208169145614dc4d44a2b945616fc30e8dda9457073c52a41699176324c9548a2b1092211c3d5963f2abe294c0b481cf170d2d366d58b4c94572cec0e78a2a969b58ec1a994da8fbf0cd49984461ac8211843ef8b4d16a226a429b92591a26211c2d0963f170d2d466a58b5097bb16845ee4d4b8a22165c6a595d296a30b242cb8feb10921eaca7c9470969b1f7cb1d964108c2165c1998a8f220604ac871962b2ab62e1428884d91a2616742d08b87296652823efd029132d1186b2086b52c762d343ef84612726344c83390e30b3a16844248b85170e1eac2c9918719e511860c28dab08c11f7e19993931a26438c2ce85a1170a1f7c5c3446183a20b247f58d131fe641d4424885308ea1eac3d9958128e246541468460969b58ec5a692a921c616742d08b4f16a21f7e2c984bb19e652842a68c570fbe0f3466f5643813a16640d050618dd24182b20caff03a22612b1fc34d1fe244d4b1f9072a0b704cc82d563f8b3a58fcaaf52078b42481ab1fc16324e158f65c781d1139111860708460a21f05a42c0910eac47588c276562bac5602748e2536d8b324db2af2c6bb0e7a44ac3d0886b0b3a0bc4179870b041604c432995e4ac77234c57f88d3069a2ceab1ccecb02aa3732b1bc1f104ad42de35490b6ac6b07e48bb56338b0e46bab18c0531fd12fb630b8becac5f090c9ee480382d2200ab16c4b32849588637e8288949b161c2c28a4caab713c4b0284b9096e08040fd802a917722ecb108b3a9ab7556c6974d579aae356c218843f1ab158ae2cb84ed09e612dc1dc804d034952ae27894ab2bed58a60fd8fe8a967165c27894b3034950c66bf819e951f50c459d8339151d588e0959622ac4f1a8c8565625837e067ab11c6a327f13f7685482e68f0f07e494582bb103e1e1c7ee4a3b871226ea45ac8b514760cf4550562186660cdc51d561f8c8218ec5e7561d83a2270a94fd327253d586e2989116969b2d345aa536d813a31640d1840b26d94f5684193d527855866328809d050d575635a91aea22f4c9c88b5431866a0ccc5504bf197b650c45f855d3abaa574ab0bc39b0f4d529609394a4a8670854a19511d8206051a6e9d11d028d355e6e98d56992b129c64a56158406193c76856138c8253dab08c4a725e95816b0282e6ac1f04ac63e86a32af558360958c7d0d4613b2873c5b51b2137166e285c11b81124624890e68abf3cdc6de822d1f2d0d2e2c185a10abd083e164820f06960bc2a3ac64d28e9582e35891aeac131abcb03c58d235d33062c78cc09d831ecc9594e919d823a42b02c6a309e156b62a995acac0704acafb5601845e088c6cf55ff8d4631f2afec09d0ca20a2286bd0d729754ca63209328a06f19042e59036a24304ac890957aa7d718ec9f555fb845e368aafcc58718f130d6afc8c350c3e2fd2afcc6190c262fc2629c05318a50d6e066835aa47b19341d68595247933ae1d385410dbe1be437d8cea9fbb184c7ee55f78b2e13ca64dc6930d2a150464d55f5843a57ce2ea81e30bdd39b68e682809c2739b40c781871c251e6e0fc879b193957c62e28fd4abdf0eec1db864d2455387e03a807b1c3d57b635486ab18453cd67f484f099a7334c79a4df7983237da1c8c4cd007a0e42725c6e90d4a130626184c100550dee1bd8e4a80670f14019802aaae71a7cab955eb808a019c05f90a10c16011403380ef011e19daaf4ca050e7934fe01b818d1a7d468608191a1028d3ade75b8dbca35f1a9c8d74483890610a2af3c4c3022957968129444a523020494855e3979a2ff41c38c089fe73fac7f992c6abc34b1481255df8b7e4e32aeec4b5098604ba73ece7d00014f1ea4b93c6a3a347440ce55db833a06942c994c8abb342241a955d7872a467a8e8d1d12171575627a8fc10a3e27229dec64f277a07f489e52f18b120e249788e0aaba73f044f6853517c957460e084812132009c90755cf8d2e1a8430755cd88c6497422e55c1a7a21a7c65150698b4241a265ec6b71979516e11e833091db0d04476945aa7b71aa49ed55bf92b219044b04039802e00e2ad4c6b10c2e1b4aad2c2312329568630b8a56ab231684a904a298b42))) (q (ReplayFast.packedGroup 6 0x136c35294c702ce391a26ec6cb05a20924096812524d6180c1cb83a109c255c49b486a5042a1bd4379909f0cfa019c2aa44d789ba55e401984d703011576110962889af1b3c84f84d70f22019c20444d7867e1814124851109ae556ca6a91870ced13762ae82492af200cc168818109fa1b2c1d483f711961a6c26e8fe9042a50cc1e483f90ca60cfc3358d7891971a9437b84ec8abb55e40198181067e1a7c30283c70ab9181627784f10a221bf437d91870ce515760c082d1006655e41d48249213e157433b866115aa459cab9455da1ca46fc0e1957289fb12d49388c7f0b1e13c40df83a121024a5a0c0c2d100661b2c302855d0c06060426d91090d490606365803305a21574301957903020a9682181ba83031b2c01982d10aba180cabc86050a7614440c08249078e320400986a509ae1364aad82a50cee194c4a484fc854b1b2c01982d10c062b0c64080130d4a12e435782b72476374cad1921b212e06748338853054a1ecc4658c692c964dda689c1cf146307344d5459b867628c22aec0332af2181429d85110302181c12482d12af21b2c36783c70632166c2ae86768c0b0604abc80330792181416886cb0492344c0968db709c23fa4204821523420c626dbc60321221a941e390789a271b2c01982d1030255e41e486050c061b3c1248d41078e320400986a50f223fa410a94330632194c6e984fd017a019c20484dd0cd6370a3c8c3a908120114a36460585a200ccabc86cb0d9e09242ec86071ea20f1c18c86fd0df6166c33e46038dd212d43524181806655e40c0853b0a223bac2aec6531a2615720c0c2492af23bac33086030cca19a424c849b05a200cc365941f1902004c30286a509be00ccabc849909363baca0f8c810026092433086030c0a0f2433686530942060400d821500ce36da0c0c0330d960b44abc849909363baca0f8c810026092433086030c0a1a9425b84b9079219b432986cf1fd20ea43c8818105c651b40e48045060636de27e88cd1b6e05749f0460585a21b2c34f85d90bae1814ab8831909de04fc1d493429dd755e41fd957900663a5e12486cb16de085c3018215298e0b441e283f50c0e55c440984f3044248ecb234b6f8492183c34f85d90bae55c45b74e478aaa10426f3c70b10e61ecc1b08d132c9935e67fa8d791b6d370e28e85c50b7e3ef47c3964c9af314742d083088fc70ea43f1840896df0fec1fa84ee9197232c8ca935690273fa4a6047e3808613ba3c8d4db2bed180e24c84a1019d0c2ea85886a8613187461442f98df61172155c5290c3a3fe20dbc2ab2859019660a921e806755e41e380332af21b3c175824900ca594c6fb85470c060c2c17c83091d8a16d40e08eeb00ee03ec3c88fa305f2038c1848f9306163b140db82eb078a2524a4b8fab08de0a7c3f18eb1029e010c74b47919f263b140db8ec507fa0fd46e18eb11af23e72301c6cf2ca637dc03280330b3a16b437482a58c1a12943c840658066594c62582d10d9647a418c4033aaf20f1c36796530a8e00cc1528217042a181c4a486cb2af20b44a638677078a019432586730df60b0c3678249098a019c0158e4b0812041c07f920328da46dc231406584920b14032802b0412041c17344c58036490a152c6cf2ca637dc15286530c06204c27e40658492006c00c8065098a102227ed579078a0b4435786cb29861a9483388470fea13f42aed64d1fea0d1430e8b6e854b1b2c16880332ca61abc36785471bee55e4124860f0cee1a7c2ec85d7056e166cad1833f213e0a948b394d51ce215dc92180672ae6102408b906d06fe4cdc35390671092214c3f687b309aa157468683610e7a18ec5d1459b8bb20b442cd923b027e490c935459b828e10cc0818e8128d91316697813180a20b9a019d5790942126cb2982490262166c10b80cf1292085410b82d12ca655e43658249298e1a941e292e900660bf48b384c52112490ca5295dd204d1316162964705c615cc81340338d964ba4abc83c505a2531c3528215042e594c12480331ffa0c4c08784c5005615cc92182c52c8d00ce36582d12af2531c35292e9078a085410b96530d5e1b3c6fb82490606379c92180330391379e83388490d4e092456182c52c8e379c2b9817725fa31a4502833b067a391c5464de7894a594474084c48b3704c4168957909361b3cb2985471bee1b2c3078653078a0ff497485570d4a1b3cb298df705a2204c2cd4b51a04e532a2cdd6530d9e37dc36583191afe043c262924d0ae6164caa74131aca61b2c098860705a2043418a81c323c904c630386032ca61abc3678df720ce0924abc849b0942175c97785d90d321a7c168854707fa04c417f8de7019206fca16857716a23e24434859b294a59227c4c64b0492591c14282831f124bea5a8c24929aa591c5a88f89a94a58926f3c33f0d5e1b3c6fb90670a8e439484a96470ade379c325828305be35b49f092a89bcf439436785471bee09246f38f8d16a32d447c44f8da94a067a6f3d4c918a204848b84131aaf20ff41249653093612842eb92ef0bb21a7c16886cb063204c46bf8577273e379c064813f24d63e34921c20105ce404e024945c9f1b211c3fa88490d4e2b0c162873d2c8e404c5a88d0d248659326f3c6cf0a8e37dc1248147019e040c8b882c11bce08d47c65653879255e2b28c7ed273e) (q (ReplayFast.packedGroup 6 0x90c5a252e195562efc62a8b44a5530cf45554b5b8b0a2d6a94bc65315320d347fa521f863a218a589c63f1a8922d6abc94bf2af21b3c01988b522e24a6245ad579243e1b3c04986af20ce214c3d988b5006618845c18b13156a0aec9fa525f964e15fc58e521faaf200cc3679171253255e43678093243e22d631088b4a43f00ccabc91710d5e48cc1bf86cf0126419c3108849149e487c3f69201156e18fc5f15171a75607fc9198053049217443649171079e0d4cac286a5097e34ba924d2690ce5490e1998339153148a612188b6a43f293c63452038d9e05a28b8c249226f0f34a514e9382063a4a7c3c5eb1f0d43761ce95c6a1230aec4464ff98ba20db49b84f098c2e298a6f1c6152a8218f45574dd38c8e501c1d185d31e11324625f8fbc979b4c0c2ce956295f3174c72245518c9e2be2086c6930d421a6434f93cd0206051c06481c302190c1e30b8bcc85632fcc31f8ab8849b1d0412485ed0d3e1a64349964482eb1cf4ae1863f2a8104fe7238012822716c433b40338066191c089824d027e545c2ea83a70d3e09243a0957109e24ea4101857909de1444abd86cf1ff244da09fc1130066093436784df1ff2191c1248c91040e080c0ff9031004e05d42a39203294a218c1588d7f060e067c09f86f71ba617ac40880a503390ac63239031004e301c6f182b1014a028c0609446856300142a882b09bc7191c818802709320f62158c5ad000a35b48b893e11bc505d60198647049a324410381ff2062009c36781131ff2092486e86cd097e050415882df022a480c603817521220fec9e052038066044c1268c9104061b3c26f8ff923d347a489bc7910d4e324c87486171092284c5318b99282a2ab2818c2492405324612480330c8e09342fa83ab294e0e643678ff91eb6044c6488e1728ba3d5c8184c918d9e00cc126811319221abc12486470bea0eaca53837f1ff2137c8f4879118d24e94a86954c992300cc12681130d9e092432385f50756529c7fc91371eb605042d890310c8e17bc2fa85b10d26092486e90910192032ca3b82871921480e89e8c8d0bd947a630b8bfca3cb1fb439e84d52749424684880cd043648a2848c24923ca19dc2199090a3cb52448ac83189a6b34d43395171843652449af51378c8e09242fa8f5b22794246a6a925f063104362ea821b021940c6a5e8c5e9923032491d949282271b3c019824d1ff2092486e86472296542436593ab0ba20dfc1d5839907f2403c0ff8e4b273e42441e485471bee155c69284a50226107437d8c910ca640c2648c6471922452a848c6cb0d9e00cc1268ff9049243742e8864722960eac9d581ff1c960e6480794bf07f2542489b83c90a8e37dc2e886cb0aae3494083810f022635b46b0895912ca256c9ce895e96c314745b050818d96198410b860ea0f314a49d25057992643a44249249274940c6649924d1092492460a5027a0861404a2b4ff9a80e17542e9869f0746126c84592b904924374323900f040e080c78480a51ffa10249718a47294a410c7fc817902293c2622f903121823c227fec09f224a52e27fcc5070a8d3ef6366946a94c7073caab4a13942619145314f8789b21a92644c2df27510936019824d0d9e024c7c386211912072ca934faba5f60a127d1d4e70ced3e3636684b311953c1e3508f069f133994a6b85f49f0f185c31089c499d30eb467493d09e0f1a4c1584ef3a01e174c9ac4ea7a0624c7c22f4e458baa55c2158c31505620c4a182c2a306092d4624f8497019d0ac6af98ca0849b1b3c019864704921b2c91993ab0ba2014c126854b1f820ac43a09371042a57ac2ab8812856300cc91993ab05620bde029882a85630934367803324664eac02985d10d96024c12483ad073a150c94c9371292e0854af58e4b0056155c2d681071a4a0ac40898b511d4e3bcc0c386212a4d0936367803324664eac02985d10c8e09241e7824d1e0e1d042598e45084e53043799585213e0bdc251806b0aaa19cc10a9500849b0f3c91993ab075a15346d58f872b0a155c84f824c9f0f174412493589ea3051c1894eeb86720cec5084e97868a4b826e1caab066a2d125fec5830b0a2ff25a3caad066a2d1a6dbc5370a3a27a26bcd05728e52fb629489dc95ab0e5ca374a678c82547a019c0330ccb187433286172a89281630e85370cc9252630b8bbc8f232814b258337067a2a32334c029003a0822332c61713ed18169388481030113f625d8a6689bf185c12e44d78c3a18845f64181896a163c082d0af020a15d20b3c0bd27a500ce019957902ce06041688249025a049493586cb0c06135a0c0c16705a200ccabc86cb0302180c2d684b30a76232a0c0c167006655e434f818109bb13bc278853b0b1e16b20c0d57902ce060426bc3c90b590606019957907ee331a0b3c2d1006655e436582490302059c24d84a109ae04b4092812b1eae019c93583fb1d2e19a4332866d0822137c35244d7aaf2059c0c0833f05a200cc36784fd07ea135c25984dd0442535430284f32c8e0b8ca36865305fa01146bc4605aaf20fec0b344dd806655e40c08167049213f425083f509ae12dc25984b90d3e0cfc033802b042a50cc329866d1af1135e1fd84ee82cf55e4019818109ae137436582d1049204b4092926b0c0604ac30290430376059a302d09f0301059e78980670812) (ReplayFast.packedGroup 6 0x165c09583f52ab507260ba81690932128424d82ab0c9600cc1248ae5058219b433883c90866531c90885ad1646131405081e116de0fec924869509de5524af3835303912c8e35186970e86573a572c4a10936192c7d59555286a1314050828903f647d45b786c92c8e2b943498b6e95cb0fec3079269287d2b1620483c50779199601986cf24510aae0ba80330d9e48a433280330d9e0c741558547158919960ba80330d9e48a433283c902d12b16019934927412a6e5a3833906662a6a530c3f70a1d137e26f8c6894ab38547374a13a486370a126c583174505d60ba824d0c8e00cc0b486cf0492252482694a703fe40c4013921e940b168461549498d420b4c16a90d882eb05d433248938256503a30bceeb25522912183c8552aa206ea126c30702ea05a412685110c2e28123a0c61d1291185e12486472a2e1d047228d3c849b0c1c0ba86af02d2224c3239517074e1a7c9d48a13049a15e43c88616849b0934278489382ea1abc0b4861d12923bac52a849b1126185a52aceeb00662cdc52a8b7a9427126c6c34617a1d2185c50944df95ca2b12183c17509be1e440ba8169060e29846c392fd02ea00cc8748de3166e185c5728b229b0f374c607908a94c305d40b4849b23d10c1e3c880330d5e361c1838a609b0f1e440b4849b25fa2b0c8744c0f80963ff25f6c53717d9284e5098ae528d6303a665c12b2c450c263678033063905d6019830902ea05a4367824919270c74645c12b224231b61718c2187520e5ca514af782563302184caf7275605a4919839902ea4ae41848249273e301c8074af795ee30840b44a899512260a628c58916012d762c2858316392bde1849349250d2b3e19a896c94e70b8417481272945293ea5282e6916b5294a5182e28613293c0b48033116a41e4184917128a6512419c8c6c86131b3c1848a7323620cd464548b5949e05d40b480330d9e092445a923327560e6490f48b5958622d435a906718d2212453987ab0c3a4b8255cc0f316812a6654c8339066629ea54ccaeb066a29f2530cc6916f60ac2527c1692572298453991b1066a293a539c33906662a62530c03302d24ae424d830905622b3c2948b7a916b22d457b833516b909864c4858b12a105d60ba857902d20984a8488930492192424d83a10376119c2059163078a410c31384b5198204b4a51809f188a455a130c17502d2098495c92fc84c305d43678a610c3a0982530c17502d2126c5308511060f1bbcab58b37060d29860b4861d15710c1e2c18306912718749a3426184c241042c68a6a84c3162c2c48a6082eb1e44130803322e205a495c950914e60984449803322e205a41e392b924660e64214837f2a12191c92485b50df631442b98c9302e9224e019917102d24ae4a84923b112629ce329803314e6324ea24945320f231b6665909094e700cc8748ff5249a378c2d190fe9127191c2e888930ced05d635390e920ae324c9d284a9094e2124616817514e52dee59b8a3521d122364468aa4966f3fac42987b31fe64c1c9fa4a89936e25b462a8994946b28d4543863b151128d631f8643166d223659f8c55174d188659e8c551735098601986cf063a0982184cc2121d10ac68989321177d09861308a7905624ffc35a80330d4e1e443828a3506a61cf47bd82c90f4208ac17842b18066098453c82b70f221c1451a94df06a622347af8a490486281a130c26116f61e4494b803306a605a49a494151ebe0ac41848ac30936188433b8511230d0c2616486af0d4e1cf439990e9221e1e84435963f18da0f241844b7b80660d4c3c882b704c205a4357934916f6194c6f3942d10aa2b0a5bdd4df1ebe0ac43c8923b21820adc13081691f322dec6c386391586126c2ca83a108ce449490d95cf05c1361e35387330e522234887963f064a4b8c9ec8aa9193a2ee25bdc6a7153246c480886430c4a2dea158c2b115ed09866c38791252e0982a16c6a70d5e4d244335297a99a50d41704261a69200cc1a98169282a2d747bd8f5f059250b45618acf04c2126c33b861d0a524a5aa16c6af0d4e31a428895e5055550560e791b085630ac412188b4a69300cc9a451b18c3a2d126c3c1690066361c16991b12b9e308432994149b0f0b846c382e2a82b00cc7fa93498c3a353a5aec2b1116a0c1c31f8b5c94f34d2453c53ff806618745124d879d02361a54cc61d15313f761698fdca47b151c2044c2187920aaa57bc0330c3a2bda5aec52921d12b3e9ff8acf0c7e308255cc6212b79295601985871449293e30e8aaa916b00cc30e8a868c4306ec6739042860f00cc30e8b28856300cc30e8b3682d305a4367942d0c2e05a431088b505620c1cad0923d0d4e2ae4a0a8849201a2712158c03302d248f4310957916ba185c5278b19056229545eb86b50a5231a291ec0330d9e135c914c31d2c292d762ca8649075a48f49d4824d824a0932572c6450c7a2b92562cc0f16462b145cc922916b951ae353906702ea2122a16c09309ad3eae7d58282916b00cc30b8b1882d300cc3678621116a52fc0b4541f83fe3fa29abc59702562b7cb0684ed0972403a45ac8b5006655e4323874126ad4f4e0c08cc6a7a34f44559863d15754f4631f8645179d217e328885ea6bf0e7c16995709f4709f47d15357a2e20f4432f90c108f219da9a1cb0903a2263a971caab177e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214c3d988470f3e1ad41a0951304460d82258c58503f22a421b3c2f5002a18ec35a81690da2212440b922d0f2249bc0fc8a0685eb005431d86b50d9e0c740b4864b05ea3fac9fe884910a607dc3d587b328da0b84acd82d305aa03f4a2e8f1300fa01240158c632b7657540e88ce885eb005431d86b50d9e0c740b486d11092211c40b879f245a07dca3682e1058e0b4c16a945d00fa0294024802b01fa0284631935306a646bc6748dbd0203073438240fd8c9602fc16194fd0505005636781690d6a18849fe81f70b4e1a7434b86a3111a58dc9a68feb10920b1ca36811705aa0c741bf91210fda205c423863b002a13d407e85990c92522c53981010c3613249178a2b1a8a575424d8333233e2a5a080c63b20ae170c5bd40fd8d6a4d347f588490d4e17348b78367108e18ec07e929f09924924aea40fd9fd621248638c710d6a4d349fe803f0b9a18ec82b95d5020207e4549401582d21ad49a68feb10921a9c2e6916f06ce211c3cf82f5218e31c43d593fd007e18ec367831d0a8e05243598ec51ec6575407e81db0992324c00a85250a9e12c491881331335223636781690d6a18849fe81f7063a4d341bf91211fd6214c3d98849218e1eac325920b2b3621747378a7314563ea41e185468c431ad4367831d02d21b447048849102e1eac863922d03ee51e431081f9154a4a7c551462182d248b40fb947922a20dfc367842f0b321924a45888d14e6186c51583c50c4138260b486cf063a1ad470485cd0c761b444248817218e48b48a881f706fe169c83c82c705a651740528e1513564ca44d64e1586a61ad436888470f3e36f470a929f069a2cf26dec2f302aa36f2704ce0928f149be2c39498a4db41e4580524d83a225f25ffc58517fd2f0e0b485831c8a46ba310c6210c92126c523840b0c5e319c32a8bc2a4930ccc19c8a90848f2a8c19a8b3c82033fac423879f10921eac35a86a70592521c45b824725ea0bd408095aca4870f0ca51523992f248c44d0520b8c76482a90fd1050c9e17bc35091b0a4372a1c9938a80a4174ff42e6934d23d307dc1bf90789a3f347caa4819ea3a73aa40ad8de4a3634134a534d4d9a9a4ef288bcce51319286619d83331431407e31f95b49947328c131901e953b241c54e501f95f248e2565cacb14353d768a48f5d19aa1a841104a2381a6288a69fc69b203d345e3518d16986b14a488b44d789ae30d23aac0d91a7d12ae28e84aa816300843aa400d8162003248dd0dd12352a3654691809917440c6455187a2064d5a8b8c5d92865458e0df90e0a2af165cb064c638b22318a603c027180d43762e990dc9c3f01dc70f51478d4e57b2878c4b721e141ee37b804100860692642c583259d20a62c18c848d7f1afc4144ef78b063bda6c5c2d11b151d1607d87448217011c0854a238076288a80fc69f27291456018851485470a8c80f4755803641ea057c15f0ea90036057800c85370a6c8a3511f8b2249ba887d20f241542462c4911e981716246054f5da20a3d72431c86314e541e6b0c944118b141be96c863b20cf419c0e7929ca0cf29140e88960959707444a8452595962a0c2928972952b014442b459ba502166c54a506386720ccc4b55057a0ae2a9419a8b3ea0af0ce41998a92a08307444d04ce999d20cec1998952a063255419e896c9ffb286c19e8a7c9feb2bac19b8a1a99d3255419b8994952b4a045a04a8da20649b2359c6b30da2211c3cf884915321e4437786a7269a4ff42e6837f03ee583c54a8a8d066a2cfc7fa8b40951b1a9c6748aa72c222a3254ac7910d664d341bf93fd03ee583c2e686d1108e1e7c4248a990dde1a9c19c833319d22a547fac4a72a2a4faa722ce45155e0cd45a44e4586720ccc54e4b618a723912579caf3147a0cf45514af386720cec505451796c2145c298899c8d671acc35a938306662bca7cccf99167a0cdc51e4fab9f562d2419b8a489fe71a54b134fab86760ccc51b4f9986760ccc5164f5fa8564092302c01d0136014496e4181830210a40658cf10c093c2602883bc9dd70e1c1c289ca9cdf0e1c1c28b569c8b14844d746218c422a8a70ac1d128cd252e2a58fa88e3f252c89044c98d4e17347b084c90e3d38260fb93fc9c0f440cb078c2118f9379e0a88ed89ba71ba483784bb284929be2c38a6e9b8707dc16f93510bd1361e2c091ae9a7b1a8c8788d168aa7160c594432f8d4e1b4442487ab22de0cbc196855304862a1268bc2d32ae23824a514ce9954a2a4c565906312e5324e56685831836090c634c57b16c530ae2c1933896f705a4aea4b6f82d24a8a5a3c37f26d92cde11e91d29127165c4494b238b0e2582536c3a12ab529961d3812b2c1e55ec103941e84fb09f468b4741840e381a332c5290a6e2622330c64d19d1162e2c08bf88557160c2c38a6c83930724537858914c907262c5858d17fd05d64b0858d13a105a60b480330d9e09241558c93039205d43328f090e810c2629d8cae83c30e9c9d441c9806605a40ba82ab039207843308b2303f608643259507166e4d241a98309011e36f41168f36966f0aac0ba816903922c8c0fd803303c2198410c864b2a0e1b3c18e934906a63dec1158f36964700cc36782490b4e0b4c1e28ae5aae251b20f0c0330d9e0924a63867705822c8c2d381fb078a55c49fc41c9855605d40b482490392) (ReplayFast.packedGroup 6 0x4b1c32a83c912f50bd613886b502d21b4c42487ab02ea083400a86cf288648c428b4271841e08340b4918b10921eac5444175841a00542888169041e05d417a85210c2a09c46f682bd0b86575215ec63f0c7a25c2138c6b502d21b4c42486150a221a9c2d482712b86198415e45a98d6a05a436988491096185428886a7074e33942a9863f2baa15e42758cab021212dc2d48263201e57022a9c51d12e9148617a8175041e083435a801502d225b44aa90310c7e14442908ded2c0e26aa290c51116c226a41d38ce51b0e26c217ac175002a14448c34175841e083435a80150a2205a417a86d31092205c3d585210966154c0ba87a706fe454491c41758c2a1ad40b48ac302ea575230ac33b0672253a2a9c51120e1148600a820f05ea154c0b486b50a4105d6369884b10921a9c0ba8f6106fe33942d4c5a92b8616044e745a992be53dc4ac4553802a13f628884c98d9e064a17ac20f041a25b4a1089b2841b1b3c10682f5063a132217ac2f5041e083400a81690d9e36345f6863b065e0cec2c395d4865f14a44d642f58d9e0bd410191051eba0e7c1d994a30b4d0bd6107820d0d6a00542888169065e148425982f509fa0cec2a995d50c764b6a2a9c579269e2c8a27ec53312ad0bd635a8855049613f442a824b12b2161417a4521a85218ec1a084fd867658ca1a0c51d12b90cbe4aa89b30b0e18ec17ac6b519d246ba179c203074e3d7215ec9cd0a4226ea138c95d0a42255a125c63b0c7a2742106c20f041a1ad40b486d31092431c36780150a22064c6cd8df704962fb431d85cd1ec2400c1bf81f720f237cc1c485852baa0ccc4cd424ba20a080ca36824b0b4d083e29b8014841b00540b4820d041d092e0939242841f1b3c2888193252a22244d686b523162124863820f1a9a26ca107c63b0b9a3d84801838906fe07dc83c89aa841b1b3c00a85110326514494a853102d22cfc7fb83c92ab9064e2cb8cca802b00540c98b0d040b07444c94193802a05a435a86d110a61ecc0c989b7040a25f495983411349081600a8193136e4b6412d889902d21ad436888530f66211c3cf88490ffe1eac0c289a506660b241a094872a2622dc10782f306c206a4106823d049603ec15b82bd0f1a1e3c8a09153222243e44ea813702de10347f14193802a4b640e886b5002a1b3c18e82051c8a09845d38aaf0d9e064c5e185530c29064e5df82b10325098626f82f4840b0054367820524522efa102c0150d9e0c741028015124205a435a86d110921eac367831d032619045cd809d04c22e9c4148921094e12a45d88bb909fa16a42198b49228208f4ac04261825634f4a1c419382d21b44424881703263bdc5d3420582d21ad43688849102e1bb43778193174e4c9c2f38cc5173624b45c641938e3e51e200ac1690d4e005430d89830dae21243ca820512d20ce431f82bb154652644c7832f12a20984ae18193130e09c40fb8ca2865f005430d8983040a1b3c18e832e840b05a400a861b13061b3c18e820512a20cec35984c9131d1ace4a8863b24dd081600a861b11021b3c18e81690d66218c4c7820511d6526431e88c5130d218e36b8849218e205c31d85cd25e645440fb837f28f241e44c49327130d1ace00a861b13060ccc4c0461b82d21acc36b88530f66186c43192b303961c12431c015111a186c35981cb14051ace0b48015111a186c50d8ffd14fa18fc937461b911a0054367831d10c60cbe367832f0c7e28d431e8a810aa71acc049432f82d21b3c19784df1532526404986b316b90cbe0b482f5065e0ce4551855329310cbe0b486d71092205c4608a871506173497991512436186c0fb8a9914f60dfc324920305c229cca4c8cf709360b1c357919f065d218e44680150d9e0c7453e88e102d22a8c58488630052095c57582431ec92a8e31f90ee911b2a8c446801503962b2a551c015111a073450d48eb96ba2316049849b259922360e880150d9e0c740b488e10dae22344248b090fda137ca1191db10c62c0c08b837f073a314426a488d8b9a18ec367831d0dae4bcc42481f7102e431ca36947922a2045c581837f25e249b2310ce6522be51b226fd12122060e7c43143ada322457c0d24015875a073c26f83ad0d9e0c7400a84c902d21ad436888530f66074460e894e875b05a4367831d002a137c44684c9075912c61088ffe875b1b3c18e84b10d6a23ac36787910c420eb4919870521392236367831d002a137c264888d118a073c0e8895b129e160c58948c58d9e0c740f09509250a44bc531488d802a1b3c18e84df09921ad40b4888d118a23ae0e6903112da18fcafc48c582d2281c51f863f0f223bda446c1e12a120c1c1039285014e44bc72688c51559132688282032846476c170935f0991215e1cf94a28c434d1451e863d2931137e00a86cf01261b3c18e80150d66322c91486b50c4205a47d4854707924a1489784de8d674374475886289bf2a6c5fe84de8c43191c367831d1da114960948123191908162cb809303c24ef41d381fd040a4962264d46d1fba404c42b44b18a9a3ea21b3d2191cd204f217ad4790256314c8904015802a1b3c18e816906a6353c7cb40158d6a05a431d801505ea0d9c9fe87912baa12c4264937a896318ec1b38169002a0bd436786b527fa07dc3c895d51aaa1324add84b118c6345c2d344c99fd6)) (q (ReplayFast.packedGroup 6 0x4d026a8ce810a2f067c0d2804b1aa109760b4851704ba5262788c0c301760314063918300ce2322784c37318851c9e15d872683df07bc64680c504353c0603e945c84bb582c12e437d8df60df2503c1cd140d3bfe2a382c521ee3bfa2a9c553270d35566aa949911013bfe6fb89869dfb029404782849de30dcc4a24ed193ea10544eb46298c5205f428742ed85da3742762c8bd1f3909ae19c826b28124aca621d03518852afe881812b2ab60ea41cb820f00552a362c28583157d09f6025827c89bf2a3426f918723020b6c7c34c37a5ee30da4a2cf09128a0b9a761c22305e1364e8618ce51b26331a75ec6a12ae5094e1298c731fb92f0e0fc8bc29d73129c28990908b030c742c04eb7843a4a14ac743418a6e0d02759c389206d3a4611082e103f62262744c5370a3a267273dc1ff1cdd154e29b85529cef3d4c7918c41044646247c54d979d6605546cb4e7181e2128a737cc8d21b130169d286450c7e493c6024e13825a58b2678c1a51c26067a51cca3914960cdc5a54c79a4d6543a636cb510ced17ce32686a129460ec42f94c01890a511a5f8c0bb00d5251e3558ba2820b041421493b3019633c42b848bd98022fc23fcc6a90ff122c629d84b318da13ba440c94d117a243446b89371162251a43dc88110f640cc4424a5f8a9a36ac6b64a3986760ccc51c45298056401c081850e83931a9c63c86d10392297c424884b0a5139ae0a880009cd339f473d4e1d868a14826abc125025a00ac1b98d568ec31d843994e1580665262709c04d1aa138262c3894e9bdb0adc9b14de78c821bc26f0c1d113ed377e0e88dbc9b834cac32a951110d536f64dc81cd149536be324849b074254ca5f5c58712cd2f465fb8bd1082a2faa6cdc589265d35ee0b081571af5364e1cb95709a9b3a840a78ece98a331444b34ca789da329c34a942694ab0fa452a8d709a2f353468b4d8d9fbe55dc33947d797ba1f5a51dc9bd1476270a6c3c8b712611f5e74f8ef10fae373a6abc12d2a61215e1d9885695df2bbc59ec34d06922cf2577caef068a2c026a8c1a5014602f484b4d4d866a0ce45a54d4593720ccc4d34bfd97fa19542484d17953e0ccc5584cd98dd23bf2265c72919b241443b384ca848f49241234ccd8d761c2c9d7886c99973c041a690ff16813036adc8282980330046068c2295e3519c1a2834915e130361c18387181930061c28387180132aeae588d699271aa435589dc8aef15c42bb86fd11d64c7c7384c858bbe419a629c1571d8531460e789b897ff3ecc6e683e71f852f0e35492e48c2b18548184b7b8b4226c25b9ca6313692d86124949a83cf079c2b84b578d3a29ce732915f05cd0a06a818280916b29cc0fd820111692d1e75b8ec2918b1bdc37486f5002656144624b139d52379c6f24adf8966484a565cdd3299123067e888c11eed2abe65d82030d425632551d4f105cd2a5640491c30ce528660fc8abc9407286490648e180a623821f4c15b02aa39aa1eec3dd14060fbc1f183e91ba9035e7c58ef51eee3f0c75480d71cb92a461f2920c95131beca6c4a878422258a541cd5717a12a0670e8e77000112f63f884bd00550f765018a8107ca0f746f04a819bb20fac7e4400b80160fbc6a84a7ba89e2b4c297897e94df009c1dd44c9999a1322534c6470be500e652e83b50072209c09591572c6213b2086c5d10219280e5018a6907be0f846f24a699bbe0f9c7e94a5d8b2e16641da4a55829e360251ad36f0ce528b619e92a29433384c1128a5485db36041768da68a37146cae94899a946226228dcfc10a35283e2ca8464941737940aa8ed894073f2c7e383ed1bad261e4c391fd1b2608a478849879e6257ec77f493180a20eea496c92d04523a42496ce8902a23ae2224c96512a2254c4a789591d7a257a1b8c44906e1246e22983b4853b0a5414e8dae84cb3be471782651e5123ae22492ee91c3506c1dd48c588ce3202460c62b1fb522de013801d025d162e61e903b215914d62c5853507da0f7c6df45359b8e0f847cf451b8a6a146c4f642e9a2be39941744899aae20b8a1adc1c706b6312a2c6c6a9217d162e7d28dc107ce3e6a2c0d1db04062a5417445298dde14a42c58a5c8aff16042c6857f141d1606505858115812236446858d0afe28ca446cb590b0228b2290c521172a160451e4575902e431c8a893c50c5d05d625a817506de15d2444cc63292d0a86afe96190542540a431c6eb26064cac20593988bf3331c2fc8cc0865f14dc197482981fa0284a2e478fa86e497a3c6d55108b91c7e50c8ff48d6b160c53744918b062ffa1c0c38109211ace40b87ed0bc21a242694665a45e493c08b8b468cc3020403e82868c3746446ce45c389661e9a2d4c5cd1ec247a491645298c7a29a2290c58d0afe290a28bc52920ad13f631e8a9089932b7cb0283b328fd0bd6861893084e316145ab420f83f6385a106d0dd201e246a0c9c09d190905d625a8b7324e100560ba8015041e064c29489e0832705d400a85110d9e064c96c4175802a05d43328175041e260c00a851102d208341388ded130e18f427e895106765822138c175041e005428e898a841b05d41078983002a14440b4898f0992254419d86af0c763d848d7837f0b02445a0bac20f02ea083435a801502d209c4369884710a63fc43d982f50a2e03949594517a89e) (q (ReplayFast.packedGroup 6 0x4566448cd5063a332436e85f1040e0b6c3238cd724121a7c2e98c8d077e05cc4758545141e33049e7814b21c20452430c0bf10c10efe98294d3077d332618e87111991401e05281a499ab32ec10186a119a923de6b6929b039623da801d15f1cca535c2f84d659aca295446682350456053c6ba4ffd839a548a7fbc9a91eb3073c4ab4ceb85b24162202cfe91e6a10142764cab8d2a33aa486c0330315235ea768081124a243446b8cab068a3d62655ccab12993fd612480831fdf020493f894c9f7b019caf5909f06212236844804f03fe22349ac4285a12a43941424f9d840630e273ec2d10d8e09a61349089024a39f461c4525874e14942f64f51a92e00ac669910b1d65223634f86990ba61b34a4b888d005535fe3668d7e9d670b647ce4ea3873a0ec4a4b4e13824a384a746c6cb1f79299e3548a66984f160c6134df1a43204f41bf840b10010b9636382e50a7a1b92172c6c71ea109a616882e5211209a40fd8c389943414434490b689971aa426542e585a237c465082e51d0239f6a0b90a321420c4c06481469be30b4461c9089024e04840b59416994342a4134c269194240a4a0b426986260c446f8911c8003000473e82691d19352e6d5854d1a9535fe16c944a9a9722f47514a1792fe073450b4c118b0a3042675c69f0d46352a10dcd7f0436079a1d7c6a90b123aca094cceb28de0ebc09484f2906f20dc1dc84ee9fd7160c5d4430b86164c725ebc5dd2bc60e245eb41e78b1e079a7edc1f11819079e25a81e69f8f1b3c299857b2702270442a9384941b160c5064fbda622040ca0b4f0d8b063c327d9c86908c53e9e37490749f3b12fcabf4f9b810201f4142446781de119a7ccc09705ad3d46168801f018636247a84f878192032c3314ad595aa561a502c5ad140a3e9a7bac3bb12624fc27add551148d3c4618e88b4874b166404c83a49e1b15ec5d04a6d8b32440c0958a6c893b12748464495819e12549c54df38d9e14dc6f94f078c862f0a6fdc1cf0e0937e60e680e49bdb161c9514d138c721bb442388531fe21ecc3858ded06c1060603290671a263e64689801505a20b9c786812d1bf63c1c3c88ce90b363fbc42490c71f56192c2908c0d005208f40c08c67082a37e26fdcd13002a0b441738f0d025a3c1c37680330f2233a42cd94f31092431c7d585cd0c9614846068029047a060431a84151bf53c1e7838f0d002a344c16882e7025a12cc36680330f2233a47d585370dae212440b915106fe4a3437e86f7181a07c4290c52115cd3c366898015006633a4b0d8d0c9e0f0054689803319d222ec7d58537070a488277fc9ad147f073451f44d38712134a689cf071dfe344a783ceff147a07444ac4eff8b0a00543208eeb80664a8a5ebc38517ad28ee7758a3a8d67045c35948038a3e200a2fec6130bf905d62c78174841f006c1074c91804e32420fac5d903e939ce101921e99d712dcb0b4c9b993633aa70ec6e92086004c24292828a4f1624293468786661a1a401c5871005385e19992b09bdf163c6f74d55a1864cc260ac6b928d130162ce95de82170e5c0854b67802e3c42560c51119c92a7628e853713d529a601381211c2d241e1c485e8911b05049e645218092148242bc65525b120c606690928c4b085418c45258d3e1494abd4581a7a6331c672836f03010b5e2cb8129034907d616b81f48aff0f34015425d9e0e17ba10dc1c524e103b6076828880cb019488281c90d9e086c1688065220a1a8466a88570b01086e03282e727561b3c2bf8ca32116131400a88b7025e042412e806505ce13142bf8ca3025e3f74a2e864f2756422c45b81690bea462c42487ed0212005408b86cf06fe113488f923f266e3ef426a8c15043515fe03282e70c9e13140fe945d0a43303478983f1817e096212ec5111f7a4a620e4c105299d01969d58064820b1a842e985d5149d019603286cf002a0b4482682e70242024ca678f5b1cde53b47888c8c80cb4eac9d4806507e21b3c0b483ab0746041428894cf1bee39cc0978103204a16748c592a5108e2ff47f8832f04ba485427e410580ca05a41f883a3299e1a7c1cc837f0f221a9c3578e73022e1b4442487ed039204148f2421b9a1e1b5c42787790d5e5574a908b69262e2d9a032d3a900ca00541f886cf0a420e741d88e73025e04242a68fbc8393072460293a5249e2b0431e8adc80cb1e44367837f07e205a42a492990a420ec4739811721522d340978257021201942c8857103ce059c064821b1dfd019636b88471fe221243f685ad266e4a8c26a8c1500ca3dd431292d88a431b3c825946c87e3078400a82d107e20b9c096812519461b3c0b48a69191a20c48618791257a35521f8c791073e0e9c65181692316214c3d983f10a2215fc95185210302331a2bfd3d109fa14e415e89b72abe25f21f8c1692316214c3d98791073e328c36783f1254614840c0946c87e305a400a83a729ae0ecc1bf8ca305a220c427e83f10afe1da68a48c8c8aff45948b59369120d0fc68c588471fe2213c3b483f12a9e4852290c521111a4acc2bf43f1953a19144b683f115412a765c083f11355223670e888c920f004ca6a94e089fb2a7448384fc9b4b24ec8238f0c9b2b365411982271b4904162bc81049ec7010c4084f5985763d627aec12105a207eca528d2f06f63162798cc7d09be) (ReplayFast.packedGroup 6 0x310462b819c994b3c6c0ae8e7e98f339fc0a78eae85af0b5c78d4a639f860574750421f863631e40828a631a9a0b7c87b91891e3e02fc7c28223043e3d22531c3ff14c532160e6955694c7400c83386130c3e298c5c54105820a14fc037806d017a00640a24c798636188c6428c4118f2315c0528e752aae2d9c30990670e2241fc3238693199e16dc2f64c858c463214647d0f72312322605f80c101de524a642c31b01624c34aa44c7998f233f474e4c7982ba05846b44c419882053c0ab8e9c9883399c0ae8eca96cf3f0c0b0815d02ae374475095531d9d2d1e1fc914a9627141c0a44a73839e2aaa51ac339267524ae0b480150ff71b2c1cd449f8b2e331ca1795f7097233c21cdc12b0736165c2ee86cf28da127c34dce812682145a24fc6cf02560054a3681f705a2440c0fd88cd04423fa41bf942f0a2242f41aa86a50b921fea1cdc6cf093e1ba425a90c3191e005434d94c1078a0e6a24fc49f0d371a7c34c86a1191e440ca478cb70d351fee80086d68d3717744128c7c893f1b3c34d892b0936127c1cd9103191e530400a439b87360f343fd449f8936323c24f806b06a924ae34d8c8f0c9224ac34d919b002924ae3798355208e19f234dc6490b2e12cc25b869b26b623cc00a8fe9042a410c0dd937091e701f404184628d3712cc351869b09365902475c4a925a5238e40483dc90f7090c64e8ca527b9217e2c18b2c905318ec35493db25ce1ca41bf81f70efa41e2401c3a301251f5e0fb946c8db3144c2d18583094e4c748c6886b0fda053c86645f18d564c6a2ebc3a723010efe1a9801286a30d4c5a342dd92fe090c4d342d782ae05740b08eaf1cfe554c6c741158d8a1b92088c711277d04160a4814b003202f403340fd9ada05740b08d5e816335ecb1c404d809a0d4c2de8012809b0c7408a86c305ba03f49cb804d09be174408880b10209013616e831d01fa4e5c08a85f1009a4e5c36182db05ae014c36c820902d607a440142d7aaf61a7c088404d98fa583c8a482d306da00ac02682d6843307b478f8f85045e37420f6c87b1b6608cc78740fd863a045436181ed0dba03f4088869f0ba2175c2f8821900a60ee442f882484330c740f682dd022a1b7407e81110be2175c34f82db0d8613c437e96411469044616d86c31006429c06690ac81fb496c2f8831d03da1b7416e81150d860b9c35186a101fa0db46309371019a1d0a07ec2d502920b4c66096050fae1bf466081110d4649442de86a10d8647dc07e835108f2128c05f80f1043223221a8d1d50cfa08648e583be81fb20a407e8283003a20cc1a845f18a8a07b2058c6c30be23fe40588219019a3182457d64107b909ae15d826a85bb0b740f6812b0a8921ee11882351b1d200e352837726e10b768af82df022a0c7416e8021002e007c062812f0432188c27290eb11910b7616f82dd063a045436181ed0a8a45240968c7886a30f449b780cd24c107b618e8623022b045434e8a7302e70d4c009840b0c4d045608a8173272e0b7c5b3885d29d905ce08a80c3018a0d4400f8149002e01b4010821d049205cc18e81150042087400b806d03da0b7c40184e521d62d9a401c31d022a008410e801700da07b471f90c3018e02ec251895111c6222c494892b11e6200c45741ed818603141a8801f0292092400b812f02e7295443d4115863a0454388817305be07b49f388eb289a165ca0e8e811982145a475c54502e60c740f693e7022a0ed473288eb02e63994942963b06a62f4c6e68f47045a3f0a0f6c17305b60c740f686db1b711f5eb1d87d717ba0d4c2d68ff718ae2a1e766814f1d3d07b6a1d817305be07b48e483d48faf58ec1a987d683db05cc16f8e6517a623acb1d83531b9a3a740ad8ff682e7496c18e81730db607b43888a8707aa363437e8ad6950f0b746dc4173aaee05cc4a8d43b07b923de4bb8971082a25f20f6c173063a04540f693e719920ed42a288ea83db07b418e854512591126543895083db22dc1ea4173863a1c440b98cdd16261124173963b06a607b450188f70b2616b45ee8c8891ef0b540a4854511ee3fda501c64b140511268af844916270c74388817319ba165c62094d709d2138cb1d83531625310618e871102e633742cb8115188258ec1a98c8498830c74388817319ba163c5ee85ad0b2e217c325915f025a3034aaa8d951e4a37a41128f5482e750ec0b94b13998e0b9c08887d78b5a1f5a0b9c173188204540b98b132c760d4c2a28c85998216b45ee8fb51f8a321478e4b13863a05cc36d8b129883583c2a24b13a2be151426d84e52a52232491d90c110d2439a0b9c1732c1e3324224417382e60c74496c71105ce1a5c36f4173822a55248af94b102e63f7410e8bd31192310491d90c10b6a553c6ca417399ca2f740b946d985b6014c0fd86d90dba1b6c8298d5a8db3297401c812920a61b6442248cd8b2e556a0a9c8cd162624b40a9815f1aee08ac6ba492d925a368c1158db496272c4c0a9815f1b0111265e98545089133268af80a500de401c17380bd0b265182537c01914dd32266ca8fc4941f1bec36f4a03814a03b403748ebaaee0f72224c3532c763f0c78d82331b9905ce833817303f235ca08ad43b02290efe1a98a030e0a112403095c914a905ce4b7898523ce26a2082c10505ce17bc34b9378822b04548c085451991)))) (q (q (ReplayFast.packedGroup 6 0xd9e59b858307622f3459681a71fd607ac155809d0dde53948329489151a2e1416487a903f60d9a5e6c3b1166e2f340d34b3787620aac00a8a2b166e2f3637481eb05562e1404e94e50af20ec4168949f0ca239cc66e8367005207ec10796192bfa54148c481f31f6621a48b28423243245c42a3944707752e160938cb6966f07ac3778f0d159a22221b3c1eb05560ec451583670ce2126c8a095fd1cca36ac2a691cd045337947a982291f151ea6b0c95fd047a0adc3d4832c959b462c1a2884910a61eac3d9964306c20adc0b1945b228128ae0f581691ce628ac549c583184528ae0f581691c7602740d386e9049215e45158cdd05a2539430989ff0d962a4c10081fb21c52a4e36582d1013a32dca8294f8945705a40f58e730492184c30f8b8514560f147884a8d8b062daa35ac4c1290a00aa155c5bb07621ad41559293068a0054506c0331bb51ad62c18ad284e3160c13843b18af21c441d895c50dd21ad4444c58318d11ad60f585792b8a1ba4786939f0d3a0d14262863106a60da4663806705862012318c69d0d220c6c9c48fbd069d0ec60f58acd20c22a32155c583152507ae15583b1002a07aa1d8d3370dd24ee497e42aba66e1ba497e857927be07ac019918b10a61ecc1558a0d26f6557cab542ab876256f435a85cd266e1ba497e857927be07ac01986490dd61abc2bb8f6103ee0dfc155888901360a24434940a85570ec4ade93370dd24bf42bc93df03d600cc3578f6106fe462c4238ff1109e1de442490c70b9a1bac5f882ab1ffe19545e6820b166e18c25f8c0250c921ba42bc81f5047a319c205845d215e126c24b84bb1fe5222697e93371aa62224374857927be07ac019918b108e3fc442490c70d5e13045e682ab17e249ac5fa859d2ada1c325fad3370af255f41734bcd8af21bac5e6953c97e34bf499b8d5311121b2c72543b1a66e1ba497e8d530d6a2fc415592330ba243740fe83b1098253025f8d3370dd24bf42bc93df03d61954ab6890c97cb1b1c9874be38d861b7a5b9cc8516e52d9e34c8b6697c3004c72390fd069d2f7e95d9098978b165c095955a970b30442c18c25025632da4ffcbc503a227fa5b3c203299d1e062bd87808a4b14940494b4f8d760d3490348b39166538a59cc57b0e8e1e648e04b15868a09aa55bc01529112a8e2d192df263900060008e6890cb01e44324659a9521962543cc8d2b8d298e21a8e4c8acf159c2d64a5182d2062a494c01d02e622e68c8806b018203bc85588c48ed31aec178946320e5130e1018064847308e45f08a5104722f8445c833f06a61da45ef86130986062c73e8be491732d3c11c8be10ed22f7c30984c3170a0d147cb476989862e1411c8be10ed23e7475b8b1504220d241a98f368ed32e1411c8be1156e0ce415d8769162a23b45a747698ed22e1411c8be125661efc852884b1251130e11c88b9170a013418d8be500661b4c4238ff117c2298c2618fe094c708e45f08a518caa2f8a4dfc31b009924a6ad48be48fcb0d3478142398472194c3128be502d2062c3b4c4c31709189636190a50db915de0b492a0847308e4370801517c908e65f182d10d962e148528be502d2462c357884910a6205c3d9823917be4c949168ab703ee192c17389bf0c4a15da11cc6cb170a1744a5f80650c1e2adc0fb820b04711b8636186dd8e2201343704625969e473497c91948aef24a4307906d03962942261c345169d120e35186950c49005e00b8bf087672e3c1a28b54858b191c95f901d0c8e4afc36e82c5090619da162c647257e0b14214820321810df62d190ce858b191c04194cf0bea0b141d98768858b191ca6792bf0852175435085f5058a15b490e8aa3018217d41d58b3918be2b9c86042c5858a191c95f869f27660df42bb42c5858a191c95f8482858b191c95f92090dba020c33984290df60334060848102ea15c466884c30aa20b1236ec64725de38349b542d79e660b5c11a822d1e5d0b5e6d9822b1b3d088e5fa865517ed087e218893f06ca1f92082cc41043e0b5c082915f0dba088c1ff8a868dbb087c16f810585ae3104082821f14c635341818f49191e088a16bcc41020a087c118822b05ae1b74af58c8f16cd1b7677d830318f10b5e620822b0462087c8af82df07fe0b5a111c2230db92a1e5438f4885af0b5c77d4c419992041410f8cd52312023c620830316ce32941138a6299ab33247c1815d1d1e43dc07785c51f0133261ff88a722be01bc0368e8f017a00640a791ff1d7d314e37c8e048dbb08ac78f4105843e041418e421f843e4514a9b83ff00de01b405e801923fd087e7c9815d1d2a43dc0778f90820b087c08286dd1f26057474a915f27c64682082d145043e54dc67d81048dbb314c7c9421f843e1b743118c8f87fe399236ec31b0db92e260e88b888dbb323c0828cc918f21b7485e8cd50bbe087c9d6906707fe331a66acec9029e3a6a664d145191f188c10f42d79e360b5c0ab83031d5d2d9e7a3815d1d091b7678f86dd1f0a088c7a48a8707fe496c8af85071a992a1e7e18b6702ae0c0c76746dda3123534750815d1f860c6c082421f814a087c6478c4d06360414663853f0dba2a1c87b918929712a1e0ce82e7034a164c69981c1150e07449bb46dd991e087c62686dd014a023c16f918f0349331e7328cc8991f0c6c10f80a5191e) (q (ReplayFast.packedGroup 6 0x11460088e83085e112c9208e2e8763004474180f903521dac0b7854f20850e3e02e82a705663cb41388f3685970dbc023840324890aa60088e830b8a3cf415480db0b7e02bc42f8f40855306a40088e8301f23ad41548d9d01b61454057876b1e7205bc2a790148553004475a8e8301f2017484d8f3910361d4c88094bb09ea3a92138c0e11971093e8c88e2e83370ffc426418987c63d0a09bc035255d04d60388d9c825f426c6ce41159e7a36741f585071e7d044684d8f3881eb53ec0698a1e81a32ebc3098bac80230444068801109364ba2008c01101ea3cfa008c011022a0714138411581a2004423c85bf049e3d02008c0f51e7e0044021804f127503d606883fb0221004675a80d10222004408a84f509ee3d0423d83fd01ea144445b8df720460f6207acd9d0a223cec07a8f3901a2004402e8185144638bc22881951bee40fc9db86e4822b034408883fd1d6a3cec08883db002201746ce8115025e1cbc88094bb169a3b72097cd9d00ba53ec49a893b224a38ba08ac0f51e7200d408883db00ba06145118e2f032a3b7486b92ae81eb03441fa811081a33cf41d88f3d02ce04dc08a819b151a140406885012a9a06ac79c851101ea04d40978e2e826b14040c48edd090a07042da412f839e004479588b700ba3ce4ad387370e46038c0b3804926ca528c12d91db05c241dc8928f292ace3cb207ac05d2b4e1cc43a4872f02e2440401a805702220f6c008811702ce33844ad8879144e38bc0248f13025e2d3421780f51dba04d40b786c10552417a0cdc05d022a3ce4008816719c606145138e2f032a066c2e08f410a0216942a3411587ee0446008811102290aa63da83650552499c1c7838d0e261734254922f05961a3a2d2cdb119ad136e8a1843fa42e3d0a08ac1150022153208acf3f002236ac08a8f3f00222f4a1c9c42f106500ee27a84f707a212147a0401180223cfc01d8b5c81a33a4c75a401180763cf4263816709ce136c79c80110a761ea421780d1026f43dc6ce40d181a2017467180df006a569c39887390e921d641c6839306c60d9479d8f43010655443f485df1e8a3be4623860920f9004601d8f3d002210bc21f401180763cf42738f3901a2131c02e816729ea367401a95a70e5e1cc48808749071a00441b28f3b0b7a564c27a85071e82169409b8eb481a3059c1f080d11b3910fe2738f3902ce10fa3d4c7a909ce3ce401d8f3d00ba059c29d89cd087f10fc717812b1e251ea601d8f3d09ea1ea42a084e71e723d0c3e7843125d23cea3e7c05d02d2275a3d4c4e71e7200ec79e84c700ba059c06885bd1b3a3cec1f080352b4e10c41b291fb0e6100ee0b387cf007620ca23bc5bf1e7d00ee47c84771e7600ec4748ce50f5100ee1ed8f3906ca131c02e928d08a238bc01d8439071a1d3c39c94fb145523a623b84db09ca14ec3d488e918fd11de3e7816708ee128c58983fb1e7d1ea602e85ad0f512c4e3e788f90a22339482248f98f9e059c6b348e997de3dca3e7c595085e338c47487cf213621a449a47cf99c63ce43d38ce50d2a1a8c25981091956052475a88f90f9e28ae1fe8d9c8f9f0f6c79f842f098e00d4957872f0e6244043a4838d00221f3c27b85ad1e8123e6671964091d3131c47c84e71b3a3ce451580db07f600d402e80630e5e1cc48808749071a0d8c008847907a213d428387cf1d691ea69f08f40892719b4796440787da3d0a0aec0d90926023202ec16700ba36740ae8eb5029e43dc741415d80ba36740b387a91d06057479f88e923be3d04589840717992c4e0b3806e8f5301746ce816721ed017602e815b02c24e3c7418f3f02061ea47a08bf10a0e2c4c0a38e8d01960f5c1fd8bcc97e301740b08f3f02b63a0c9c7810305a22c4a5e6c5c11e792e160998a1a96d3444c76e43b18b8a3cfa0b3c1671e7e0ec45aec5c51e791ea63d48d9c82cf2d74280816716bb0ec459bca8d1e792bee76e854f21723ad2549d28f151b17047a04a87a9ae3ce2515c3e71e8522261f78f4290bf549479c47c1a43a3b723d4d38f02b6140c7498e82876303c479680ef200a3672155cf3f04e316fc7a0424dabe634ea0f5c1cf12b5069e12681a705d6005413881eb1e1a1ea47f5424d849a0aac1d88243034e0aec7bf43b1834e0bac00a827103d6306c3d48c2684d70adc402424d83d6069c175801504e222243d48a8c834f069c1388c2b0dd215e49ef801510bd069e0d390a503d609c4155824d006628ac546857906ce09ac1218c26849b09c40f58579049a0d9e87a864901264374401849b280e0e942ea8a87294a52b2126c24d05560ec4613918b0b06214c5498ba6849b0aac3e08a2b0d5e462c9928853049a0d9c549c7b32abd28ae54683451fd51f0615587c1151a090c13547c185561abc8c5932510a63b04126426b85561bac7f58a9303f209aa0d3d0a5034d0c96996928a834f0c940d3918b10a61ecc78682ab2abe2222192c033214a069a138cafb064a38ec15582bb0f822d74019918b10a61ecc8ca82708f830c9471d849185d60052192c2ab273e1ba42bc832503f24dd45fd432585562bec15d849104e2327419287c123291ea637493e68763160c5b443678b062d92155c3b1055628ac1b387a915f64e7c71d81eb0af209c460390f5068a062c3298bfd05a213148b88fa68f530d9c1d880151c75) (ReplayFast.packedGroup 6 0x3cec03d80111d06059c0048d9d0062036c95781a90e6a0a44a9a874b1e5a4a440be81c11c5e171476e82751e7a061c05787f31e7100260078f4501163cdc08a8f3f1e82011c79d80111d06059c071800900820a44a9a8f2d2522023c0e08ef91dba03e40c3807121363d0c79c85df06ca453c1c8874f0eb5002608a8f3f1e82011c79d80111d0601640048eb503563cf40b88e2f011a3ce42668431016d06ae02c8eb50a1a3cfc0088e832a4a0ff441a8f392392133449340e381c603840d540419e82003c7a2848901163cdc0d681151e7e011c79d807b00223a0c0b391930f6e1c8c3b9817d1c5e01f4020825f030a061c04f8edd04b6070406782a71e5a0d7c15f425f835a011c79d807b0f6e1dcc02e82710b8a06ae796866d1e7905f60d680111d0601740c7817104e2124a007c08b1e6e06b408a8f3f008e3cec03d80111d060a7c0078f3902fa38bc01b80d502e206ac09781a980ae06a20d5c0111d0605f4717818f01aa003c79c808b1e6e0a7c0d681151e7e3d040238f3b00f60f6c0d58d9d00ae445428a883b1d6906ae1ed800f150d05f60078f39022a3cfc0be842702ce0fac79e84551acd05f60458f37053e06b408a8f3f008e3cec03d80111d0605f46ce80570062036c0d4c7db255d05f60078f39022a3cfc7a081670b8a3cf423d84550806128a046c3f92321003e0458f37053e06b408a8f3f008e3cec03d80111d0601741bf84cd011a3674007805900123ad409b8e2f080e02dc217843118ba3cf4afb83fd124d02de0238f3b06ca0044741803d00ba0e343e387cd0f6a02dc20d811d0a9e06140c3817d1db904de21c883c801f011c79d807b022a3cfc0458f37035a0a7c0468d9d00223a0c00784071c5e035421c811bab56475a007c0471e7601ec08a8f3f01163cdc0d6829f011a36740088e83099a0dfc7a0800f01c603540708f3d1c5e3cb4020827f1e860ff42d7890b1df217d427988d4801f011c79d807b035a0a7c0468d9d06ca004474184cd007a017488a91d718ca1d5c3e591230ee60e3421784391c5e010462e80e7030a096c138881b1e5a003c7f692231e51023602b83e501b61f6c09b408b822a3cfc7a080471e7600447418167038e01c423d8d371e52022c79c803d099a0d940468d9d00ae0f9406d81370e5e1cc48a187b50e920e3421c8e2f00fa21647a288650fb206a40d58afa811b004474181151e7e022c79c84cd1e82011c79d805d02ce02347a2884110b238bc03f8439107a03e476e408d80223a0c0458f39007a3d040e3816700e211ec69b8f29022a011c79d8299011a216c03f807d1dba06746b18e2f10ea10e43f0408d9e52011c79d862b0ca600447418f3f1e7213347a183e307fa591c2798bd8811701c409781151e7e222406d80111d0600c47a081c702ce01c423d8d37022a3cfc9578731225a046c717818f01160234132411b8e62233c397878900223a0c01881c702ce11ec69b8f29008e3cec02e807d0fe6539c42c825b030a3d14911800f023501c60388115822a3d020b8c01104be3a0a08ac0471e76004402e8167251e3ce408a8f3d01c605c41ed83ff1b3a569c39c8759127d05c6280848507a20ddc68e8047055205c41d8d61f0b590aa6280854a82e31bec89341158a0212141fd84a307a234742d6859115ae47b42a1404780223a0c08a82a91c5e063c02383fb02e2564c7a04171855238bc0088e83031e05c402342a98552112c79e83b11519109e6ce840787b646421d8c11500223a0cac9850107620f6c1ff8edd1b3a312488943b18a0215aa155c05d10ed0aa608a82a90a020aa408a80111d06398482285bd2352153c1ff8edd22263672154c93d166d05c60b8811484bf063c02341158556004474182a91dba061c12f8e2f022a11341d88f38822b004474181151e7212041548edd04be38bc79f8407003a01042138d9d0a9e0f948894407822a3ce412f8e2f02ce02840c283b180223a0c79f82a91dba03e402e881b0eae0ec208ac25f022a38ba154c07104be38bc155844b2351097e23b8f410f820044741818f008e0ec43ab82a882e311fc0b383fb0b7a04d43af912d08a2128a07ac0111d0606f45b4408d808e023409740d988a6128a046c04700223a0c01b805d01ea1f54217808d1e5a014c33690d10bd60fd41b6847916fe16c2046c25b04be53347944047808e01c65ae8f3e808f3cf4038817101b20044741803700ba0ffc28085071e823ad409a80f70ebe44b44678839011a047479c842f098e011c415417180e23cf406c80111d0600dc04283ff0b7a3cec21a808d0e761ed454983ff0b7a3cec79e805d1e72117c933854f0b5a3d042cf89cc80e33cf40088e83006e01746ce8a271e72101ca7d80f50e5e10bc21a81711e7601c42e08f410ad61f7476e854f29d5101e79e84071b3904d60088e8300ba13d428395b11d6904560b3844d18be020c1b788b5203501c61fb84f500223a0c02e80712b26141c7a08eb50372527481e873529f642f46ce407187b6059c03885a5026901c67a083db08fe059c03885c109463cf2038c3db0b7a13d40b3842f088e113471785b51d6a01c408a45b580223a0c02e81b9293a56ac3af45a587b6059cac98f3f07d63cf422394948597004474180f7031e00dc02e882129fd0aa60088e83030e03e402e8f3f0552206c6ce82cb1e71))) (q (ReplayFast.packedGroup 6 0x26e205bc42f0301029e0b481890bae06240f095170d3e0e9ca848511002a1b5c29d8ce9040e080c05b94cd060e0b7c05380b9198213742bc93e102fa3de4a4c8e5f04ce23da0c4c1890a76279c28886d7108e3fc44d991d9134106260c480148337150418e8c8a8313066c0c481bb0816144429d81a925b21b5c42490c7102e48b431d8c6703ee33a411e926f064625744aa8953056e0df20d4c6d7108e3fc44248615035218ec937895d12aa47644a941a992ca25f42c384608337062424d83a10c9217741d29219031f0e842ca853b0a82381c095816b1d0217e49289431248e53240cf41898a221b5c4248817031224ac70386af03ee48b44ea951d13f9062636b8849102e06040fb922d13aa25943209119136d05f60be899d135e56444f2417d908e3fc442487ff1fc6267c8ec89b082e34d74ab841678bfa341c913414d8caa12c443792c6825f04bcac49278826f27044e38415137504d67688a00825f259c52d852f14e1047e34c8cc2823b53442f7411b84862c5208ac63f2545044e35b91e28223275cab08966821b2a7c1a28ab081ef4cac4378ffe81eb03a433c40e385aa403c2f940dd82d20d5206dc6bd2a310356323920906f234d2069cd8911ad02e634f85eb09e102dea8b810d211102d62548664815f452c17b922a815b0d1448640ab806602360d392a281170ce415d834923c501c683f83f72465018e1e4805d00760d3c446806300120bac01d84f500fe0204039807d010609247268dc71eca3e8477680d3052a022c0388ec71f5e06c407d957481170204124808327d201c47fa927f0a0e227429b8fa880e3031c06283c90cc5018e1e4805d00764a1485080c5069e223202ec03b2752533c9d5864707560174031893b04ba05040f74063a99e17549d593a90076018c46494910225018e9f48065275627fca6786990d3e00ec1828063018a031c4a686630caa2412031d3ab299e1a7c34c830500ba00ec9d483ab0d261a8464681410b620c6487281c71b21017601d94cf0baa4eac10e893b27d20c7202bd4c10e85011e02380571bd608bc7934057846a08c46cc40479f1e36ec1198f14807700ec1fc93a8808b0314063866280833014af8938c80770f240228067011e3222018caf10a560392008c0bf054e56ba007c489259500260048bcd00820fec0208031001e3ce400480471e76004474180630076017471780d50872490439f873b0b3e444406e94ff00ae3ad46ce8479026a06f40cd405d80ba131c0208031008e3cec0048471035e01ec0b38ce300e2141c09a8eb5207a01640458244807701742638041008e3cec0078f3906ca0044741800908e2023471780471e7611c40b38ce300e204d43af8413007502361b284392482500c20d4071906a007422c883308ae1bfc388854280c701740238f3b001e3ce41b2800900223a0c76e855929d61dc405c878508720e0c71791130c350176018800f1e72011c79d800908e206bc03d805d00c601c4717808b011a367402b84db22290236038824e8117036c30d40718062003c79c80471e76002423881af00f6004474180d5031e10e4155811a80c70104008807100c649d48e24071830a00c40088e83001e3ce401e80471e76002423881af00f601746ce805701b6047c88a4063801e3ce40238f3b00ba018c24b91911c5e10e44e54063801e011c0b384a30c9216648c8846480770e4c20d403182ce00ec27a80311b3a0ff4ab7403185160024018807107b60044741816707f611e479f8f4329de092475a8063019d01c6020803b09ea00440b38479106a128c878854480c7011c79d81bd2a5603d2020c477001100ee01d8eb500823cb40318f29053219b47a2406380763ad40208f2d051602043368f45053e3cdc0e187008083059c148828d05263cdc7948f4501020d1a01dc0111d0653fc0188d9d059638bc1fe9190806340f439a80ab001e3ce402e843e801f00240d780111d060174007804107b6018c75a80f7007653fc3af9111119e1ddc03880ab0b7e075479f909b1b3a00c408e82b9098e3cb42a68671277d01c600480631d6a00ec0088e8301ee01041ed80471e7611c40d7807b00ba34c492580db1e5a22a46ce40638082426c6ce8f4307de3cfc2839268808301c476e807f008206f409780471e7600240088e8300ba059c02b803101b6018c39780dd051610b2020c0111d06017475a909b1b3a00c406d80630e5e440402040718012011c79d80111d061564889812e808353fc01dc4f524d1003e0088e83030a063ca738e2e8013011c79d80111d063d0408a8f3f001211ac79e800f0082367401892af0e5e44040388f3907ea20ec1b68eb5007653fa038cf41022a011c79d800908d63cf42398f45001e3cfc0088e830082367401892af0e6a1d2c39887490e5e1e2405a846902ce13341b2838d085e10e4207840d1c5e444c03e8edd03824a4406780ad1e520e3c79681851a464bec77c40419e8204540238f3b001211ac79e800f1e7e004474183fd21363ce42668041038a143441f88352046009c8e48f4317b600cc0a6404180223a0c79f84cd008e3cec02e8eb501ee464409b8e2e801f3cfc4448d9d2136062479c4009822a3cfc00488891b3a003c0b884071c5d003e08a8f3f001222246ce8111022a3cfc0c48009801e3d140458f37035a045479f8f41008e) (q (ReplayFast.packedGroup 6 0x4a429e899b0a7e0044834899f2942254c67485270c7a26921afc35f06cf254c0e7899486bf0d7c4b581ab025242144ca80e506a626048f385bf1f850d7e0d5812906be1bec2c99083133e168436f80e506a640b47e2435f825206ac84280e506a634b4ae24325837a0d520d8c0b915a906ae0d581290362326c05c89a10c26188c4d141b1835604a400886190362268a0d5c1ab133606444d08513034e26940948325002206a44cc863d00e2268c2d1865526660c2c2188aa280e304a43618070864b04a438881ab09ea0f6c30c8be50dc2268a0d5c191134204a4442899d0d8a4fa400886190c8e4c3485281ab1345064609487111336187c30980112592268c4ce81a70252168c3118511094e269431d85cd0d561ae4192848b06be194c8de830b1a2220b41bf83890322102c4cc89530c92291a1afc1290e224c2c33989990c96366c8318994864b04a42e38aa31016194c3f6930b099e2662094c9a702522692183c641102e16241c486b323750bd601986d284eb02e42a541378252269c388863d0b42105499989a30c4648cc288837f1002266c64d9459002211044ce412984ea070c094816905ea25ac09b8c9912d90bd613a82f50c76130c4b081cf136509d617a863b0dda05a418383251ce609d44d04325838604a417a863b060e1664367887f12f2024c0ea871b093651d44bd840b0caa25b41b38c6b14a10c1e31e863b057a130c4e842f583860bd440b8169060e0c9491681f710ba17342f0837f06be2f140d3435f8386431c17a88170d5e05a418383250b5248b40fb85cd0bc20dfc353873d2c1e0d7c61a899b066626b21afc999066626aa192c16905ea070c40b85cd0bc20dfc3538325068e33a439e43478b0e254a192c6af0d4e33a477b873d2c66256c2bd895512be2b0470b43078386205c0b482f5245a07dc2e685e106fe04a435383070d9e25acb07896d1876385a17ac1c302521b3c35382f510fe25e419281d5034e1cf4831896c864b070c09482f50d4e0c1e70486150e790bd617a81c30d4e130c4e885850e7a0c1c4d042f583861a9c26182f512c22c8ca9789a085eb130c4d084c3038605a435382f50e7a0c1e19989b285eb130c3778275959a26ca0e1c6af02d24ada094c0150d4e0bd480f825b04ba211c7f88129026e48544aa412984ba1a9c31f82f5066a1cf44238ff10b0a069c2bc90c70f56096c0e190f5096a218c18384b50dd218fc36781d513ee27449ae81291366144413a430782d204ac6f742f58d4e407c863863f04b61abc0b486cf002a09744238ff1110a254c0e183071dee1cf44cd84b510c607544d187fb1341070e31f816903861a9c17a899f0af61cf4183c33913290bd63d5863f0d9e1a9c19a8c550e7a069c7e3857b1a1e22444c6865513e20754365839b13dd070e35786a70b4225dc4cf863f066a3bdc4ed81c310921cf47e38e1716f5070e35786a704ba1b444c68fc7203104de2d086a70c2a070c4af8977026e267c2c3863f10921ccc12e913518aa26320e1c6af02d24adc2d1859d02d21b3c86381c305ea185435791af2c66069c2c28e0912a6258c63f89590486102ca1e8c6716450bd631d82bd0c7e1644631897512f225ec95c943d0a9a4f5a0e1c6af02d2173c32a918b109e1de42fd413792be407c4bb40d9864a4aca008c9c705ea1c440e186530022192c32a89c50c4619cc28889a90916036434c81cf12ae54ec8298c3f138204dc47589bc81b3070c32980110c960bd43888655138a19cc33a82c3135247b4361860f08f20c14ae280d906e220cc62c8f58860b1ba438a91088023070c32982f50e22222c182824f0c8e0042182c96f03f226a44cb811b8c7e046a008d3050cea19544e293012476430436185d10021070e4d48f5903860c144d48997068a0ccc325824f0c761aa417a953b138215ec2d093b483870c140e1896f049e26a415d887b132d0c1617a830512de26a404590a513090c167398ff685eb0bd44e481691116462c4248093102e431c12791512b2a18ec2e6857706fe25bc0fb9079178a28ea17bc63b16dd0bd64ab89c902d226a48c586af10a61ecc17a9195132d0bd64d4833b02d20aec4b784c3049e18ecb1942cb9c0e322cb01812b05b6282215fc31b1cf90aae91983f70dc10aa625990351aad022e35d808a854f1ba45ef41298b2e04a214fc58909a50a6600f8a68852b165c55f420f8042083a149c2f5034d0a462468380851b1ba4798428b840e39ea13fc3db14f509d619c9521068a090c693859d29ba058c8f8857284e3416c346941884db14ac70583892585099e3888657289a013413042658c7616a212fc2db0a090976019918a849f2e244e142459cca280a11ac7ed0ffe02d2117d30b0936197c09e9219072a443a0d4d3e9035107be31e90ca83c30f6c30c80611f12369a0eac6470a490716959833904da1ef20e1c9c303f225ba0ded19100de535c23341b1a5fe18920d7c53d261906b6abb8534835717448a580af023a0f3c1ce84ff06a63c120d4c71107464ae424d80d48173150429d80a713da228c05c81a90b2e299409589fb1982233435489f512fe190c59c8335134d06a6053854118a10626092812d1cf6078205cc541014e02e4628417d8b9a1fe205cc5410a76029c4f685a3074e27ec35483a113ae19042c284e709c6067c0b189a70d0e) (ReplayFast.packedGroup 6 0x1c69486cd001e0b941dc803f09e20494325804081c30e3c833906f0aed00fe25982d1000e34a400b800f0d9a1bf401f8125008341f416f80c31f364394188403f800e1b34168858f0b2e12cc69482e50772005c657803f2c5a36242838318807f1b340a08eb322c60c6200bc0070d9a12cc17282d1007e45aa003c0070dee1ba400782eb096613d41e683cf2086530c00b84f109d64a0c8ae8507221a399488384190c4e0d3c2ad836b05fa11c407d813f0842155413b92350876038489c40178082092400b8354808312cc00786f7267e0b941dc86e920861a641688e9103f6535c5f082df013a3d42007c00f1126003c020853b10aa0b4425980ed09d6560c1cb8c3903b645ac0ec82d90bb23c020edc6cd0dea1ba42908c0d26d209440098f7d05fe29820ecc85505ca0b4436684b322d6192c1c640ed801e010442a86cd09661bf437b837c808314ec42a82e505a21b34259940f06ce0c247c6942f0dfa1bdc1d483410cc258b41c6400f85a20b9c325800e807f30f4847860d0bb5003e1688221007e1984ab880410d9a0b44007916b007e0e4425985d903e2578466f8809050e0a0c272845d008a56da02ccfcd1faa0f846f4403f85a2003c1bc916a801f0104076839105d613d420f843d083200fc02c800f00520d8c5739175221a0dac8d680fb0ebe1c5c0ec81db08424734215400f869e1ba4379839b074a40bc00982fd2506003c2aa8342874b0d3c37486cd1ade410c009915505fa0e762aa843a873710641a786e905d613d42fb904300260bf48ae84210aaa0dac0ec843b051e44fa1c8c66105a212cc2738a8b06da121496282d90dd24a0ca6142d9896645ac7b6948f05b1010633082e505520b4436684b302820e44273805101da0e4c1b98f6d077200ac0f89619050e539c26b92c500810e4e374904307250e4625983910dee141c2754391808a1b34259837d0b2a1e9c2818c5b072203b461c83031b2221a448c437d86fa14821c9c34f218a004a1c8c5950c090b961688cbb05a22d9c8b5864f0406198457c406b869e427c03542a987220b449f6853d0966560c366863106364e2417282a8872314f43668a0e871b176c621837d80363f6a076d19101da01aa1b3c39706110d061e482d91d66442c6bc805d05b2009c00c801f004a17ac7a842d98682050436683f9097e0f2416c836705be0e421b3c34102821b341fc84bf079229842ce82d9271201741be838f06ce283419f8319071a06d21c8c34f27990e3e6ef8c50871b009c0668217298633aa1bec14105b2009c00c877b1efa32ca1a0c02706fa049449841579416055c1a04381897e0b646bf834f0c190df600c806d097e050416c80270d9a0df43bd8d7f069e4d2c0da437d803212fc16c8027003e0094366837d0a52324470e8d2486fb0c6c91f4371abd60d3a1b3c3052775020e75185eb19a50206124854d1b5600da03fc2490106020403f8dff12663e821b2c5cb0c263c1a1afcfe9285d0d6e4829289008d0d1eaaa928905050d060b08d80853f382c344829e8143027c19180a0866f2a045488d6086171bdc1d685568597108483d88b8852f147c60a42399252530a0f5c1eb0a2205a43678df504722a74a14918709860d042a9863f145908e654e863b1bea14440b48fc10472462c4248817059508e631d81eb02d24a8c1a083371d1107ae0d385110d9e14dc2c2857b0a66147411c89cd19ce4e120d9d54d039a2e120d5d201249e27920c6c53d0a8226fa0bfc17f031906a618d8c770a7a01320c6c94f039e25b20bfc1d1140d05b6354894681f307ac4d64045a2062f1201bcfa909ea0bac03f808100fa020c77a8f771cba00dc76c830305fe3d4c7e1948d03ba06cc0d48ea901f206340bf816d11821dac8a680450bee19ea0d4cfa909ea00dc76c8303035100de03e8e5d01023ddc03f8ef51f520bac8d6875f224600dc75481a905fa3f0ca4682971a560b7c79141a985be39da01bc2eb00fe3bd48d6876521a61d7c89680fb01063f4403e8e5d01023ddc7d4818d006e1d5469c8fd3291a0bf47a991b30cf60d942fb85b11f9504de071862d2919035e03f808100fa3624a7680d681c706ac1af812900e21b0c36286c70db6268c4c0899d0b46084475b8f5506b643ccace4071835604a403889a101c604dc67487110c9654ec852899f130203941a994e31a5a2694435944d27ce173440b899b1c16266209bc0e30c9601c44d089a50c7626543548129214a260407286bb039e481c1be895281c7265403889a112d6190c354835f0252418c15d80e31302479c99e85a3034e14f44ce40e3a14a04a2038c0e3133206a42e88129110a47b432393ab023a269409b899f06360b6c0ff86e9098201c49a586dc81c706a4a1e92b906be15140d588850c9a48ac2e890dd257239941aa820d01c61fc20d4c36713460c2c4cc8371068e192435b835f0a2206ac2cc8381133e1684384886b10e21e742e3848b035226842ba89a483530c2c4cc864902521c440d490dd15290e0618589990c9254ec09443478c9204a42bd834706fb54ec4cf437186e2268a185c9a306160dc632a89a486171614094871106be14441b8848b091e00449f48c77133a266c185837f071203544d043718b0a268c35b835f0a2204a4551899d0a7e00441b8859d0e1234148b6437186be04a429f8cdf06be))))) (q (q (q (ReplayFast.packedGroup 6 0x23ba001c079015201a400180751c7a065405993c306a6237c1a68f6a8167029c0548079016601dc65f94810f5e1eb435b877d03822252054c0a7015202ce46381d110f902a60548895016623bc361807183a201c2059c0a9112a02cc03b8079066a0cc43d7877d0f5a070619a86c30e2207640e081a728b231dc2de41d9923e074444d41c180f601e431f86350cfe1bc2059c0690006076405981c103b706549e140a9800607cc0ca80a903b24f0c0e040a9800607cc054819500d217dc03c93c306a616fc0ed8f6883e7000c03480a90d8a17dc03a8079016638dc0df92651c6a498c28781db8a7e337a059c1d9016607020ecc3492331070646f834511b502ce03a8079063638d2054c5f72aa101a600180a722f207642b682872c6d000e053800300d2029c001862d04aa095c066802903e6405ca089550800701dc03c8ee5014e53a403b80790006170477140a784d2029c13b8e1f00ea01ec03c8e390152393c84f94ae815301ec13b8075014e02a412c8e5a81530a341348251014e09dc70f81c100f601d48b48e4f03b613d403d80751c3e42e47078e5701524fa41e98027212e4f3c2e08e52815302a4059807b00ea17dc305829b1c61076e053807500f609dc70f91691c9e09a412890b91c1e070472b81db09ee39546308e5105520a9c96b864f22950aa670f807500f631ec7ef95c507fe065c9f08e6b1ab10a9e03a807b00f238e43058e311cb2177c71482730456390a146c07b04ee01d40538c7b27cd09660e0825884d3029c13b81c100ea01ec0668e1f22ce393c243807b00ea09a213bc251014e09dc03a807918ea4f9c82242878d8a1b0caa8427784a24b04143909503b20704053807700ea388c13b8e24850f094495d41c184a2029c14381c11c3e590c822428784a244ca13bc7071c3509a672d82598e0e395a128c6e90b2657120edc913068a23ea053c64b2a76029c8868711289a069c04e81db0fd60944497891511fe24e419986ab0e6618f44a142518e2201dc03d85610b421e64438825111de243c27c84a927aa237a128c07700f6158440387ad00f232fc0f8c1d11105076e03b8079226a076c48a8cbf11fd076e3fe807700f61582053c199014e57120ecd2bb25aa425a053c07b00ea01e4374910d03b231d40538c7a83b34434a6286e9013a076498c82590026033464041d9a21a01ec03c8cf921aa574467f419b917e1aeca40418f91de479c46d40a7a5aa0a9a04fd10b2219013e85289ff0066063c844804f05a2066ca9f81d9214a27fc0f880a702d6076c6d7809f2166427c18b40a7aa7e1a4434a82510df613ac64280a684a3192c66e921109ca36dc50241f1aa7e42944ff82d1072e0e840ed8e91123a074444b41db81122e640e889d283b30b44134419b803e009c7488e80831f3f044a54145800e0afa076cde1177902de003812b0a9658aa04cc0ed0c86096c36780b7028a00cc12e8849102e066c2cb85dd025651b40fb81a50bd202641bf9603031e52aa0cdc14504ba212440b803301da02dc2cb864304b61774367812b05a22db4a36828d1aa1051605b80ed04b61b3c18e8260824704ac0cd849e816f1abc05b8123264a2922092ce170b724852091c01504ba214c3d986af016e557c9928a3681db048c05b825b01da0ce419a8ab920ad03b60768014824700540768339065e048c00a80ed00661b5c424881704b64a2c1e48a9a8247005401981a70c861b3c0918a532725048e00a8033034e1b5c42487df01da0ce4a008b3b1092069c32185e7174d03b601981a70c864a8a05bc0150c860cf40198dec8113022400a80330c821abc2c28791235d0226367808914e62842044c645085e4d1c30b80b703ee1a9c378873d0f662124091808901da049415d8d6b21d104960c093410d5a1b4c019803e8247291460e825d144903b60e78bb5168a28a412e8d4e80ff0104003803e808304ac0208597033d01060958007001e01fc0768cb7008103b62cb93ed001e024a03fc59727da005418e84b32af60dfc62b90f1073e30dc0d2808523222de400889d713f61614354848f1a8a1112020c4b32af6003c7cc83b8807f00541c740179e9e3d2c1f38da0801f00fc1d4853b000e12cc00781fb1b26010400f80bb0186019c0a280170186007c0a2831d1d6200544514041801e001c0fd803f072e55c445880410639003e01f83a9072e2174a3f885d001d005e36293c0801f005c0038893001e14ec42a84b3063a1b1436f86f906f900fe0038309251a1bec01f80ed063a14ec672804f10aa07ec1a983c300fe2262076c2df0dc500fe01f80418d8a31da01fc007251a1bf41848661063a005e096924305c1003e00388550dd21bdc9469369077d001e25986cd05a20b94007800710aa14ec00b8397007e1a6437488cb203a004c1e486cd2146313c02986cd02820e4c17f8fbc807f003c16882e5000e005c36684b307923c2200bc6cd09664a3437b83c90786310a003c007001e0b9415482d10d9a12cc01f80171e1100fe02282d105ca003c00382a9002e45ac2e481f701c1005e26b8e6506a9001e0078201002e01040038d7f05be003a003c2d1000e45ac366800f096600fc020801702820c642ca80ed003e13c475e81bf22b219447d1828481db048c65b4041800e00fc328859505a258b447988691f3500fe00b84b305a2) (q (ReplayFast.packedGroup 6 0x39e441a84f501760b44075810d026e012416f94a5097a06dc0504137863639e423c8809106a13d405d82fd01d604346c48eb30056012ca36410da2e22022075c0eb1066116422b922481d7012c46440bb8bee0bac3138305298600b421082ff0876106414780bb06d644fc8aa81d703ba47d421540bba2d24552005ce7908f203ac078800b0822530a005c809106a0b4400580bb0282427cad140bb8176202441a82d1021a00ac7b6850b213e120a086c00b01e203ac05e80bb1cf2202441a80b706360b4408682df1de6427cad182fb23a232bc0bd8337025e08a45ff80330c3e2df2086c0bd017e02ec05b831b05a238045a88181071d002e07880eb017a02fc05d8e79101220d405b831b24ee0b4410a86070c1a0bf41819473097a22948b285050a1206c470086291cda094c0058e2b17fe04340198157026d002e005827e83630c0c17e80eb017a39e418d82df040203f403a8033212e067419b812f026d02de0d881c124ee202441a8e79069e02dc6c4838105a20854303860d005622947fd8d8a838349dc40488351cf20d3c05b8d8907020b44988850b2bb241f417041b1a4ee14d48c8806f01820f4c1e881b1213e02de1688cb3016e0c420d8c0c1213e23120cdd285068d066625385a30f9106461eb95771fbe363406680c12669059e31d865502cd063e0e681cf136105969fb84ce826b07f43239477055a0b0433a411184220bacafa81e081ab19242cc8325201502e60c691ec816f142c306408384f249ca03cc2f30bae01e48618263110101e60c483a7196213240ff82071e6a471c37e86fb2a0e0fec06a407580ea26e403c81cf12cd01d607189b9068a35144bf82bb00ea278c3558a010c7e020c80840759372038c4bf807513f607e405b407580ea25fc4dc80e3194607dc05bc11b140101d64dc80e312fe557c3d982bb068a35144eb86450166278c03a8111038a0b7450040b38d56210a04fc33906c9020e5f58075034d01e64dc8075034e020c73989fb13c601e435580e31a8a0d14500863b0b9a4f6c80882310ff1020e73989fb00ea278c008861f034e35142c68a0080f708d46f8880b190d01d6451812b03aa01ec69e808305c60c7405b812b00f6020c4dc88a303aa27ec008861f12fe01d440f9595140101ee45181d513f604ac4eb864100f600441c2861f28da07dc6a28585207101ee45181d500ee01ea041c0b91a8101de7038c8b05b601da03dc97f00f60cd4071407b8006275c2c289fb1402173431d86a9113e1ca439987670eda1df43fe807b13c6020c4bf81f91c221fe44e4837f071602e4672960313ea04d4a028967022240240f78561088612bc11f824102ca0a42041c9fb1402275c03d89e30c761aa42c287330ffa01fc4f682750b46437c4fa95390b0101ee2c2863b0d521ca43b38a670f7a131c60595b3046226e48ca819080f30dfc1c4932313ad01de1108c7d03f606c203ac7b32abe038a039cbdd0b5a3f647e7816917a101c631f91f880d30dfc022400380d2000c00a807503b101a60018071002a01cc03b807904ba21243d5806880e7000c00a8073105e212c12e4073800601c400a818f112a01dc03c807300f60974059884880f7000c00a85d127564204001816900f601e487682c51edd01ce0018015031e2254367807300ee01ec03c86490332172434186890d160bd442487ab0ffe066c38d943d2756020c04f81a7023a43743298563298218cc31f8f0b0006130c468419b80e201e47f289028333000c00a818f112a01ec03c86370ca6020c0cc884904b90666038807700f202ce3d58cbf1205020e3248003002a1b2c36780730ba21c6c9d59233013e04748b88ea3010649a472580b304e619da0c7c07b00f24a9a059c00302d201ec03c90431edd02a6365810706f600aa03ac25d18de31c2038c07503ee000c48f80711092431c6388065122d01d605488ab00061b3c039807b00f2247c0b48075122e0194261809303fe081ca668e6f1dce3dbc0bc904280e301c44434075a45a336c6384071800614dc80686d70066237a001c0750152000c03888aa815307344434075839e01d2053c6a91bcd01d6001807183a221e2034ccbf1211003628993088007000c49181d11141000e006831b001a000c03b807b00ea39240ed8ee8801b000c053807700f601d41df8353001a01a446188db06720d247778e4f1a42066403d80790e22330c9f38903158623d448485cd0b0a32a2034c0a7000600341a983bf00ee01ec03a8079197e0d143d68eef1ece393c6908873033201a47dc870d0ad21ab4b1b406980ee01e465f87ad066616ec378863919ad003603b807b118e23bc46f8335069a45cc3d887ad0f3221cc2b0907327f624542ce94a11225000e053807700061674034800d118e23bc46f833522e6458427c400d80d20d4c0068003243a1674053807700f601d403c8071031e32fca4083450f621a1435d8e1b0f32159413d953b11cd01c603b80790336230a034c00d00064874363910d00e601dc03a93c302420c6c16893891c3246ac8079076801b000c90e807700f20034034831b1dbd01a6477807700f20d4c46f834d1dc10036001921d00ee01e4006806906a6236c1a48ee080d31b1c038400d8b3a01dc03c9481068a1adc35d86b91dc20d4c0e38357055e3b7c76d82ff001a3ab2001c00303e2) (ReplayFast.packedGroup 6 0x30e400582fd00a22e3c55e82bb076600f401b824f0c8e4eac1514051801601941278011009702640e88aa0807b07b47c2403794322e3c5fb8abd02362d52012cffd00210086005801106aa008c010851b20e236aa011c54b0a9a1b34259800715be137ca0640219f520b7c8e9401f85a20b849c482e70042002c00882d105ce4e2417080070a96146c00f4021801600442a68dab003f39dc1818156802f5034173401382fe0264833400b8026008400594d706da49dc1688023003e005c6c48d2f026200aa00bc00b06da0b4493b80210026005c01e83d3003e535c0118319062600dc30395010c1a0c6c4528509004a084c6a38b61297e034c29c852d111d00961b683d32b2e57ba00bc01f06da535c011927705a2162c0298016803f0db4a6b802324ee0b4400f8019004a47cca1d936f019a030406588310632181c40983bb076e52fc8d18c6c804b0db493b82d1004a00f60668831079e23f2012c36d29ae008ca398019003e0b441e985d114de001c0759148804749dc168834f060a0c6441883d307a213d405d401380160db493b82d1004600940a0810f23e616f4352883100250096a6b804b0a160e4ca4140238d321a7c005836d24ee0b4401191f32876012c418860d0ba20064081945514de020441b40238a0e002c010814100460db41e985d105a21a7c34c860d29ae49dc01290850ba21a6434f8007281a2b94a7688c8804b421434c82d11262351ca3640238d320db493b82d1018e008c81d402180160db493b82d100360084012803d0d32176464681e907aa337c1e98809108a209c63e80c1000e165432495cc807b0094a6b836d24ee0b4401e804b0a160e4c352404ba3e6032c0a3403d804a008400d836d24ee0b4401e804b0776403c61c831b0a9245942829043060a004c2aa843b16ce1dd2025c02506da180c26c84e720861a94171820f060a004c09f90db213e196492e403d807a006c1b6927705a23ac465680fd06361a9416f84e11fba024c1dd403d8042006c1b6927705a2012c1e983d1042a13d418a8319017600f49e3404b804a008400d836d24ee0b4423f883100260c641898751042a0c6c1ea807522d601941dd403d804a008400d836d24ee0b441e983d1042a58b418a83bb063601d469f8064804734bc00bc05124a5002e0058029004e0b440118377003a0dd400b80131eda0de466983d7018201bcabb8c3d0d8e152c1ee401780160de41bb801d004e008c01482d100da005c0358cd31eda06b200bc00306ea0d8c013802300520b4418082fd05fe30f40c1843d0832108486d8555213e4c641b5843b0856562c07d81dd05be455420b8859007a156c38e814f030e1d12005c0552c3a012c05b805505fe0bf400582d105d620c41e983d10bee13d427f8501014202eca418c45002e06dc06180591daa0f9c6be405980be0f9c02d81b900b1017e14e8dad03ba19dc89f91bf1b09016e02d83e700b23f5c7b884750cf61dfc8a6903d10ca017c09d40c39f9208b46ea40a18096015441883d109fe0f4c05b800b06360b440508c450cee5354003854c814310f41ef835480ab49dc16880550b7a496c00988af00aa02dc040c31b0a95015693b82d10096141c27f831900aa0f3ca61803680ab337c1e98013019a06d2025c00b016e0c6c31083dc801702dc93b82d108f220d44048e7909ea02ec0258055006e002c06282172b46142c0a0935d188a00ac15a84c52c6d00de16885070a0a181cad1400b816e20d4404800b08f239e427a80bb00960154040831b0142033c1248037257a235a050c0b7106a202423c8e7909ea02ec02582d10186050cad182150c0e182c3069473114a459425e850901420b7c18d8e7901fa01d40198dab293502861688e01192d020623c831b05a2192c7cd80cf0286568c10a8607097a0804b27804928d9015605b883506360154a76800701010156337804b016e11e44048e79106a13d405d800b05a20154980866d042e19c4ad1850d0a0e0c6c25185c32016028202ac04b016e11e44048e79106a13d405d82d100aa520ca39850b0906131401540a19b56526c019838e80ab202441a847905a2181cad181430865012e05b8809106a0c6c6c482fd05fe012ca6a866d10b6001c7af94448097002c23c8d89016e202473c883509ea02ec168804b00aa03840df80a1021a03ac01285d922ca5322086c64b0509038605b800b00963624404883501c2043416f94a503ea425492a8599279d043675995da81c3015405b800b009611e46c482ff101239e441a84f501760b4405082df1d663af40158505041e1e4408640a1816e0bf473c88c880ab02dc17e8e791192015405b800b009620d405080e11cf20c6c16f82010f22043427f84f10a99043617f833f063632bc19b80fd025e01d44a7895500661c9a02ac0b7001611e40258835101236240508e7909ea02ec02a80cf0566591a02ac2d101c20bfc17e8d891cf20c6c08680551c2615346d58986821b48cc73c82df04021e449e78579063648dc2a68dab14be0cdc03a8a791c290386093819c8143006400d8d89037e53240bd85932bd1012e16880a1037e038400c804b1c0205ea070c835014206fc8d384791b12202473c84f501760c6c168883308ae51b40fb8acb004a12fca3980eb1a4a172404e80e081d712f42e88208814311e46c482fd1012))) (q (ReplayFast.packedGroup 6 0x2ad415d803c80d7007c00a4063803e0054b1e405b8066064a02cc9790c7e27e202bc1a70e79014e852805b00ae4304388864700b248cc2f6869323c21b7c1fd805900b61c44919805280b3016c02b806324760d64860958500b216c2031c05b00ae48ec1ac90c12b0a018c02cc71100b2188c9d585d104be449a031c05b00ae534c982405f999622ca02dc6470e2219f433a847d00b6333c311930d0dbe1b9c34986c70bda093416f909b25963e1c0a580fd01ca0b5a02dc6470e2219f46268675214a093402d805f00c61004026893480c71c44323811f0bd9017e323871100b619d4852867d08fa14fc1a982391985016e32387110cfa016c29f853d00be02bc229914a80bf191c02f84531511017e32385ed0ba647aa02dc6470e2219d4852824d0cfa313423e8059119224d416f92cb1f0e0b5c0a58d6501c90166155862280af193c65a87110c9e174409a8059220a080c0e4927d00ae42c202cc711026a1a64327927d19ba116c8584057a9ce03d462f405593d207445d740538c8e064454a83cb21ba39c48f040518b7e3f1201ec03d154a01445d481a7174e18fc82b8b6e807b01445d4803d03ee014a01ec0511752015401e955d174e01445d486a7034e2e9430892ed1092431c31d93dd03161cf418f8b3e80a7014c2618ba280ab01945d1405180a22e8c02981f9154a192c4d680550b422e84a9d8a3e80ab00f45d290a51606084459f8af105921da2028c03d174a191c8528b03135a04440288b8280a700f45d28613174e48b440a879f00a600f45d28b03167e2bc4781405380a642945d44053807a2e942e585dd0d621844029825d24ae21245c888170bca0dfc00f849b24323bfa029cba3154a190c01e9635174900f6488803d0e22188c2888ba7135a014c5c1806100aa2e8c2e6861f095a2e4406a8a3e80ab189485291ed0c8e17449d581ff297e047405783cf05b603ac86e920f077d014e01e89ad214a2c0c028d3e9173e203c59f403d92222ea401e8ba30c8e0144010801f00662d1c1aa8dfc80a300545d4403d975200541688051187200f41734051802a097442488170c3a07dc9168ba6807b2ea402882df0079014659f801504ba2124863861d034e194c0c58ba70c764f7418f8b6e807b2ea41978015003e18744889171007a0c0c028848b093620340c08ba1024e04847d34051935a2ea430e8677231201442a3815680a30054025c3c9003d00f673b80378792151a01ac27d01d2406c2fa40218ba20084a8b801e8043174436580330d9e019400f82d1098607fc3a0802105be151c6fb8ea901ae350c72583c50b5a00ac7ec8c9f27c2053c76c402383f207dc3548a7f15fe008c34e82c711a62bb4199864b2b8a15e401a823d065a1eb4378863b163500d635b8283056e478c32a8b1a80472bfc0fc8a7f03ee17dc173915f11a62bb41b483330e22192cae2834703ee07e453f82e722be0da4b00857900222bfc35490110c822c448298ffc8007000c32d40218ba248243658c3907f20d3c1cc802104920eaca4b8d25006617441fb90230046403a010c5d100420fdc9044021804200d495c92e91f4200dc7d28d1b0d96174430594b5204600f42a8807d14c624da01ed2330bee0fe46e383db006a182c00482eb044a3c641d38fa920460f242e89081183231cc49a8f65236e19ec72687190e5e53ea01bc5d1006d00d601085d10d96183c8b88217006a00de1fa9208806b3e941e285d10c1e4ae4974803707ee0fe401a40379f424ae42e895590bda3e7c31686f9086249fc8938c12806b17443078d1b204610241d58fef00ae44f4011c10f020e056403a402180c64ae41e383c500423e940f583db0bba3ea41fb83ff1f3e371c214803501be087c7d0402187f607ac7d4401f80160094852801f1cca008401b90a5007a00cc00f804b003e002c732893505be0044011815307660bfc16b4037a14a024c26b86cb007a00cc124800b003e012c12782d100a64ec42c9935d006e01448ce4053803e429404984d7007a00cc005804b0022410c029822d00120b7c02a8bd11d0e057c0118f4c80ab1b2c00f90a5012600f402582d100b1014e852809309ae014c124906d0d3e1b2c00f803d00960b4402a80598c92402c2cc86710046329c8244055a14a00f4019800b003e012c5e8801f1cca008ca178dab1bb9014e852809309ae1b2c01e80330016007c0258e652102183c82191b70cd6199c336911b14ba2a0a025ce650dd20d54210822b20860e7201ed0a5003e3994005803d00aa0d3a01ec00b214a024c127804b003e399401082490046078c100803d02560d7a01ec01f1cca008426b86cb00660924011800b00220b446a38dab007a0b8c65b8d4b060622f46eb81511da500f636582d11a8e0b7c7ae8ec4803f0b4401e938905ce457c02980590126135c00f40598016009202ac3550e2a0da401983b280a7002c0088ffd007a192c33086cb05a20b9c8af938918fa3804090906d0a9a36ac1858f6d00a600a410a917126e2232433685091b21014e01e94bf0d960b441738c7d271236ac2a6830b20ba192c330906d024238040058fa719a602a462c807280a330f4a52404b8016012c008403d807a002c9c4801100a24eac127804b809600da028c00b05a20b9c8af88c927120044a69890504460194025824e807b0b44173915f2712) (q (ReplayFast.packedGroup 6 0xd241a98f48811302240e889f08113022404f81d113e5027e2e6805b0c4614448f686c3010e0d2417585dd017606a40468599013e4fa40088a5d0c3e02a44ed80af17f102a65e483531f6d027e02d86230d8647b40d48511015202ec043864b0b3207444e78389013d02a60e889da813f016c38881d113ca504c0d5408dab8a020411780c48113022402d408780b6021c0468add013e022456d409f8c260532046c087017630743de8795227602140d3812b238902268f68623031a069a043c349005a4f2a02dc0e1002a0384357805b010e4c9402d808701c202ec04480a9011a024c2eb81a6811b021c12d80e1011a0972044c05b010e18fc07080bb168624045ba833903aa02aa043c08700b6038412e8849218e205c01986af0176130c00f809f04ca02244488077139e56cc4ed409f81c2027c4f74087952e2aa402d80e104ba211c7f880bb066602b490a865515b616fc0438e1701b20f24049405b80b6038412e88530f662ee45bb955f15b9023642987b30119016e070825d108e3fc405d80f700b6010407d8bb5185247645ba40fb8176016c07d809d1b5e007a07dc0fb0176016c02080e104ba211c7f88b7723b230b207dc05b01c202ec4958bb7172a01a4975405b81f603dc0818b750176038412e88490fda205c019801f09362d8c90c805b06fe1a2495585e5022e1f5a081c0fb01ee2dd4070803301f60b4412e884916b20c1c5b140fb81ee02ec070825d10921fb4019801f02062ed401e80fb0b32126c04e921906fe320c955410381ee038412e884900661a9c05d8333159a069c39e8da91865000e1a283331fca0cc434582cf059a05bc3b790f90e9a000c2ff865c81fb0ccc56640fb81c226c401e961b172903de26180e0809b007c02640f5899e34049fd40e98a263052070cbbb01bf074403a40dd870e004206cc6eb05ee4d5206bc9451021033e204944707820ef2065c01d040225147b182e6818f1cf44358867263a332a062c64b214a335c82283be814f1aa432080a7202242dc81c872b0d163b0a061c6472116126c95c83a321ba303c6298ea6811b2dd40468ad88183037466140bb8176063c0e8895e8177290c0e689b0816f18042ff870723b902be03084ac815305a419a8114813f02240e88bb4811b557c5da40898c76022404f80a9011a0744521408d82d21abc3698849102e48b40fb863b218e01ac1328e0727b20ccc04640a982d21abc3698849102e48b40fb8f6100d6060470380a1071207445ca40a183a200f204fc0150d5e05a43698849102e48b40fb82d10c761fb4035809f0302381c173811716b20a7c5b1409f8d5e05a43698849102e48b42e690c7013e099454b823b27b1027e51980898d5e05a43698849102e48b40fb8f6106fe01ac3538185030202242bc92a32a5e0cec5a140898c92126c821845c80f70224579407980f2007a039c3890995018e237815c804714ac01140259b7a224c5d986b91916381c16d812b0b2e24942d18025173a161403181fb052a080403b84050a3e50c40cf94b302c62eec2d6936702aa47ba031c025173a1614703812b0b2e01e45e08d171562048c74083650a2e35544ff402591262ecc095859700f22f043548a6d0bf2345c5588bbb0c862ce2008c01f0021008e2d0807a8023009405b8011004600f2008c5972c760042011c0b715fe1aec011963b16760b2404f94bf049e2e3403980630b9a0284a9d8b8681431aac2d080a8813f2cec5509129171902061df89292372483a008c0630cae04ac1d68011137e347c1a8402380462c645c583490142093c35486bb013e02041998b52813f008c31d8bf28103008c0398063240e073c5f3953b14ad00b635486431469008e0168063003e02bc4118053049e184c04084b10046287419d8afe810300b404f402380c6014c12780af10d6184c411801f0102195497384b11fc20cfc01140af805a22ec0318053049e1aa401680810e7a18ec04fca59171a072c008402d803e01cc031953b01822c5c2d0806300e6027ca9d80c1162e02ec32a85f700a6093c30985cb033602bc37686b7105a370420a802d27ce2c42060c0bb00c6014c127861300e654ec108814d01ee16845c340bb80c617dc04f8053049e184c2e58073033654ec3888b1b17d2084416593e7289a2f3c5ec826d002102be0578b1b0caa173c04f808100e6018c029953b049e2c5c30990fb082a20a458840af80e617dc04f819b042200240578b8d016f074400840af80e617dc04f819b04220b2c04080630caa26fc020805327ce093c5e58bd50ec217f2054c4a90f91027e03180530102093c054809f003e29fc309814d157502a6050824f1542020454783648143014c03140818af2018c04080a1003e29fcb1d83530e22337434e8369098a22e2050c2eb0af201cc03187110dfe58ec1a98b5706d10206040806300a6093c05080d9003e234a050c01f15fd0206031808100a6093a040d28b0f0e20543cf87e5167501f636f86e70d8a26fa039c07300c61bd437e95c480e71bf437a806327be01f412786a9151e18e4852963b01421ca40408767015201cc05782bb15662aecad9823124f502be5508b81171a07e493d40a980c6429437a82670049028603190a5149a099c0d3408180fa093c3548a8f0c7240443788aa1171a1e6c59d407d8dfa1bd49ba806280e7) (ReplayFast.packedGroup 6 0x134434686850d120c9c2c986cf0f5603ec063810383a204a207dc25d109e1de40198b99262a2e6a063d52128e207442ce816319e6273203dc06304ba212401e80c7066601ea063c1d11335026e16882e7022e002c12e88490fda205c425803300c61a9c04d8641053e53dc01e835d2559026e12e88490fda37cc91793a7007902568c480a5051101ee53393a680c7005412e8849218e205c019801300d60b440068063072a01ec96c8395264501ee31d85cd245a07dc1739079116d018e00a82d1002600cc12e8849102e018c91681f705ce431c31d85cd22a20dfc83c806b001a3f7403d865115ce026c0158109014a0254367849b018e102c2278c67047a0c8c16090432afa12542d5923c818f045c88f81a700163bac6868cf519d1018e0358013002a1b3c019825d108e3fc496c802f85a2380c04e80992bfa411c06380632c3202743288ae7239a1664afe818507b610bc335849b22e23884017846f08da1c3a017c0fb005e057207dcd5d044a38ca031d5fd013a16640c283db085e107c335849b1c5a3c9c790802f00c5026604e859903f62ba203dc01304ba212440b80330ca219840fb922d113a074449040578ade002a009c0570bba004a02bc0fb038601ec35380992262015a04cc09901f6070c03d86a7034e1cf431d924c81f703ec49580150066070c40b85dd15860264081810706fe2bdc00541078bba2b0c00a825d109601ec35388e48207454472040fb801a01aa03dc0fb04ba2124168803300d601ec37786ed0d9e1e4482b8307048e041c2988103198a2a6c1bf86490936291c205917b1c89040e03d90570d9e041c298879101f6097442482d100660c1c12385990d5e1fb440b86ef02060b9c700811702421b54268800b094a1ba4a3d8fe6820f04a48318ace820707dc9168e4481f7124454c407b8dda1774035800d002a00cc12e8849102e01ec703812b16da165c34d40f785d62bc41c48b3c81c3190448340d187060042063c6f70dea2b9ca6281a0815702ac5e040398256580c8ab942f093e00e4610855c818b12a42c18436815707444fd40a98152007a046c1fb1fb9017e055859b01b242940298bad018a192c388808d1726336402f8ccb06a616b49bb8fc4818b0314055408d81561bb406c8b410b360cd42cc8aa70ca24f7ca9d90a5077e332c0468bb10816432402a40ab81b2040c06880ab01ee2eb435480d905d61aec07080550c4a2ec4985863b0ca6031a070c0ab01ee2eb42e5861301c23c1c55340e1842203dc5d686130bee0bac068864901b21c440cd89af19de402caa540d181f62a9c32580f7175a2e4c32080ab0d5203648528b050e521c943bc87ef1762034436191ed0c46041c28881a9135e038401e40d180aa034425840fb972603dc5d680d901f61b0c8f68623176206a401e81f91815041e1c48385007a31dc0084103a14a2c1207dc0f7175a01542e580d101ee2eb45c98641178602ae0558585172502ae07d80ab002103ee00681a6815715e406c871101ee2eb41ed90a50c4a26fc6658353160a01545a08d151e0640843d080ab154d03de02980d881c3550c9278a412a76002a06ccbb3013f1b3caa6801504ba00cc4248817218e03645d6809f007a51443579327172602ac5538265176102ae40b81f9251602ac02a409f81b2027c5d640d9802a1b3caa680bb28a2130c5538033034e0364a4c863f1761036626180c5954e0cd45a040bb8bae01aa04fd54d00d6381c006816903ee462c5c988490c8202ac8bb805480bf02bc0b48bb30c9654ec04f90a5001605a45d985dd007a0e240688b050e222f8c288805e815f187c00840ab902e02ac9168bb08157431c40b86a90c3e18740088bb30d8631dc01e81a7176218ec6a4927b0e7a0dfc5c9849b26161924329862f0816291c2cd400da2b6003442a80ab0b5a02ec1a980ae8177005461740af863a2adc7ca40ab87423304006812b007d003624d800c81530bcc2a093f3028900360068651074221542ca878d001a16541d081df2086003432885950742522c3748cc1096a575c0b84049896a554463f84850761003615280a90376108c1d08cc11b5e0124861859510aa062409582df043605ac006830e81530a946d783a11982215470390b3234e079a006c4b5210e0034938957d02f5021e2c8800a80b73364005400d989606fc2b8400b80b6014c054800b010e0044006848f1729003602d8711010e002c0068b07017619245a18353069a166480581bd06d102a60058bb5136202bc05480c506fe02aa062c00d00162c1c4d880870022016c38880af01522eac09985230176165c9f78aa9048a513468f8418815f021c00880610c3e002c01e83870a5e0fcc3e8881722a22ee2055c00b1362021c008805b017626fc174912100c2481401e40a980b6195c05d408780b64fa400589b100162eac02d90a500162c1c4078b428017016c029800b03a227ba005c00b010e003457a400b80b64294043800b150a07e408d8b328017016c852800a801b429402d400b8176016c0058011013e021c00681a7015218ec59940a980b60d14354826b2b31003605d805b0016004404f8087164e0ccc3548b1f0f1e190439e87110c964fa40068b2e8017021c1ed800b03a2263204fc12b0a820a5425c942e811345f468084ce810f021c32582eb011217dc0cd86130422)))) (q (q (ReplayFast.packedGroup 6 0x1aa49038cbd066621ac01e881726f904c605a806280bb0174049412f8a5601d208ac26d00e902360468520817304bc08a86c3017241fa097c3f5025e02bc001412f822a542404980ac824304bc04f4115822a027c09083a7025f184c0014121821a027a08ac71126e6048408a812f0c262dca08ac71126e6048402981151366073c4b0812f82561d7208ac1150e22516402981250253074402f4125901e2d14091c51f0b460d241384121822a010c388945900a60bac08680af00aa168c0b98bbd039e479c53b944d15c104568528053022a04840e88613131d04863098b08823f184c5984115822a047658581d1132104568428541003d00461f9801082230f84008410f87da0042030c0610021043630c801082170f7c008410987ce0042005c1770015041e212800a8207164c00540ff8976002a07ec6e9001500e68c3803881e7184c0b340ef866623b2075c0530125028e88280a281cf006414c40df9eea0ed2069c01f156d019e3558b3515c22ef4604833906922bf2021c0ef00ce313439080431259032e06593e90489032e62687110196126c03e40cb81de1c4437390f7213641fc34a84ef0d2e188c02989bf0196019a067c385002103364a88010801f204400740c7891e0042060cac5019d02ee0bc800a809f02d402740ab839a01d2001c003015502d600180de80f3000c03c40258006009203ac00300e902b6001838e8147000c069409f800627fa04dc003142d02660018a388123000c68b407b800652da03bc003128101ce001892480d7000c5a5406580062b22031c0031739013e0018bc68093000c587404580062cb2020c00315a500d60018ab08067000c54f402780062daa010c003149500562c2852b00e5004ea2b800a800b27740e68a6a8007000c32380150006130c00286fb0af2004c0108eeb09861e4472282470176164c02490568043005412e8de30d5e344c1a284fc8027130c03585990185001600184c300d600140618005000601940ff8033098601ac00987910986005412e88530f663bac6f1804f03a20af2009c2930081001600a82d1000601940ff80330986527c009800501ce57ac3908ae9034a02f484f802705be0c5a002c005293e004c00a82d1000601940ff8033098601ac0b4828b09420d540908021236a19dc01a81a4800b527c009800309860194019806b01460a2c06081210009004e001806500d60e8c24e87210936005412e884909861a9c05d81a7218e01ac95c83a3148e102c009873d030a019442987b3008a013c01e80f30516017c02cd0270811013e36781032abe4932022c6af00d64ae400a84c304ba213c3bc81690c7e4c5c55681d112f5004e3768e4526062a6a007c8e30021000e001801320cd000e0358059002605a4001800d013a32dc2cc849b2816045c00a837f04ba21243f692ab174603f45b24003801e0164009800320822d12001c01504ba211c7f88045109e1de442487ff0fda192c3678013030a05a40018bbf0d5e381c168803d1ad601dca3684c501e6002c04f81210b26374c8b28bbd0b924c52001c25d10921a9c199873d04ba214c3d988471fe2213c3bc88490f560bac0c281690d5e02b41a29215232a074423a92ad0b7e1cb40e982b705720a0c11e824b0005011600986eb009d003e02c8015001e002c0318045052a00340bc817480c7016432581fb002a01a4007800b0b2643d410084c105a21ba4367806300f6519435a945f06e634a436685471ee6300203dc20103f654b41b7809901fd018e0d3805903f60054031800f0016164c87a820109820974428879d00f6122c24d85c7180e1674015837528bd01ee02c864b03f60054034800f0016164c87a820109824864603802b06ea5194a2f807b012203341e183b08123164c24285b280f70b0c04840698e420fc477e400f84ba21243ff87ed02d2153c0fd8063001e01a40e880778af6004c01e8bbf016a4e745cb40698026031c4d9400f8026440c00780450b2e04ac03b92d70b5a042ca1883e91bd1018e009851103d641c45f64059802a01ac009825d1092211c7f88059001a284c031405980b2097442480130d4e069c509873c80b3004c02c81d10561018e00986a715861cf4027c58516b604945cb4049a73a002a020c1a703120e9c79a402181d60082019c20700c9004e00a803304ba212440b8063002606040fb922d109601ec02484b5001601043538fab2c25004e00981f7009d004e020801504ba01ec0098849102e00cc32080690bd1013e02495ff00f5012600a80410c8201ec03180130bba00cc12e80071092205c03582d1013606040fb85e31a1617240839089009e1b2c0248e8c820f01ec020864100660974424881700d6026c031818103ee178c2e48d0b05a2370c37b86a50d962dca04dc5971c0e370ca9f404986e21a92020c10700f6018c009809b0b2e0104495816917260124255800a8137018c04d810782d2462c4238ff11092205c031807b0d9e004c03f8107180647645af4107a2a248b41bf81f7008a060203dc07b002903861688a4e813728c451e407b806609744248817013607dc03d80e1245a018c5cd81d113a903ee0e880e2818f0744ac880e28137004c031818110ba097442487ed00660b441738e010532045c0d3809b0dd201ec1838df309a212947f381a704ba21243f680631be6) (q (ReplayFast.packedGroup 6 0x3a649f180e505c60b540a4814f1d8d002e00193e31996353c19f81170032007c09580e5034e2bc428c8d09094e1fac3fe87f520aa00d47b281d115d6168c18f83291bfe3eb485d8d9b192a06540cb800b0ad63dcc577863908c500d60018033804600be8f688ac8033006400fcdf90e090066aaa81271b4a49cc041827303ca01a449a400185d2000c8c8801f06a601347328cc722be01b40378b57114e001c3628019017e02f40bd82e70d460a04ab480011cea389c082894e80030394578870519ee0464000402b807a074407c4027804255249e484ec8043000c37d807d00061bf437d80210cfa1b7c34a87e3208e00aa010c0030042014c2cb86fb0dbe1b1c36186e7000e010c0268499094240ac334802f11b2009a017c0030df61b7c36386c30dfa567c46440218006001c37d86df0d2e1a5437386fd004213a402682e70b6e49a4015c0030df61b7c36180070dfa19cc24394468047184c6a7402189d61e9c27791cf0042008c001862301963d5c05482df2c4219b4013c35b10ae2dca012c0530005008627580210047000c37d86e68043008416f84ee8043000c27586fb0dfa13bc00386df0d86008404a84088043457c066400380ea074401080630006001c02f858500461f4c06380d31829008e0128002804302b4001800d000e440c0958d3d009a0b8a00bc0c920d5004ead982311815000e09d80ad00ea004c0138017228e000c01d81a700421684094802b007a008c03180c5071204d4044402b86663a5a010c0ad00ea004c01380170042069c01d812f228e00ac39987470ffa1e2c0e8803d0a560d2a015c09f034e000c199803d0242008c08a40218096009c55b8013002e451c00180b5007a012425485a105921aec3e485cd009d004e01380170006004c05a803c802f48a473980330186007a009c02b004e004c1bf80dd016a018c24d921901560082009c04f00561aac01381a7007600bc009873d002e4f6c3d087bd006d004e55b804f0b9a1aac07e8099066604bca4f806300921aec16480f30332027c06c80ff0d920a840fb81fb0402352440a8ff1002613e2017c5dd0056009c0d3803b003e00d404c8333025e527c031807509360274295813d2432041c01f8cc510d600ba01fc8b50c9603f437f82d102421b2c01f81fb1a5e0b7c05d81a2807f0384a829170806b0b4435581a700761d1c00b878b03ee00d2015c0270c9600ec21785890056040c04c80b30f661cac01980030712013c00b93db03ee00dc168808d05cd00de55b82270462465402486bb2a3500ae0278589085e009c0198003071200fc039803703ee07ec100927b181601fc40a881d01323fc43c5802b009203cc27c809f00271674009857e805703fc07e82d10d9a01d429584d5022e04dc0158f6d2356027c9cd8056806f009c01f8073085e00cc001838901fa00ec0228121006e302c03f809901fe039c02082d1098a3f9a022c42f0066000c2e683890b1242dc75c809901b2010416882e700ea045c29592f0808301cc02485a701e60b4c04f945d012e44da01bc027007e10bc0198003071204840578233006e012407a83c901b100de01980fd0c960b4436582e700ea0254778852b006e375a01fc027085e00cc001803b066617c405987670f66302cad295b2806b0b9c03a81170a561352019c64b0135009e05a8027012200ec01a803d0d5600cc00181a70e661d8c01f9233013e013c038824300d500fe35580910e6644d41d1801f00820122019c0ad004e02440278033010a00d4035824303f2192401d8599034e013c8bf801708164f92019c5cd006a07e401e80270c9200ec035824304de1e5c3c987b90ec6352431a962f06fe0374205865309360be446e4027815a00ec0978091004e0bac55b80330c8e028c049894923620a2c20e80eb02c6465c01f4033800601ec8a380030076009c1758ab70d7602440d3873d0de21e843de87ad00824acc808806500660e24a89822b014d0106035803518aa013a013c0590d56451c03b8041004e00f4022864705a246c402781f702350166048805d000601ec0d3805880f7010401e807b034e00b202ec0910c8e028c04981a7129246c4027805903ee0104013811b0079016609d803b0e8e1e643c5873d0fee1ef402c955f009201d40398063007604bc098852b069603f4075805d000600560fc801480bb3bcc02e413180ea017ca2886b9094e43340a785a309f503ae05d841c813707f41018e730a422aba01dc03b026218f4027403b8076000c31d804e80b302d401a403b8076030c00f9229009e18fc04d403b827e18e405180eb100600ec24d820d00b2291a09fc639009e18fc09f80c3003e48a404d40c387464dfc061413f81d6200c38d849b1eb504b608186fe80ff00f402f816500c501e605793da807f1a0401e401782fa013a003c1af00fe06bc003831d04c200fa003c007002e326c00f401780f2001e00f88930966001c3668017025a02b43188825271104de05d8eb2802f1b3400384b305a2007ca0783090dee005a097c1030b32165c09b813f016a031601e80630d5604bc062413f8b42040a09bc137027702d40354137812204dc7398002826f166419980630b2e00f4081838900ea14ac4008415009d04d603a813503a201aa09ac321274504ce0e7803c822b04c42e58133022a01ea099c6b70c82) (ReplayFast.packedGroup 6 0x9402d80191b9201844fb899113a6000c35d86410b1201ae071833310cd0066068806a800f001c00c4031800e00c2002c007000901c6003807080df001c037403f800e00fa01dc007007500ae003802a8083010406a4083800e069a03fc00717ad01f60208cec80ef001c649406d800e361a035c0072bc501a6003956480cf001c57840638082402a02dc007076901660038b24807b001c01e4057800e2c72028c00700fd012e0038972808b001c4ef4043800e272a01cc00713c100ce00389d8805f001c4ee402d800e2622014c007183d009e0038b288043001c2888bd3008a013a00fc07504220d249638ccd10da1a2c968401b81fa01aa007c0071192087400d8029077a003a00ec007007a146402f4015800e00f45948123182d003630985cb0d7d002e07c8007802200cc00380430082015c03640078066010c1a9800b001a001c009c5a319950036019804306a6001c00e8027001a3eec00a80b0801b001c0198043003a009c0068ccb0a3e3b5c0e881b3002600e200ec03306a60394021800b9f760084020804b00161a5405c84ea802b010c0108041080650fc0254013a16a23c2005c0511f85000e00a80750016000c324864b002627dc0338c1f000e049402a401380061bf4005801500ea1aa40098037003a00bc034869509da04ac5b9401d803a01d4456401d80ea01540d3864b0c721aec03a8a9b2625006601b864b0c92013c34b80d7003a19a4060866f0431004e32580128007194c03a80150016000a009c01f06a6000400388ad002602844ef401381ba02bc03e8dd11f6e08944708f1e800703b400981a700820d4c4568003006e19cc02a848b01d20a5c4ef40038026069c35480410d76007c00083690dfe000c33a86730a220adc245891b00b201dc0414013808200640178ced009d002e02080150d76194c0298511005e0d4c0d3802d0d52002c1a480130cea19cc15b848b02720da437f805983a2073c3c080e30206021cadf95988027069c31c86490c960d2407d86a9146a0cccacc872903a21d9c4b9897d002625c2005c053005e00f401681a70a22194c020801500b61c1c072918500b219cc245806301ba02bc030800a80c70fec0294059807a014c28880410c92192c07b8b3d19ee07e46a48165103a017c3ce8059018e171a02dc053005e00f40d3835300821aec02d86390c92192c046805f00b201dc031408d8d52168c04482472255018e1da808280b7014c01781a706a6144402086750ce6122c09c8c150f020da402f8059079e39c40438062805b014c01781a70ca60d4c2888041002a1aec6a7802d13662d140b68bbf101e406402f8aab00b2192c04086730dfe122c8338781020500b632986bb005a016c19980fa80b707440d3804101c6324c51a8b4f12f2419c07e810319b900b602086390ce6122c09c81d1039e1e041b4812d12c100569a1865300ea0474029802f034e14443548041005a1c1c0728af1011a2c3431d80150cea016c33940158c92192c5778a990029016e57580e50082122c33785c7039a1f9c4058a1b06421ffc2be805a811b00b4042c1d101c900b6029802f034e1aa4020802d0cea0adc04281d11326038c31d9598810b0104029802f005a19cc24581a70a220d4c4c18c15039a017c50d8059079a01dc06f8083815e3eda016c1a70c7219243258a99005a260c01e8b01002b005453e402d805a07444b4407f826628ba03ac0110caa01d410280750bee0044a3e407d9e924a24942821880f701846e8407580f619540128bbf0b96084430982eb16924614164807480f701ec32a86b723ce307410887bf0f461f1405b8c1d0f763fc43c38041021a01649b08025186101ee32a807b1c8a01ec199834905d617dc03e864b006e066c1a9800101c608440308d9e80fb195403d833301c6048c5b8407b80f60d2417586550bee010403e864b2b3e084430980351e9101f632982eb0bee0844309807d0c922b1c4be81cb075e2854568812b005e127a03ec0412b3e19d43398f4901e229d203dc0250caa2b8c020802506920bac2fb86530c96567c33a82b706c21ef43df87ed0f061e8c10880ef00f60bbc0fb800906a608dc742815101c501ee020864b0ce604e433a82b705d617dcacf8349042203bc82793bb0d1a0b1c37f82e70af2006408b82eb06a62d940718d9f02c2134203bc007006e037401e40758d6e0bc43d287790bfd01ce0398075021604446e840759b9604247df40739f6237240878fb680d7040c035407195e203746a7406f807a03740688b9680db1214010800707b2206425b84ea800701f4001406bab8a000a034cc77000501969f3800280c74f7c001405d900a000a02cc30d0005015e381800280a7188c001404fa0fe000a026c53f0005012e36f800280931b1c00140458d8a000a021c54100050106388800280130b7c004403f8006014c594863b165500ee0998a20806f4fa4001403580220d4a019c007003d00be00180070a82007e02680088033000c004818d0041004685280028017171c19580108013000c8528353001600247cb820b044e08ac2af8f17011e3dea004c0091d6e47b4001400b800642940018053000600bc001800b00020d3c6a787110032001c57880e501ba01846df83b50c92402c08040198bee002c00080e500c255dc68c8dc48017000c00580330006))) (q (ReplayFast.packedGroup 5 0x3c942801705ad006e008803d008a007c016400780220d4c002851100a600449448007002f0004012802b002200142888053006e005c8d2800d0c260bb44c585130059005e28f852b003a0d2402c400780020014288805300224a246cf8037000e147c295805504220162003c02500020014288804f00a6001c6e880112512367c1138d8f00fa00246b480370b7e17146e78dcb0ace005c62493011b06006c0c38448805700040088005006a00c42df8dcf006e398a006c011136a0d244c84005804a0004002804d005600ec01e800d00bd00ee0e8802a80730094006c011001900ae0028029800200940268029007a00ac02f4033804a00444f3898b0c26007a014c001009a00a4005402b804600440014029804a004400180290046279a014c083004a004400180770046262c4f583490d7618ec03540238d72168c98e802190da00663e19518801700040128083009a002c01780330d72168c01c80690b9a0044001802d0e122a8c416808b10d6122c205804b0ffe04f400d90df0085003600186d8800b0014027804900a60d4c4568dcc800b009402780491bca00140118dcc800b013c02483528003001401e8011004a00640108001136626d4071800d1305000601a8001007a00640108369004a00a4032805b00de01846e44029807a006401f8021804a000400888ad0046039403880611bb2016c020870500da04646b84019804a000400880191a9e039403880af00c237640e6803b00b500660088081004a00f400c80dd00de26cc3248063007d00660088081004a00d4000801900ca016c6e48fb700c202bc4d940198106009401f89b3136e33a403c4005806a0004002802500b60064039886108f239c401a80010022086485382d6803300440424005800a0044324808100c637ec012802b0042020c01f8ce920ce41bc06e80af1941001601a80010022006400288ad06d219240318029007f009401f80af20cd00a60e78962800b00a4002403f806a000403d4029821a009401a80010022007c0148d4f00f6263a014c10d0c92004406e802901ca072c01dc0410e0900a62e5810d003e01d435b8035000200441b4870b00c621ac436871f102e1f1408992b50bc9001601a80010022019c1b480250c92018c01d800500a2003603a800c803300640148025021a004403386b700ea1c2c00f886b004e015c01f8817019e489a014c01900020044012805b0052008c072807100c23762014c02500b600d4086802901ba3eda014c10d003e016c01a80010022263c590806101a2372200cc011115a00d40008019008a0094030802900b601fc6e44019802222b401a80010d56) (q (ReplayFast.packedGroup 4 0x4a40054003800200dc00380050006000400483ff00a500260008003014a00dc004800700aa00340448d0313a64e445b9400f8002001c288852b0a26014c01b800b801e0152004c01100160024012898e8013009400480008017004c01289b3004a002c35d8007002a014c28889e70b4600849b04015804a002c35d8007002a01d496389e710da144c2d18018802b00944fb400b806e0002003c001004a0044003802f006e0052003c00700a600f40e88511001600f2003c007008a184c00d4003802e074400140178002000c01b803d0072017a001c00300a614440144013800200940088009806e00540008037000b00e4094400380020014001803700aa00e4003c1d10079000e0128001000a00dc02a80450a26001c01480030092013a002c00100ea0014004801b006e001c007c03300bd00260008025000a01d43098037005e279c003c5130045001600080250022003c01b80050c26047c01c8026800b00040028007006e004400480352a92398c0ad80111d42004c7554009800a005c1128a550012365a00bc001006e005c0aa8eba802f0044aa4815b1d15003e0008075000a00dc007821100ea4b1c1a4886d0f460554177400f807a1b6402f4007802201d494492852a8e011a002c001004a001428880530022001c01a803700ba) (ReplayFast.packedGroup 0 0x3800f000601d400085a3263a21b43e180da8003000400185f7006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38651 : (runProg 6 (evenMask 217) (s38651,get4 s38651 0) p38651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h112 h116 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38651 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z907 90),(R (R Z4899 u76 76) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1855,Z5715,Z1855,Z1855⟩,⟨(R Z2638 u35 35),Z6896,(R Z2638 u35 35),(R Z2638 u35 35)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3992 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),Z5211,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z6096 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2936 57),Z7096,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4392 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1374,(R Z5432 u96 96),Z1374,Z1374⟩,⟨(R u99 Z2220 99),(R Z6488 u116 116),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u63 Z3228 63),Z7498,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4799 u76 76) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1718,(R Z5587 u96 96),Z1718,Z1718⟩,⟨(R u62 Z2358 62),(R Z6762 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,Z7700,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u67 67),Z4956,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1897,(R Z5775 u117 117),Z1897,Z1897⟩,⟨(R u20 Z2686 20),Z6928,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z295,(R Z4043 u76 76),Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z5235 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2075 120),Z6188,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2962 121),(R Z7143 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4456 u96 96) u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1450,Z5458,Z1450,Z1450⟩,⟨Z2250,Z6577,Z2250,Z2250⟩,⟨Z3324,(R Z7559 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4820 u76 76) u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1749,(R Z5609 u96 96),Z1749,Z1749⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6813,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3574,(R (R Z7757 u28 28) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R Z4982 u96 96),Z1030,Z1030⟩,⟨Z1945,Z5898,Z1945,Z1945⟩,⟨(R u62 Z2789 62),Z6983,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4196,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),Z5260,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z6272,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z7244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,Z4584,Z535,Z535⟩,⟨Z1554,(R (R Z5512 u93 93) u96 96),Z1554,Z1554⟩,⟨Z2282,Z6692,Z2282,Z2282⟩,⟨Z3376,(R Z7594 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),(R Z4841 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1792 99),(R Z5641 u96 96),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u48 (R u16 Z2463 16) 48),(R Z6843 u28 28),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3617,Z7791,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3877,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1080,Z5006,Z1080,Z1080⟩,⟨Z1973,Z6008,Z1973,Z1973⟩,⟨(R u120 Z2858 120),Z7037,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4320 u96 96),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5298,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2171,(R Z6409 u28 28),Z2171,Z2171⟩,⟨(R (R Z3119 u116 116) u122 122),Z7334,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u16 Z564 16),(R Z4745 u76 76),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5542 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),Z6732,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3425,(R Z7646 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4864 u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1831,Z5675,Z1831,Z1831⟩,⟨Z2581,(R Z6876 u116 116),Z2581,Z2581⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u84 84),Z4925,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1870 u116 116),Z5738,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u99 Z2656 99),Z6900,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z267,(R (R Z4000 u76 76) u96 96),Z267,Z267⟩,⟨(R Z1128 u94 94),(R Z5218 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z6116,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z7103,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4407 u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5437 u96 96),Z1378,Z1378⟩,⟨(R u99 Z2226 99),Z6512,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7508,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z654 16),(R Z4803 u76 76),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1729,(R Z5592 u96 96),Z1729,Z1729⟩,⟨(R u62 Z2365 62),Z6794,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,Z7727,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),(R (R Z4966 u93 93) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1920 u117 117),Z5790,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2731,Z6953,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z302 7),(R Z4068 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5239 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6212,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7168 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z484,Z4480,Z484,Z484⟩,⟨Z1461,Z5467,Z1461,Z1461⟩,⟨(R u48 Z2254 48),Z6588,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3337,(R Z7568 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4826 u76 76) u96 96),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1753,(R Z5615 u96 96),Z1753,Z1753⟩,⟨Z2438,Z6817,Z2438,Z2438⟩,⟨Z3589,(R (R Z7764 u28 28) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R (R Z4987 u96 96) u117 117),Z1044,Z1044⟩,⟨Z1952,Z5942,Z1952,Z1952⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6995 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4204 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,Z6292,Z2141,Z2141⟩,⟨(R u121 Z3058 121),Z7257,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4680 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u63 Z1560 63),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2292 u76 76),Z6708,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3384,(R Z7603 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z754 u80 80),(R Z4847 u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 Z1799 99),Z5655,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2507,Z6848,Z2507,Z2507⟩,⟨Z3633,(R Z7810 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3881,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1088,Z5013,Z1088,Z1088⟩,⟨Z1977,(R Z6024 u116 116),Z1977,Z1977⟩,⟨(R u120 Z2912 120),Z7049,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4340,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5308 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2180,Z6432,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7356 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z609,(R Z4769 u76 76),Z609,Z609⟩,⟨(R u1 Z1677 1),(R (R Z5547 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2334,Z6739,Z2334,Z2334⟩,⟨Z3443,Z7656,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),(R Z4871 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R Z5683 u117 117),Z1835,Z1835⟩,⟨Z2586,(R Z6881 u116 116),Z2586,Z2586⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),Z4931,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1876,Z5745,Z1876,Z1876⟩,⟨Z2668,Z6912,Z2668,Z2668⟩⟩,⟨⟨Z287,(R Z4020 u76 76),Z287,Z287⟩,⟨(R u7 Z1137 7),(R Z5224 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2045 48),(R Z6132 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2954 121),Z7124,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4432 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z5443,Z1389,Z1389⟩,⟨Z2242,(R Z6528 u116 116),Z2242,Z2242⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7518,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 Z664 16),(R Z4808 u76 76),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1736,(R Z5598 u96 96),Z1736,Z1736⟩,⟨(R u126 Z2382 126),Z6801,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,(R Z7736 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z983 20),(R Z4970 u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1925,(R Z5803 u117 117),Z1925,Z1925⟩,⟨(R Z2741 u61 61),Z6965,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4080,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5245 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2105,(R Z6228 u116 116),Z2105,Z2105⟩,⟨(R u57 Z3020 57),Z7211,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,Z4524,Z493,Z493⟩,⟨(R Z1471 u61 61),Z5475,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2258,Z6628,Z2258,Z2258⟩,⟨Z3352,Z7584,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4830 u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R (R Z5621 u96 96) u117 117),Z1757,Z1757⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6829 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3595,Z7771,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1050,Z4993,Z1050,Z1050⟩,⟨Z1960,Z5968,Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7010,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,Z4223,Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5273 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2159,Z6368,Z2159,Z2159⟩,⟨(R Z3092 u64 64),Z7267,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z548,(R Z4736 u76 76),Z548,Z548⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5524 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2297,Z6717,Z2297,Z2297⟩,⟨Z3390,Z7627,Z3390,Z3390⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R Z4853 u76 76),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5661,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u121 Z2535 121),(R Z6854 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,(R Z7838 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3885,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1102,Z5019,Z1102,Z1102⟩,⟨(R u7 Z1992 7),Z6040,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2924 120),Z7056,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4372 u93 93) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R Z5421 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u122 122),Z6448,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7367,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z623,(R Z4773 u76 76),Z623,Z623⟩,⟨(R u65 Z1694 65),(R (R Z5555 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2344,(R Z6746 u116 116),Z2344,Z2344⟩,⟨Z3449,(R Z7680 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z854 65),(R Z4878 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u35 35),Z5696,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6887,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4952 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1888,Z5759,Z1888,Z1888⟩,⟨(R u20 Z2676 20),(R Z6922 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z291,(R (R Z4033 u76 76) u117 117),Z291,Z291⟩,⟨(R u7 Z1145 7),(R Z5229 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2062 120),Z6168,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2958 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z453,(R Z4448 u96 96),Z453,Z453⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨Z2246,(R Z6560 u28 28),Z2246,Z2246⟩,⟨Z3320,(R (R Z7529 u28 28) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z687,(R (R Z4815 u76 76) u93 93),Z687,Z687⟩,⟨Z1741,(R Z5603 u96 96),Z1741,Z1741⟩,⟨(R u126 Z2394 126),Z6805,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,(R Z7740 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4977 u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1931,Z5874,Z1931,Z1931⟩,⟨Z2772,Z6976,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z317 7),Z4104,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1187 20),Z5253,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2119 121),Z6248,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7223,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z517,Z4559,Z517,Z517⟩,⟨(R u62 Z1515 62),(R Z5504 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2262,Z6672,Z2262,Z2262⟩,⟨Z3359,(R Z7589 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4836 u76 76) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R (R Z5628 u96 96) u117 117),Z1761,Z1761⟩,⟨(R u48 Z2455 48),(R Z6837 u116 116),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3613,Z7784,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4998 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R u63 Z2839 63),(R Z7025 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4313 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5286,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,(R Z6396 u116 116),Z2164,Z2164⟩,⟨Z3104,(R Z7288 u116 116),Z3104,Z3104⟩⟩,⟨⟨Z555,(R Z4740 u76 76),Z555,Z555⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5534 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,⟨Z3417,Z7634,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R Z4859 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5668 u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2548 121),(R Z6861 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7849 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3975 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R Z5043 u117 117),Z1109,Z1109⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6068,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u120 Z2928 120),Z7064,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4384 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5426 u93 93),Z1369,Z1369⟩,⟨(R Z2210 u35 35),Z6472,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3201 126),(R Z7491 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z632,(R Z4778 u76 76),Z632,Z632⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5564 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2348,(R Z6754 u28 28),Z2348,Z2348⟩,⟨Z3472,(R Z7685 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4890 u76 76) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u99 Z1848 99),Z5709,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2620,(R Z6891 u28 28),Z2620,Z2620⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z908 90),Z4922,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1857,(R Z5721 u117 117),Z1857,Z1857⟩,⟨(R u99 Z2651 99),Z6897,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3995 u76 76) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),Z5212,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z6100,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z7097 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4399 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5433 u96 96),Z1375,Z1375⟩,⟨Z2222,Z6492,Z2222,Z2222⟩,⟨(R u63 Z3229 63),(R Z7499 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4800 u76 76) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1723,(R Z5588 u96 96),Z1723,Z1723⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6770,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3510,Z7701,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),Z4958,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1899,Z5777,Z1899,Z1899⟩,⟨Z2722,Z6929,Z2722,Z2722⟩⟩,⟨⟨Z296,(R Z4044 u76 76),Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5236 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u112 112),Z6192,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2963 121),Z7148,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,(R Z4463 u96 96),Z473,Z473⟩,⟨Z1455,Z5459,Z1455,Z1455⟩,⟨Z2251,Z6580,Z2251,Z2251⟩,⟨Z3326,(R Z7562 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4821 u76 76) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1750,(R Z5611 u96 96),Z1750,Z1750⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6814,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3575,(R Z7759 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z4983 u96 96),Z1032,Z1032⟩,⟨Z1948,Z5906,Z1948,Z1948⟩,⟨(R u62 Z2790 62),Z6986,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4199 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),Z5262,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),Z6276,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),(R Z7248 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z538,(R Z4635 u117 117),Z538,Z538⟩,⟨Z1555,(R (R Z5513 u93 93) u96 96),Z1555,Z1555⟩,⟨(R Z2289 u112 112),(R Z6696 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3378,(R (R Z7595 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R Z4843 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1793 99),(R (R Z5643 u96 96) u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u48 (R u16 Z2467 16) 48),(R Z6844 u28 28),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,⟨Z3619,(R Z7792 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z163,Z3878,Z163,Z163⟩,⟨Z1081,Z5007,Z1081,Z1081⟩,⟨Z1974,Z6012,Z1974,Z1974⟩,⟨(R (R Z2877 u117 117) u127 127),Z7042,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4324,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5299 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2173,(R Z6412 u28 28),Z2173,Z2173⟩,⟨(R Z3120 u122 122),Z7338,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z599,(R Z4746 u76 76),Z599,Z599⟩,⟨Z1659,(R Z5543 u93 93),Z1659,Z1659⟩,⟨(R Z2320 u61 61),Z6735,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3427,(R Z7648 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R Z4866 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R Z5676 u117 117),Z1832,Z1832⟩,⟨Z2582,Z6878,Z2582,Z2582⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z4926,Z917,Z917⟩,⟨Z1871,(R Z5739 u117 117),Z1871,Z1871⟩,⟨(R u99 Z2658 99),Z6901,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z268,(R Z4004 u76 76),Z268,Z268⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2030,Z6120,Z2030,Z2030⟩,⟨(R u57 Z2946 57),(R Z7105 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4408 u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5438 u96 96),Z1381,Z1381⟩,⟨(R u99 Z2230 99),Z6516,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7510 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z656 16),(R Z4804 u76 76),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1731,(R Z5593 u96 96),Z1731,Z1731⟩,⟨(R u62 Z2367 62),Z6795,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,(R Z7728 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3801,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u20 Z977 20),(R Z4967 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1921 u117 117),Z5791,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2735,Z6955,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R Z4071 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5241 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6216,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7170 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4484,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1464,(R Z5469 u117 117),Z1464,Z1464⟩,⟨(R u48 Z2255 48),Z6592,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3339,Z7572,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4827 u76 76) u96 96),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1754,(R Z5617 u96 96),Z1754,Z1754⟩,⟨Z2440,Z6818,Z2440,Z2440⟩,⟨Z3591,(R Z7765 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z4989 u96 96),Z1046,Z1046⟩,⟨Z1954,Z5956,Z1954,Z1954⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6997 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4208,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),Z5268,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2145,Z6352,Z2145,Z2145⟩,⟨(R u121 Z3059 121),Z7261,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4688,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1564,(R (R Z5519 u93 93) u96 96),Z1564,Z1564⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6712 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3385,Z7607,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z770 16),(R Z4849 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u99 Z1802 99),Z5657,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u57 Z2509 57),Z6851,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R Z7813 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3882,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1098,Z5015,Z1098,Z1098⟩,⟨(R u7 Z1981 7),Z6028,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2913 120),(R Z7051 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4348,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5418 u93 93) u96 96),Z1341,Z1341⟩,⟨(R Z2183 u122 122),Z6436,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3191 62),(R Z7358 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z618,(R (R Z4770 u76 76) u93 93),Z618,Z618⟩,⟨(R u1 Z1678 1),(R Z5549 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2336,Z6742,Z2336,Z2336⟩,⟨Z3445,Z7657,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4872 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z5685,Z1836,Z1836⟩,⟨Z2596,(R Z6883 u116 116),Z2596,Z2596⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z4932,Z943,Z943⟩,⟨Z1877,(R Z5748 u117 117),Z1877,Z1877⟩,⟨(R u20 Z2670 20),Z6918,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z288,(R Z4028 u76 76),Z288,Z288⟩,⟨(R u7 Z1139 7),(R Z5225 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),Z6136,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2955 121),(R Z7126 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4435 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z5444,Z1390,Z1390⟩,⟨(R u48 Z2243 48),Z6532,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3317,(R Z7520 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z667 16),(R (R Z4809 u76 76) u117 117),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1738,(R Z5599 u96 96),Z1738,Z1738⟩,⟨(R u126 Z2384 126),Z6802,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3527,(R Z7737 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z986 20),(R Z4971 u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1926,(R Z5824 u117 117),Z1926,Z1926⟩,⟨(R Z2743 u61 61),(R Z6969 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4084,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),Z5247,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z6232,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),(R Z7213 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,Z4532,Z503,Z503⟩,⟨(R u62 Z1504 62),(R Z5484 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u48 Z2259 48),Z6656,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3353,Z7585,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4832 u76 76) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5623 u96 96),Z1758,Z1758⟩,⟨(R (R Z2451 u112 112) u127 127),Z6830,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3596,Z7772,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),Z4994,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1961,Z5976,Z1961,Z1961⟩,⟨Z2825,Z7022,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4224,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5275,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2161,Z6380,Z2161,Z2161⟩,⟨(R (R Z3093 u28 28) u64 64),Z7268,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4737 u76 76) u93 93),Z550,Z550⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5527 u93 93),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2302,Z6719,Z2302,Z2302⟩,⟨Z3412,(R Z7628 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R Z4854 u76 76),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5663,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R Z7844 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1103,Z5021,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7058 u28 28),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4376 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1364 u28 28),(R Z5422 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2188 u122 122),Z6452,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3195 126),Z7392,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z625,(R Z4774 u76 76),Z625,Z625⟩,⟨(R u65 Z1695 65),(R Z5557 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2345,Z6750,Z2345,Z2345⟩,⟨Z3469,Z7681,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4879 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1844,(R Z5698 u117 117),Z1844,Z1844⟩,⟨(R Z2611 u122 122),Z6888,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4953 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1893,(R Z5764 u117 117),Z1893,Z1893⟩,⟨Z2680,Z6923,Z2680,Z2680⟩⟩,⟨⟨Z292,(R (R Z4035 u76 76) u117 117),Z292,Z292⟩,⟨(R u7 Z1146 7),(R Z5230 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2068 120),Z6172,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2959 121),Z7137,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4451 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5450 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2247 48),(R (R Z6564 u28 28) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3321,Z7535,Z3321,Z3321⟩⟩,⟨⟨Z696,(R (R Z4816 u76 76) u93 93),Z696,Z696⟩,⟨Z1743,(R (R Z5604 u96 96) u117 117),Z1743,Z1743⟩,⟨(R Z2396 u112 112),Z6807,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3534,(R Z7743 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4979 u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1933,Z5878,Z1933,Z1933⟩,⟨(R u62 Z2777 62),Z6978,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4108 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),(R Z5254 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2121 121),Z6252,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7225 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z518,Z4560,Z518,Z518⟩,⟨(R u62 Z1516 62),(R (R Z5509 u93 93) u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2270,Z6680,Z2270,Z2270⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R Z4838 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R Z5630 u96 96),Z1762,Z1762⟩,⟨(R u48 (R u16 Z2458 16) 48),Z6838,(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,⟨Z3614,Z7787,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5000,Z1076,Z1076⟩,⟨Z1968,(R Z5992 u28 28),Z1968,Z1968⟩,⟨(R u63 Z2842 63),Z7026,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4315 u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u90 Z1316 90),Z5287,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2166,Z6400,Z2166,Z2166⟩,⟨Z3107,Z7320,Z3107,Z3107⟩⟩,⟨⟨(R u16 Z557 16),(R Z4741 u76 76),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5536 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2313,Z6726,Z2313,Z2313⟩,⟨Z3420,Z7639,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z817 1),(R Z4860 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R Z2556 u117 117),Z6869,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3666,(R Z7851 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3976 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5208 u93 93),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6080,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R Z2929 u116 116) 120),Z7083,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4387 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R (R Z5427 u93 93) u117 117),Z1370,Z1370⟩,⟨Z2212,Z6476,Z2212,Z2212⟩,⟨(R u126 Z3202 126),Z7492,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4779 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6755,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3498,(R Z7688 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u90 Z895 90),(R Z4892 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u99 Z1849 99),Z5711,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2634 u35 35),Z6892,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z4923 u93 93),Z909,Z909⟩,⟨Z1859,(R Z5728 u117 117),Z1859,Z1859⟩,⟨Z2652,Z6898,Z2652,Z2652⟩⟩,⟨⟨Z247,(R (R Z3996 u76 76) u93 93),Z247,Z247⟩,⟨(R Z1126 u94 94),Z5214,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6104,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2940 57),Z7098,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4400 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5434 u96 96),Z1376,Z1376⟩,⟨(R u99 Z2223 99),(R Z6496 u28 28),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u63 Z3230 63),Z7500,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z652,(R Z4801 u76 76),Z652,Z652⟩,⟨Z1724,(R Z5589 u96 96),Z1724,Z1724⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6774,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3512,(R Z7703 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),Z4960,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1902,Z5781,Z1902,Z1902⟩,⟨Z2723,Z6931,Z2723,Z2723⟩⟩,⟨⟨Z297,Z4056,Z297,Z297⟩,⟨(R u71 Z1163 71),(R Z5237 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z6196 u28 28),Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u122 122),Z7158,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4464 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1458,Z5464,Z1458,Z1458⟩,⟨Z2252,Z6584,Z2252,Z2252⟩,⟨Z3327,(R Z7564 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1751,(R Z5612 u96 96),Z1751,Z1751⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6815,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3577,(R (R Z7761 u28 28) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z4985 u96 96),Z1038,Z1038⟩,⟨Z1950,Z5910,Z1950,Z1950⟩,⟨(R u62 Z2792 62),Z6988,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4200 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5263,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2131,Z6284,Z2131,Z2131⟩,⟨(R u121 Z3047 121),(R Z7253 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4636 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u63 Z1557 63),(R (R Z5515 u93 93) u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6700,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3380,(R Z7596 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R Z4844 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1794 99),(R Z5645 u96 96),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z6845 u28 28),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3620,(R Z7794 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z180,Z3879,Z180,Z180⟩,⟨Z1082,(R Z5008 u117 117),Z1082,Z1082⟩,⟨Z1975,Z6016,Z1975,Z1975⟩,⟨(R u120 Z2907 120),(R Z7043 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4328,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5303 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2175,Z6416,Z2175,Z2175⟩,⟨(R (R Z3121 u116 116) u122 122),Z7340,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z603,(R (R Z4747 u76 76) u117 117),Z603,Z603⟩,⟨(R u1 Z1666 1),(R Z5545 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2321 u61 61),Z6737,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,(R (R Z7650 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),(R Z4868 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z5678,Z1833,Z1833⟩,⟨Z2584,(R Z6879 u116 116),Z2584,Z2584⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),Z4927,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1873,Z5741,Z1873,Z1873⟩,⟨(R u99 Z2659 99),Z6909,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z269,(R Z4008 u76 76),Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z5222 u93 93) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2032 48),Z6124,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2947 57),Z7107,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4416 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z5439 u96 96) u117 117),Z1384,Z1384⟩,⟨(R u99 Z2233 99),Z6520,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7512 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R Z4805 u76 76),Z657,Z657⟩,⟨Z1734,(R (R Z5594 u96 96) u117 117),Z1734,Z1734⟩,⟨(R u62 Z2368 62),(R Z6796 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,Z7729,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨(R u20 Z980 20),(R Z4968 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1923 u117 117),(R Z5792 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2738,(R Z6957 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z306 7),(R Z4072 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z5242 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6220,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,Z7176,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z486 90),Z4516,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1469 u61 61),Z5471,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2256,(R Z6596 u116 116),Z2256,Z2256⟩,⟨Z3341,(R Z7578 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4828 u76 76) u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1755,(R Z5619 u96 96),Z1755,Z1755⟩,⟨(R (R Z2448 u112 112) u127 127),Z6824,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3593,(R (R Z7766 u28 28) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,Z4991,Z1047,Z1047⟩,⟨Z1957,Z5960,Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4216,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),Z5269,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z6356,Z2151,Z2151⟩,⟨(R u121 Z3060 121),Z7262,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4716 u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u63 Z1566 63),(R Z5522 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6713,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3386,Z7619,Z3386,Z3386⟩⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R Z4850 u76 76),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨(R u99 Z1805 99),Z5658,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u57 Z2512 57),Z6852,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,(R Z7815 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3883,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1100,Z5016,Z1100,Z1100⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2914 120),Z7054,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4356 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z5419 u93 93),Z1358,Z1358⟩,⟨(R Z2185 u122 122),Z6440,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3192 62),(R (R Z7360 u28 28) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z620,(R (R Z4771 u76 76) u96 96),Z620,Z620⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5551 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,⟨Z3446,Z7661,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R Z4874 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z5693,Z1837,Z1837⟩,⟨(R (R Z2607 u116 116) u122 122),Z6884,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z4933 u117 117),Z958,Z958⟩,⟨Z1879,Z5753,Z1879,Z1879⟩,⟨Z2674,Z6919,Z2674,Z2674⟩⟩,⟨⟨Z289,(R Z4031 u76 76),Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5226 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z6148,Z2057,Z2057⟩,⟨(R u121 Z2956 121),(R Z7128 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4439 u96 96),Z436,Z436⟩,⟨Z1391,Z5445,Z1391,Z1391⟩,⟨Z2244,(R Z6536 u28 28),Z2244,Z2244⟩,⟨Z3318,Z7521,Z3318,Z3318⟩⟩,⟨⟨Z683,(R (R (R Z4813 u76 76) u93 93) u96 96),Z683,Z683⟩,⟨Z1739,(R Z5600 u96 96),Z1739,Z1739⟩,⟨(R u126 Z2391 126),Z6803,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,(R Z7738 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z989 20),(R Z4973 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1928,Z5855,Z1928,Z1928⟩,⟨(R Z2744 u61 61),(R Z6972 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4092,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,Z5248,Z1177,Z1177⟩,⟨(R u121 Z2115 121),Z6240,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z7217 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,(R Z4540 u117 117),Z514,Z514⟩,⟨(R u62 Z1509 62),Z5494,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u48 Z2260 48),Z6664,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3355,(R Z7586 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4833 u76 76) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R Z5626 u96 96),Z1759,Z1759⟩,⟨(R (R Z2452 u112 112) u127 127),Z6835,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3609,Z7773,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨(R (R Z1073 u93 93) u117 117),Z4996,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨(R u63 Z2836 63),Z7023,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4240 u117 117),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5277,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2162,Z6384,Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7285 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z4738 u76 76) u96 96),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5530 u93 93),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2304,Z6720,Z2304,Z2304⟩,⟨Z3413,(R Z7630 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4855 u76 76) u117 117),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5666,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,(R Z7846 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3898,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5032 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6056,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7059,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z387,(R Z4379 u93 93),Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5423 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2189,(R Z6456 u28 28),Z2189,Z2189⟩,⟨(R u126 Z3197 126),(R Z7393 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z626,(R Z4775 u76 76),Z626,Z626⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5560 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2346,Z6751,Z2346,Z2346⟩,⟨Z3470,Z7682,Z3470,Z3470⟩⟩,⟨⟨Z859,(R Z4881 u76 76),Z859,Z859⟩,⟨(R u99 Z1845 99),Z5700,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6889,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z4954,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1894,Z5766,Z1894,Z1894⟩,⟨(R u20 Z2681 20),Z6924,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z293,(R (R Z4036 u76 76) u117 117),Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,Z6180,Z2069,Z2069⟩,⟨(R u121 Z2960 121),Z7141,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z462,(R Z4452 u96 96),Z462,Z462⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5454,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u48 Z2248 48),(R Z6568 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3322,Z7536,Z3322,Z3322⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4817 u76 76) u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1744,(R Z5606 u96 96),Z1744,Z1744⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,⟨Z3550,(R Z7744 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z4980 u96 96),Z1023,Z1023⟩,⟨Z1934,Z5886,Z1934,Z1934⟩,⟨(R u62 Z2780 62),Z6979,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1199 20),Z5256,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2123 121),(R Z6256 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z7232,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,Z4568,Z519,Z519⟩,⟨(R u62 Z1520 62),(R (R Z5510 u93 93) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2271,(R Z6684 u116 116),Z2271,Z2271⟩,⟨Z3373,(R Z7592 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R Z4839 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z5638 u96 96),Z1763,Z1763⟩,⟨(R u48 Z2459 48),(R Z6839 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3615,Z7788,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1077,Z5002,Z1077,Z1077⟩,⟨Z1971,Z5996,Z1971,Z1971⟩,⟨(R Z2848 u56 56),(R Z7032 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4316 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1317 90),(R Z5288 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2167,Z6404,Z2167,Z2167⟩,⟨Z3116,(R Z7322 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u16 Z559 16),(R Z4742 u76 76),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u16 Z1609 16),(R Z5537 u93 93),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2316 u61 61),(R Z6729 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3422,(R Z7641 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),(R Z4862 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5672,Z1829,Z1829⟩,⟨Z2560,Z6870,Z2560,Z2560⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5209 u96 96),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6084,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R Z2930 u116 116) 120),Z7084,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4388 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,(R Z5429 u93 93),Z1372,Z1372⟩,⟨(R Z2213 u35 35),Z6480,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3207 126),Z7496,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z647,(R (R Z4780 u76 76) u117 117),Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z5575 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2354 62),Z6759,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,(R Z7693 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z897,(R (R Z4894 u76 76) u117 117),Z897,Z897⟩,⟨(R u99 Z1851 99),Z5712,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2635,Z6893,Z2635,Z2635⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z910 90),(R Z4924 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1862,Z5730,Z1862,Z1862⟩,⟨(R u99 Z2655 99),(R Z6899 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z259,(R (R Z3999 u76 76) u96 96),Z259,Z259⟩,⟨(R Z1127 u94 94),Z5216,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6108,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2941 57),Z7101,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4405 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5435 u96 96),Z1377,Z1377⟩,⟨(R u99 Z2224 99),Z6500,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u63 Z3231 63),Z7503,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u16 Z653 16),(R Z4802 u76 76),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1726,(R Z5590 u96 96),Z1726,Z1726⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6793,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3515,Z7724,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),(R Z4962 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1919,(R Z5784 u117 117),Z1919,Z1919⟩,⟨Z2729,Z6950,Z2729,Z2729⟩⟩,⟨⟨Z298,Z4064,Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z5238 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6200,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7167,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4473,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1459,Z5465,Z1459,Z1459⟩,⟨(R u48 Z2253 48),Z6585,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3333,(R Z7566 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z705,(R (R Z4824 u76 76) u93 93),Z705,Z705⟩,⟨Z1752,(R (R Z5613 u96 96) u117 117),Z1752,Z1752⟩,⟨(R u63 Z2413 63),(R Z6816 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3579,(R Z7763 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,(R Z4986 u96 96),Z1041,Z1041⟩,⟨Z1951,Z5918,Z1951,Z1951⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6990 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4203 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5264 u117 117),Z1235,Z1235⟩,⟨Z2136,(R Z6288 u116 116),Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R (R Z7255 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4644,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1558,(R (R Z5516 u93 93) u96 96),Z1558,Z1558⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6704 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3382,Z7601,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4845 u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1797 99),(R (R Z5648 u96 96) u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R u48 Z2475 48) u64 64),(R (R Z6846 u28 28) u116 116),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3632,Z7808,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3880,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1086,Z5012,Z1086,Z1086⟩,⟨Z1976,Z6020,Z1976,Z1976⟩,⟨(R u120 Z2908 120),Z7044,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4339,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5305,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2177,Z6428,Z2177,Z2177⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7341 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z606,(R Z4749 u76 76),Z606,Z606⟩,⟨(R u1 Z1668 1),(R Z5546 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2325,(R Z6738 u28 28),Z2325,Z2325⟩,⟨Z3441,Z7654,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),(R Z4870 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z5682,Z1834,Z1834⟩,⟨Z2585,Z6880,Z2585,Z2585⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z922 20),Z4929,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1874,(R Z5743 u117 117),Z1874,Z1874⟩,⟨(R Z2661 u116 116),Z6911,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,(R Z4012 u76 76),Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z5223 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2041 48),Z6128,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7119,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4431 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5441 u96 96),Z1388,Z1388⟩,⟨Z2238,Z6524,Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z663 16),(R Z4807 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1735,(R Z5596 u96 96),Z1735,Z1735⟩,⟨(R u126 Z2380 126),Z6797,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,(R Z7732 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z982 20),(R Z4969 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨(R Z2740 u61 61),(R Z6961 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4076,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R Z5243 u96 96) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z6224,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7206,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z488 u76 76),Z4523,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1470 u61 61),Z5473,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2257,Z6600,Z2257,Z2257⟩,⟨Z3351,Z7579,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4829 u76 76) u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1756,(R Z5620 u96 96),Z1756,Z1756⟩,⟨(R Z2449 u112 112),Z6828,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3594,(R (R Z7768 u28 28) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,Z4992,Z1049,Z1049⟩,⟨Z1959,Z5964,Z1959,Z1959⟩,⟨(R u126 Z2816 126),Z7003,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4221,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1254 57),Z5271,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,Z6360,Z2157,Z2157⟩,⟨Z3071,(R Z7263 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u16 Z547 16),(R Z4734 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1574,(R Z5523 u93 93),Z1574,Z1574⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨Z3388,(R Z7625 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R Z4851 u76 76),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨(R u99 Z1808 99),(R Z5659 u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u57 Z2518 57),Z6853,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,Z7837,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3884,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1101,(R Z5017 u117 117),Z1101,Z1101⟩,⟨(R u7 Z1987 7),Z6036,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2920 120),Z7055,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4371 u93 93) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),(R Z5420 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2186 u122 122),(R Z6444 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3193 62),Z7364,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z621,(R Z4772 u76 76),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5553 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2342,Z6745,Z2342,Z2342⟩,⟨Z3447,(R Z7676 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),(R Z4877 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R Z5694 u117 117),Z1838,Z1838⟩,⟨(R (R Z2608 u116 116) u122 122),Z6885,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z4935,Z961,Z961⟩,⟨Z1885,Z5755,Z1885,Z1885⟩,⟨(R u20 Z2675 20),Z6920,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z290,(R Z4032 u76 76),Z290,Z290⟩,⟨(R u7 Z1143 7),(R Z5227 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),Z6160,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2957 121),(R Z7133 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4447 u96 96),Z440,Z440⟩,⟨Z1392,Z5446,Z1392,Z1392⟩,⟨Z2245,(R Z6548 u28 28),Z2245,Z2245⟩,⟨Z3319,(R Z7522 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z685,(R (R Z4814 u76 76) u93 93),Z685,Z685⟩,⟨Z1740,(R Z5602 u96 96),Z1740,Z1740⟩,⟨(R u126 Z2393 126),(R Z6804 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,(R (R Z7739 u28 28) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 Z991 20) u28 28),(R (R Z4975 u93 93) u117 117),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1930,(R Z5858 u117 117),Z1930,Z1930⟩,⟨(R Z2745 u61 61),Z6973,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4100,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5249,Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6244,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7218,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z515,Z4548,Z515,Z515⟩,⟨(R u62 Z1510 62),(R Z5495 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u48 Z2261 48),(R Z6668 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z5627 u96 96),Z1760,Z1760⟩,⟨(R Z2453 u127 127),Z6836,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3610,(R Z7774 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4997,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1965,Z5984,Z1965,Z1965⟩,⟨Z2837,Z7024,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2163,Z6392,Z2163,Z2163⟩,⟨(R (R Z3097 u28 28) u64 64),Z7287,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z553 16),(R Z4739 u76 76),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5532 u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2306,Z6723,Z2306,Z2306⟩,⟨Z3415,(R Z7632 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z811,(R Z4857 u76 76),Z811,Z811⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5667,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u121 Z2547 121),Z6859,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7848 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3973 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,Z5042,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6060,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R Z2927 u116 116) 120),Z7060,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),(R Z5425 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2196,Z6460,Z2196,Z2196⟩,⟨(R u126 Z3198 126),Z7490,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z629,(R Z4776 u76 76),Z629,Z629⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5562 u93 93) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2347,Z6753,Z2347,Z2347⟩,⟨Z3471,(R Z7683 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z864,(R Z4889 u76 76),Z864,Z864⟩,⟨(R u99 Z1846 99),(R Z5703 u117 117),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2613,Z6890,Z2613,Z2613⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z4955,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1895,Z5774,Z1895,Z1895⟩,⟨(R u20 Z2682 20),Z6926,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z294,(R Z4041 u76 76),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5233 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2072 120),Z6184,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2961 121),Z7142,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4455 u96 96) u117 117),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1449,Z5456,Z1449,Z1449⟩,⟨(R u48 Z2249 48),Z6572,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3323,(R Z7537 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4818 u76 76) u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1746,(R Z5608 u96 96),Z1746,Z1746⟩,⟨(R u48 Z2402 48),Z6809,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3572,(R (R Z7746 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R Z4981 u96 96),Z1027,Z1027⟩,⟨Z1937,Z5890,Z1937,Z1937⟩,⟨(R u62 Z2781 62),(R Z6980 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4195,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),Z5258,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2125 121),Z6260,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z7239,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,(R Z4576 u117 117),Z531,Z531⟩,⟨Z1553,(R (R Z5511 u93 93) u96 96),Z1553,Z1553⟩,⟨Z2276,Z6688,Z2276,Z2276⟩,⟨Z3375,(R Z7593 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),(R Z4840 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R (R Z5639 u96 96) u117 117),Z1764,Z1764⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z6840 u28 28),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3616,(R Z7789 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨Z1079,Z5004,Z1079,Z1079⟩,⟨Z1972,Z6000,Z1972,Z1972⟩,⟨(R u120 Z2857 120),(R Z7034 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4319 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1328 90),Z5290,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2169,Z6408,Z2169,Z2169⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7333 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z561,(R Z4743 u76 76),Z561,Z561⟩,⟨(R u16 Z1614 16),(R (R Z5538 u93 93) u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2318 u61 61),Z6731,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3424,(R Z7643 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z828 1),(R Z4863 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1830,Z5674,Z1830,Z1830⟩,⟨Z2576,Z6874,Z2576,Z2576⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5210,Z1118,Z1118⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6092,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2935 57),Z7086,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4391 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,(R Z5431 u96 96),Z1373,Z1373⟩,⟨(R u99 Z2217 99),Z6484,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7497,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4782 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,(R Z5579 u93 93),Z1712,Z1712⟩,⟨(R u62 Z2356 62),Z6760,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R (R Z7695 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u90 Z899 90),(R Z4896 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u99 Z1853 99),(R Z5713 u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2637 u35 35),Z6895,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38651 ok38651)
