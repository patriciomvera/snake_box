import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s27214 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1080980466318344232) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561924366530) (lf 134705745313866) (lf 116561924366530) (lf 116561924366530)) (node (lf 130857723248810) (lf 7674737355146901635140) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 80999653353768227677749252) (lf 94564711235595) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316686594672459788) (lf 954862083760619572) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8707854109071898083468) (lf 7969930263337716285448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2040053)) (node (node (lf 12013756563) (lf 1117004866834595916) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 9150593983432754987092) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1044931880639922198) (lf 119311307415701) (lf 119311307415701)) (lf 3293463)) (node (node (lf 6862900449933387776138) (lf 837755299309240348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575931) (lf 1103475377529241626) (lf 4362575931) (lf 4362575931)) (node (lf 15101321435) (lf 7674638259462424887334) (lf 15101321435) (lf 15101321435)) (lf 3408201))) (node (node (node (lf 1597579) (lf 837755301926486044) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 8264952087519248678956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 7453151213295266594824) (lf 4765294601) (lf 4765294601)) (lf 16175194319)) (node (node (lf 7527046286980976582794) (lf 98965107015732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 7822257256844736544822) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 7453250294686092181516) (lf 14966972619) (lf 14966972619)) (lf 8121147481)) (node (node (lf 117110136283283) (lf 1080987065200279648) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751380) (lf 1103478674856214536) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108004269683425430) (lf 7969930271034297679894) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227943)) (node (node (lf 121506572230797) (lf 819749693805658152) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341815) (lf 1103503965503078436) (lf 4228341815) (lf 4228341815)) (node (lf 15101305049) (lf 7969903258232626429990) (lf 15101305049) (lf 15101305049)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 100064886702120) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 1116987273641754668) (lf 2751782921) (lf 2751782921)) (node (lf 120410416455883) (lf 1044925282630533128) (lf 120410416455883) (lf 120410416455883)) (lf 132507191877809)) (node (node (lf 1433735) (lf 981884783653765174) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 9150593966940080570422) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 7453160227091591118868) (lf 132506252353743) (lf 132506252353743)) (lf 210014103650366)) (node (node (lf 10256632915856606773254) (lf 864776894657396764) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 1103486371706159116) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950553) (lf 7969885237237047148570) (lf 16711950553) (lf 16711950553)) (lf 3211569)) (node (node (lf 12819095707) (lf 1116991671687872552) (lf 12819095707) (lf 12819095707)) (node (lf 4362592305) (lf 1103496269324222506) (lf 4362592305) (lf 4362592305)) (node (lf 1603345245797105700) (lf 7453376411968333201450) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3457381))) (node (node (node (lf 1368199) (lf 136348770959400) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 837768493448773684) (lf 12550791339) (lf 12550791339)) (node (lf 1495239061920055308) (lf 7674701293364533772296) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 13651122103079349665842)) (node (node (lf 14026940557) (lf 1116994971498381370) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 954868680830386240) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 7674737328758622568468) (lf 14698586323) (lf 14698586323)) (lf 3178765)) (node (node (lf 118757323341960) (lf 6862999529118679597084) (lf 118757323341960) (lf 118757323341960)) (node (lf 1405189058732654632) (lf 1103489670777962516) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 999919527894007962) (lf 7453340379872779288612) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473723)) (node (node (lf 1335331) (lf 1116994970222805032) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 134705745215550) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 8781560002974881234992) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 123152013983784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 1103512764549021776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1974509) (lf 1044949475913236548) (lf 1974509) (lf 1974509))) (node (node (lf 95117487743109) (lf 1116987274916986924) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 9150566944242804670516) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 7453151215494289850380) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 29139004465171) (lf 1008922874092453972) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 1117012562409193562) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 7674701301061115166742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 8043618172539877081226) (lf 7822284264148849655836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362575925) (lf 909811794976522266) (lf 4362575925) (lf 4362575925)) (node (lf 14967070927) (lf 7305766428382346068006) (lf 14967070927) (lf 14967070927)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 981870490002604060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 7084369473998944649260) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352517) (lf 7453160220494521352200) (lf 5973352517) (lf 5973352517)) (lf 16040911055)) (node (node (lf 647185) (lf 1116991672695062580) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 7527136373262611120182) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 7231979437793722482700) (lf 16040845519) (lf 16040845519)) (lf 1121531563521933528)) (node (node (lf 12147925125) (lf 131948912345099) (lf 12147925125) (lf 12147925125)) (node (lf 3691405351) (lf 1103492968507588616) (lf 3691405351) (lf 3691405351)) (node (lf 6510288981) (lf 1044926383350136858) (lf 6510288981) (lf 6510288981)) (lf 3408169)) (node (node (lf 990878240020267148) (lf 1008900880973791272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691405471) (lf 1103486373450989606) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 7969930279830390702118) (lf 1859683) (lf 1859683)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 105562444922920) (lf 10000375941) (lf 10000375941)) (node (lf 3288670217) (lf 7527091336166825705524) (lf 3288670217) (lf 3288670217)) (node (lf 14698520779) (lf 7453232278088559411208) (lf 14698520779) (lf 14698520779)) (lf 132506789224625)) (node (node (lf 1695919) (lf 100064887078966) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 9150666024534118629430) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670284) (lf 7453223277486374420500) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3252619)) (node (node (lf 12282224791) (lf 85768618180636) (lf 12282224791) (lf 12282224791)) (node (lf 8120623157) (lf 1103492968776024076) (lf 8120623157) (lf 8120623157)) (node (lf 1558297154224275530) (lf 1044949473094664218) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424565)) (node (node (lf 14966841503) (lf 954863182198259752) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1103490772168654896) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 1044946175633473578) (lf 61029808365607) (lf 61029808365607)) (lf 3424615))) (node (node (node (lf 79174032212100) (lf 819749699509993516) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 7527136372163099492404) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 7453367386077380771848) (lf 112713566560397) (lf 112713566560397)) (lf 2007219)) (node (node (lf 1450129) (lf 981890281211904064) (lf 1450129) (lf 1450129)) (node (lf 1080961229026328720) (lf 9150566950839874437184) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728707) (lf 6051225692985136201750) (lf 1728707) (lf 1728707)) (lf 3162383)) (node (node (lf 32437673615379) (lf 8264952078723155656732) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638576050203) (lf 1103500665894404116) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 7674728330355460833316) (lf 14832853149) (lf 14832853149)) (lf 3211583)) (node (node (lf 11208532131) (lf 1008911876090232872) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1103496271069052996) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 8781623053369664536624) (lf 136355549880550) (lf 136355549880550)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 85770966990876) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 131948912345128) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630151012419) (lf 1103512765488545886) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175177901) (lf 1044949476047454278) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 864790093561856052) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 9150593965840568942644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 6272586616372495335436) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 10182836931262867980292) (lf 1117009265149542484) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187605) (lf 1117024657037197412) (lf 3557187605) (lf 3557187605)) (node (lf 14967054487) (lf 8781505945485701529622) (lf 14967054487) (lf 14967054487)) (lf 3391773)) (node (node (lf 33537050976269) (lf 9150503880653881835548) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 1103473179177041956) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818520) (lf 1044939578295173158) (lf 193520556818520) (lf 193520556818520)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 1116978477548142603) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 7527136367765052981292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1477229061658427460) (lf 7010456377123196321800) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 62129856716849)) (node (node (lf 1187975) (lf 837769595577647158) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 864791190724673590) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 7969876222341210996748) (lf 62128917192783) (lf 62128917192783)) (lf 2007261)) (node (node (lf 117110136348821) (lf 1117019160754192486) (lf 117110136348821) (lf 117110136348821)) (node (lf 7986405415) (lf 134705744773128) (lf 7986405415) (lf 7986405415)) (node (lf 15101272277) (lf 7453277323980437848090) (lf 15101272277) (lf 15101272277)) (lf 3260715)) (node (node (lf 6375596059) (lf 837768490630152232) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 1103496269055787046) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024067) (lf 1071984265803972646) (lf 6913024067) (lf 6913024067)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 123154362794024) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 819754094939258932) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 7453250292487068925960) (lf 1679437) (lf 1679437)) (lf 1085498367650955440)) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191848) (lf 864793389747929146) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080987069898670224) (lf 7453250299084138692628) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3416479)) (node (node (lf 10134659209) (lf 6715389547731715719196) (lf 10134659209) (lf 10134659209)) (node (lf 4362510377) (lf 999876090942701580) (lf 4362510377) (lf 4362510377)) (node (lf 122610379350171) (lf 7674593222366639472676) (lf 122610379350171) (lf 122610379350171)) (lf 3178809)) (node (node (lf 1286289) (lf 1080963973643681832) (lf 1286289) (lf 1286289)) (node (lf 5570617411) (lf 1103500667773452336) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 1044939578966261808) (lf 128108608643239) (lf 128108608643239)) (lf 3342703))) (node (node (node (lf 352267) (lf 918828887084204043) (lf 352267) (lf 352267)) (node (lf 33538124898317) (lf 864790091213045812) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301325) (lf 7674737322161552801800) (lf 121510062301325) (lf 121510062301325)) (lf 1859795)) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 9150620994035402981440) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1044925283570057238) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 85232590957988797898440714) (lf 9150395794262824747036) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11584834534455803985946) (lf 1103486372377247766) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832804045) (lf 8191264186018032074788) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 11476983971) (lf 954875276826345512) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 1103512763743715396) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355549880550) (lf 7453376422963449479230) (lf 136355549880550) (lf 136355549880550)) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 810733703893778460) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 6715425585324827770924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503843527) (lf 7969624018563054534664) (lf 15503843527) (lf 15503843527)) (node (lf 7584211023) (lf 1044957173300052048) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552966797) (lf 954862086377865268) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 9150620987438333214772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 1044925282898968588) (lf 14027448519) (lf 14027448519)) (lf 2023655)) (node (node (lf 10537312403) (lf 1117012562409111563) (lf 10537312403) (lf 10537312403)) (node (lf 33538661720085) (lf 1103466580228128776) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966907031) (lf 7453376400973216923670) (lf 14966907031) (lf 14966907031)) (lf 3195173)) (node (node (lf 1279055281468375052) (lf 1116978477548732444) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362592315) (lf 909817292534661156) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 7969876236634862157862) (lf 15101321437) (lf 15101321437)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 98959536488459) (lf 4630618117) (lf 4630618117)) (node (lf 2751782949) (lf 8265096202707324796972) (lf 2751782949) (lf 2751782949)) (node (lf 99739700883462732043010058) (lf 6493992579054663139336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 202317723467824)) (node (node (lf 1302667) (lf 918834388870463542) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 9150503894947532996662) (lf 11745452199) (lf 11745452199)) (node (lf 7584096337) (lf 8191264172823892541452) (lf 7584096337) (lf 7584096337)) (lf 7449862207)) (node (node (lf 1252017190627065862) (lf 774704900767809564) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 855784546461073558) (lf 1103473177566429196) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843417) (lf 7969849208440028119066) (lf 1843417) (lf 1843417)) (lf 3457325)) (node (node (lf 1302679) (lf 981883680853491752) (lf 1302679) (lf 1302679)) (node (lf 864796144299262110) (lf 1103478677137915946) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859779) (lf 7453340383171314171946) (lf 1859779) (lf 1859779)) (lf 3514795))) (node (node (node (lf 319495) (lf 131950724382760) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 7084387492795500675124) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 7969786148149640167432) (lf 44535388872717) (lf 44535388872717)) (lf 974899)) (node (node (lf 5436219409) (lf 954865384912748602) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 1116994970223149114) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 7305793440084505690132) (lf 5704933443) (lf 5704933443)) (lf 3211529)) (node (node (lf 14563860617) (lf 7822194192156302082076) (lf 14563860617) (lf 14563860617)) (node (lf 1405158271735988264) (lf 1103472078591655956) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 999920078253867210) (lf 1044928583044513828) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309881)) (node (node (lf 1581201) (lf 954865381221548072) (lf 1581201) (lf 1581201)) (node (lf 13624713411) (lf 909831586185822270) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1044943977012838448) (lf 127008828350631) (lf 127008828350631)) (lf 3457393))) (node (node (node (lf 1400971) (lf 981879282806915083) (lf 1400971) (lf 1400971)) (node (lf 11068316686594672508964) (lf 8265060178308352278580) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8117504253868195217548) (lf 7969903241739952013320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 991349)) (node (node (lf 10403094675) (lf 954875280517398604) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 1117004865827799116) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623812) (lf 8191102048734865047574) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162391)) (node (node (lf 102814874558611) (lf 9150404801462079504412) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454634) (lf 1103496267982045206) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 7453250308979743342630) (lf 1826911) (lf 1826911)) (lf 3457347)) (node (node (lf 15235113123) (lf 1117004865827602472) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 1103512763877933126) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040878283) (lf 8191264200311683235902) (lf 16040878283) (lf 16040878283)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 1117009263874179112) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 1103500669920936016) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857723052202) (lf 7969885260326791331908) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 81000833945388945089052676) (lf 94567328940076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8486457135990288580660) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1044949471886704648) (lf 1695823) (lf 1695823)) (lf 2007253)) (node (node (lf 14161240211) (lf 1117004865827602443) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1117009263874310228) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 7231979443291280621590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326231)) (node (node (lf 8043492070650799079562) (lf 8855274910680699322396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124085) (lf 855768599447978010) (lf 4094124085) (lf 4094124085)) (node (lf 123710025195727) (lf 7969786164642314584102) (lf 123710025195727) (lf 123710025195727)) (lf 3424585))) (node (node (node (lf 1335443) (lf 864776899690758172) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 810742497637990444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352519) (lf 7674512142180183867400) (lf 5973352519) (lf 5973352519)) (lf 16175194287)) (node (node (lf 139275) (lf 98962757812235) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 8264979114614571089974) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1044928581433901068) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583256)) (node (node (lf 10537312389) (lf 1117015861950873696) (lf 10537312389) (lf 10537312389)) (node (lf 1098977826827436180) (lf 1103486371437723656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568620961942) (lf 7453223280784909303834) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3260711)) (node (node (lf 10537312397) (lf 837764092583575592) (lf 10537312397) (lf 10537312397)) (node (lf 96111964126363120197550110) (lf 134705745002532) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305041) (lf 8191264187117543702566) (lf 15101305041) (lf 15101305041)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 102263909990440) (lf 10000343173) (lf 10000343173)) (node (lf 3288670245) (lf 9150666019036560490540) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 6494001586253917896712) (lf 13893214411) (lf 13893214411)) (lf 132507057856721)) (node (node (lf 1695879) (lf 1008906381149601846) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1035927976699265078) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 7010456383720266088468) (lf 132506252353741) (lf 132506252353741)) (lf 3162371)) (node (node (lf 10671546515) (lf 918820090991149084) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1103489670241091596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 7674755346455666966554) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 14966579355) (lf 837769590141796392) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047702576) (lf 1103512761998884906) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13134604253569890156580) (lf 7674755355251759988778) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506533))) (node (node (node (lf 1630343) (lf 810742494416699403) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 8486340042399976734772) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 7969849198544423469064) (lf 114912724082885) (lf 114912724082885)) (lf 2023669)) (node (node (lf 1187977) (lf 918839886428602432) (lf 1187977) (lf 1187977)) (node (lf 132504104607889) (lf 8486457142587358347328) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916739) (lf 7674755343157132083220) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 1269787) (lf 7084360458003596869660) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1103490770289606676) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 7969849213937586257956) (lf 15101305051) (lf 15101305051)) (lf 3506491)) (node (node (lf 2617548835) (lf 918839882200645672) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1103512763341062206) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 1044949474571059248) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1035951066443415592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 116561924366468) (lf 134705745428568) (lf 116561924366468) (lf 116561924366468)) (node (lf 1941709) (lf 1044953873959813188) (lf 1941709) (lf 1941709))) (node (node (lf 112709673787525) (lf 819754097288069172) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577765) (lf 1008905279289163828) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 5682272791614206427148) (lf 7449747535) (lf 7449747535)) (lf 8121147447)) (node (node (lf 29139004465157) (lf 1117009263874179079) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824099) (lf 1117015860944076896) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 7969849206241004863510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277083)) (node (node (lf 1286173) (lf 864776897073512476) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 1103492969715548186) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926708908190) (lf 7453340380972290916390) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293515))) (node (node (node (lf 1089541) (lf 1008892087766876188) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 9150404810258172526636) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436383241) (lf 7969669054559328321544) (lf 5436383241) (lf 5436383241)) (lf 16040911023)) (node (node (lf 647199) (lf 1116991671687872523) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 7822284278442500816950) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 7453340366678639755276) (lf 1712209) (lf 1712209)) (lf 136905574121688)) (node (node (lf 14295408773) (lf 136348502524004) (lf 14295408773) (lf 14295408773)) (node (lf 4228309031) (lf 1103496267042521096) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769429) (lf 7010528444612839030810) (lf 66526963769429) (lf 66526963769429)) (lf 3162411)) (node (node (lf 1302559) (lf 94564711235624) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 1103489671985922086) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 1044949473899970598) (lf 6913040483) (lf 6913040483)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 116557292929064) (lf 11074117765) (lf 11074117765)) (node (lf 10920688686960707141640) (lf 7822239241346715402292) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14698537163) (lf 7674593206973476683784) (lf 14698537163) (lf 14698537163)) (lf 1085498367919587536)) (node (node (lf 7600842271574581133446) (lf 1035927979182309430) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 7527136375461634375738) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322190992) (lf 7453232284685629177876) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293443)) (node (node (lf 1302679) (lf 1080949679992406044) (lf 1302679) (lf 1302679)) (node (lf 4362526761) (lf 936825696159399948) (lf 4362526761) (lf 4362526761)) (node (lf 1558297154224275482) (lf 8781623041275036631066) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506485)) (node (node (lf 1302685) (lf 981884780365135912) (lf 1302685) (lf 1302685)) (node (lf 4765294659) (lf 909823889604427824) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 8781559999676346351658) (lf 61029808136231) (lf 61029808136231)) (lf 3162479))) (node (node (node (lf 1138699) (lf 837764092583575563) (lf 1138699) (lf 1138699)) (node (lf 33538393350187) (lf 7822284277342989189172) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793849485) (lf 7674728314962298044424) (lf 121509793849485) (lf 121509793849485)) (lf 2023651)) (node (node (lf 1712273) (lf 105562176782400) (lf 1712273) (lf 1712273)) (node (lf 8855301943827497320592) (lf 1008911876358930496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 6125012669280108625942) (lf 1728659) (lf 1728659)) (lf 3211535)) (node (node (lf 50031738740763) (lf 810733701544968220) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 134705744871444) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 7453376408669798318116) (lf 15101305045) (lf 15101305045)) (lf 3244351)) (node (node (lf 11476967587) (lf 105559827677224) (lf 11476967587) (lf 11476967587)) (node (lf 5704818755) (lf 1103500669115629636) (lf 5704818755) (lf 5704818755)) (node (lf 136355549880550) (lf 7453367415764194721854) (lf 136355549880550) (lf 136355549880550)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 85771235426332) (lf 1335429) (lf 1335429)) (node (lf 98967590576290) (lf 136347495727144) (lf 98967590576290) (lf 98967590576290)) (node (lf 12027736546106338197510) (lf 134706148212846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906480301) (lf 1044953874094030918) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 864790093830291508) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 1035926877187637300) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 7010456379322219577356) (lf 7449731143) (lf 7449731143)) (lf 16712130791)) (node (node (lf 10182981046450943836164) (lf 1008926172627337306) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094074917) (lf 1103458883646619656) (lf 4094074917) (lf 4094074917)) (node (lf 16577667271) (lf 7453367393773962166294) (lf 16577667271) (lf 16577667271)) (lf 3490077)) (node (node (lf 1279055281468424212) (lf 8486457122796149047324) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094009373) (lf 1103478676735262756) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818512) (lf 7305793449980110340134) (lf 193520556818512) (lf 193520556818512)) (lf 3440973))) (node (node (node (lf 4630585349) (lf 1116978478823964700) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 7822284272944942678060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477224662940811272) (lf 7453178234893030866952) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 202317723713616)) (node (node (lf 1302673) (lf 864791193073483830) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 8486367065097252634678) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 1044942875085275148) (lf 6510223437) (lf 6510223437)) (lf 1941725)) (node (node (lf 7822230220957683957892) (lf 1117024658043895920) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 1103512759717183496) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 7969786158045244817434) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 4228112407) (lf 864790088797028392) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 1103500667102363686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892579) (lf 7453277332776530870314) (lf 1892579) (lf 1892579)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 123154631229480) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702001000833034) (lf 8486322028001467220020) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388921925) (lf 7231916385199915925512) (lf 44535388921925) (lf 44535388921925)) (lf 1085497268139327664)) (node (node (lf 5435957261) (lf 1116992771199516683) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 9150449853951027707962) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898653840) (lf 7453277320681902964756) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3482023)) (node (node (lf 14563860629) (lf 6862963500321660567580) (lf 14563860629) (lf 14563860629)) (node (lf 8120705077) (lf 1103503963892465676) (lf 8120705077) (lf 8120705077)) (node (lf 121510733373595) (lf 7969741127546529169444) (lf 121510733373595) (lf 121510733373595)) (lf 3211577)) (node (node (lf 1581213) (lf 1116992771199516712) (lf 1581213) (lf 1581213)) (node (lf 6644359235) (lf 1103503966308384816) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 7453367408067613327408) (lf 131407277777095) (lf 131407277777095)) (lf 3375473))) (node (node (node (lf 614411) (lf 918828891312324652) (lf 614411) (lf 614411)) (node (lf 33538393350181) (lf 8486367063997741006900) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 7969885227341442498568) (lf 130306155323533) (lf 130306155323533)) (lf 1859763)) (node (node (lf 1812111379) (lf 1116998269764829248) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 9150666030031676768320) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 7010510428015306260502) (lf 48933972369477) (lf 48933972369477)) (lf 3178773)) (node (node (lf 85232590957989897410068490) (lf 6863008536317934354460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584825526706189451290) (lf 1103489670912180246) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832803997) (lf 1044946175230820388) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 12013854883) (lf 1008918473160097832) (lf 12013854883) (lf 12013854883)) (node (lf 5704884293) (lf 1103496271203270726) (lf 5704884293) (lf 5704884293)) (node (lf 16644964585) (lf 7674737351848366751806) (lf 16644964585) (lf 16644964585)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 810733704162213916) (lf 1597575) (lf 1597575)) (node (lf 98967590576260) (lf 6862999537914772619308) (lf 98967590576260) (lf 98967590576260)) (node (lf 1035941177349128326) (lf 6124985639985762959368) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584210991)) (node (node (lf 6346382602072256233604) (lf 981883684142137396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9150666023434607001652) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 7453232280287582666764) (lf 14966989007) (lf 14966989007)) (lf 16577781943)) (node (node (lf 12147925139) (lf 1117012563684425818) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 1103472077786349576) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568621060294) (lf 7674755344256643710998) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3227941)) (node (node (lf 10537361557) (lf 9150620974244193681436) (lf 10537361557) (lf 10537361557)) (node (lf 4362592311) (lf 1103492970386636836) (lf 4362592311) (lf 4362592311)) (node (lf 123710025179345) (lf 1044942876830105638) (lf 123710025179345) (lf 123710025179345)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 98965375057960) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 9150539918246993887276) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 7453223270889304653832) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 132507192107241)) (node (node (lf 1433739) (lf 954863185621057590) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 8265096208204882935862) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192721) (lf 1044946173620207628) (lf 62128917192721) (lf 62128917192721)) (lf 210014640652382)) (node (node (lf 1252030385236402194) (lf 810733698323644444) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1107989974220161190) (lf 1103475376589717516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040025) (lf 1044939577489866778) (lf 2040025) (lf 2040025)) (lf 3506477)) (node (node (lf 1564831) (lf 1008905279020367912) (lf 1564831) (lf 1564831)) (node (lf 864796144030826654) (lf 1103486373719425066) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859747) (lf 7969849217236121141290) (lf 1859747) (lf 1859747)) (lf 3375461))) (node (node (node (lf 581639) (lf 136347495235591) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 7527109350565335220276) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 1044931879700398088) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 811091)) (node (node (lf 9731940489) (lf 102263910334522) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 918839883811356736) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933395) (lf 7453367392674450538516) (lf 5704933395) (lf 5704933395)) (lf 3227913)) (node (node (lf 1220745) (lf 774704904525938716) (lf 1220745) (lf 1220745)) (node (lf 1405189058732671028) (lf 1103475377126588436) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 999920078253867162) (lf 7453277329477995986980) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359035)) (node (node (lf 1843345) (lf 1008908577555300392) (lf 1843345) (lf 1843345)) (node (lf 14161584323) (lf 1103492972131467326) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 7674755358550294872112) (lf 131407143297191) (lf 131407143297191)) (lf 3482023))) (node (node (node (lf 1663115) (lf 981879286095626284) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 918833286741590068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707800064226900869260) (lf 8191264170624869285896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958565)) (node (node (lf 14161191059) (lf 981896878281670732) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 9150666036628746534988) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1044926383081701398) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211543)) (node (node (lf 120409073885339) (lf 7084387479601361141788) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454618) (lf 1103500666028621846) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510338139) (lf 1044928583178731558) (lf 6510338139) (lf 6510338139)) (lf 3211591)) (node (node (lf 8338730055520019054755) (lf 981901273039798312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128261) (lf 1103496271471706186) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040878251) (lf 8781560010671462629438) (lf 16040878251) (lf 16040878251)) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 1008926169741606952) (lf 55528894341157) (lf 55528894341157)) (node (lf 112163408068740) (lf 1103503968455868496) (lf 112163408068740) (lf 112163408068740)) (node (lf 129757540335786) (lf 1044943978355015748) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 81000834017446539126980612) (lf 1080958476085461003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 8855392017465150701620) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1044953869933281288) (lf 5436465227) (lf 5436465227)) (lf 2007221)) (node (node (lf 7748434236364146507923) (lf 1117004867103031372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 9150621005030519259220) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406036) (lf 7305766419586253045782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162395)) (node (node (lf 8043618172539944263818) (lf 9150422815860589019164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124077) (lf 1103486372645683226) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195679) (lf 1044931881713664038) (lf 123710025195679) (lf 123710025195679)) (lf 3162443))) (node (node (node (lf 1597587) (lf 918820095219302428) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 9150395803058917769260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436399625) (lf 6051207670890045292552) (lf 5436399625) (lf 5436399625)) (lf 132507192058063)) (node (node (lf 253969) (lf 98965375451188) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 837769592960401462) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 7453277316283856453644) (lf 14966972615) (lf 14966972615)) (lf 136905708437736)) (node (node (lf 12147990677) (lf 1117015860944044043) (lf 12147990677) (lf 12147990677)) (node (lf 134152566636692) (lf 1103489669972656136) (lf 134152566636692) (lf 134152566636692)) (node (lf 1108007568218308758) (lf 7453232287984164061210) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3309863)) (node (node (lf 14832345229) (lf 864785690750451752) (lf 14832345229) (lf 14832345229)) (node (lf 106115691405495) (lf 1103512761596231716) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272273) (lf 1044946175365038118) (lf 15101272273) (lf 15101272273)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 105562176487464) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 6863008549512073887796) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 7010510420318724866056) (lf 120410282221763) (lf 120410282221763)) (lf 132507057856689)) (node (node (lf 1433759) (lf 1008906381418037302) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1116992771199893558) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 7453178241490100633620) (lf 123709085556881) (lf 123709085556881)) (lf 3195139)) (node (node (lf 12282159251) (lf 954848888546983964) (lf 12282159251) (lf 12282159251)) (node (lf 4362526773) (lf 1103490769752735756) (lf 4362526773) (lf 4362526773)) (node (lf 52232909840411) (lf 7969903251635556663322) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 12819095703) (lf 864791188308672552) (lf 12819095703) (lf 12819095703)) (node (lf 12953575601) (lf 855780694075883568) (lf 12953575601) (lf 12953575601)) (node (lf 1603345245796859940) (lf 7969903260431649685546) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3539301))) (node (node (node (lf 1122313) (lf 810742500255236140) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 8855274923874838855732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301387) (lf 1044939576281907208) (lf 121510062301387) (lf 121510062301387)) (lf 2007267)) (node (node (lf 11879456905) (lf 954868683179196480) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 8855392024062220468288) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 7969903248337021779988) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 32437673631771) (lf 7527082315773431414812) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638710399003) (lf 1103492969312894996) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853205) (lf 1044939578160955428) (lf 14832853205) (lf 14832853205)) (lf 3522875)) (node (node (lf 2885984291) (lf 954868679756480552) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1103490773510832196) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 8191327243009885143088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 1080987063388209192) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1103512765085892696) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 8781623064364780814404) (lf 1941677) (lf 1941677))) (node (node (lf 95118293082253) (lf 819754097556504628) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 8486511179185817124916) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 7453160222693544607756) (lf 5302214727) (lf 5302214727)) (lf 974951)) (node (node (lf 46731190509573) (lf 1117009264881107028) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824083) (lf 9150666047623862812768) (lf 12550824083) (lf 12550824083)) (node (lf 14564352199) (lf 8191210135125922136086) (lf 14564352199) (lf 14564352199)) (lf 3293467)) (node (node (lf 15944730714125) (lf 8486367050803601473564) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575901) (lf 1103500666297057306) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 7969849215037097885734) (lf 1843297) (lf 1843297)) (lf 3342667))) (node (node (node (lf 872488965) (lf 85771235917852) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 7084387488397454164012) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973254153) (lf 1044917586049024008) (lf 5973254153) (lf 5973254153)) (lf 1080995317645164718)) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8043645207327418089526) (lf 7449468967) (lf 7449468967)) (node (lf 5436465229) (lf 7969849200743446724620) (lf 5436465229) (lf 5436465229)) (lf 25502318652)) (node (node (lf 14295670933) (lf 136347495727115) (lf 14295670933) (lf 14295670933)) (node (lf 4228309015) (lf 1103500665089097736) (lf 4228309015) (lf 4228309015)) (node (lf 8120901717) (lf 7453250302382673575962) (lf 8120901717) (lf 8120901717)) (lf 3195179)) (node (node (lf 2080595991) (lf 1116987273641295912) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 1103490771497566246) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806339) (lf 1044953871946547238) (lf 6778806339) (lf 6778806339)) (lf 3162463))) (node (node (node (lf 13221601413) (lf 116557561364520) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 7969741112153366380552) (lf 14698504387) (lf 14698504387)) (lf 1085498367919587504)) (node (node (lf 1187857) (lf 1080963975456096310) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 7822284280641524072506) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080978823360118928) (lf 7969741118750436147220) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3318163)) (node (node (lf 1499287) (lf 1116978477548240924) (lf 1499287) (lf 1499287)) (node (lf 8120705079) (lf 1103496267310956556) (lf 8120705079) (lf 8120705079)) (node (lf 1558297154224209946) (lf 6494001601647080685604) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522869)) (node (node (lf 1581215) (lf 1008906378532012072) (lf 1581215) (lf 1581215)) (node (lf 5033730115) (lf 1103492971191943216) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 7453340386469849055280) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391))) (node (node (node (lf 106507) (lf 837764098019508268) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8043645206227906461748) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 7969876220142187741192) (lf 130306155323589) (lf 130306155323589)) (lf 2023635)) (node (node (lf 14027202705) (lf 105559827677195) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880016) (lf 9150593972437638709312) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698569923) (lf 7453178242589612261398) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 8486313007608072929308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834534455804051498) (lf 1103473178237517846) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305037) (lf 7674755351953225105444) (lf 15101305037) (lf 15101305037)) (lf 3277119)) (node (node (lf 12013838499) (lf 1080969471201902632) (lf 12013838499) (lf 12013838499)) (node (lf 6778560579) (lf 1103503967650562116) (lf 6778560579) (lf 6778560579)) (node (lf 16108036326) (lf 7969876249829001691198) (lf 16108036326) (lf 16108036326)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 774704900767711243) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 1117019159478976552) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893165251) (lf 6124949611188743929864) (lf 13893165251) (lf 13893165251)) (node (lf 1957999) (lf 1044949476315889738) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 918833285130780683) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 1080962874132430900) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 7453178237092054122508) (lf 7449862223) (lf 7449862223)) (lf 2040055)) (node (node (lf 10182981059645083369476) (lf 119856096378970) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074901) (lf 1103463281693196296) (lf 4094074901) (lf 4094074901)) (node (lf 14564253847) (lf 7674728322658879438870) (lf 14564253847) (lf 14564253847)) (lf 3522845)) (node (node (lf 1279055281468424204) (lf 9150539909450900865052) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564735) (lf 1103489671851704356) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 7453367402570055188518) (lf 193520556769360) (lf 193520556769360)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 94567328481320) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 9150449846254446313516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477229061658411016) (lf 7969687068957837836296) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 202317723713584)) (node (node (lf 1433745) (lf 864791188308672523) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 8855301946572114755638) (lf 12819243183) (lf 12819243183)) (node (lf 7583965261) (lf 7453376395475658784780) (lf 7583965261) (lf 7583965261)) (lf 16376496348)) (node (node (lf 1237015) (lf 1117024657037197323) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 1103466580496564236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777877) (lf 7305766421785276301338) (lf 1777877) (lf 1777877)) (lf 3375405)) (node (node (lf 6375596055) (lf 918833285130780712) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327662) (lf 127554489851942) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007363) (lf 7969786166841337839658) (lf 15504007363) (lf 15504007363)) (lf 3473761))) (node (node (node (lf 73735) (lf 9060515880) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 8855256909476329340980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 7453277314084833198088) (lf 44535388921869) (lf 44535388921869)) (lf 974947)) (node (node (lf 3288473609) (lf 1116992772475125814) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 9150503897146556252218) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728595) (lf 7453340371076686266388) (lf 1728595) (lf 1728595)) (lf 3383707)) (node (node (lf 1237129) (lf 7084324429206577840156) (lf 1237129) (lf 1237129)) (node (lf 8120606761) (lf 134705744805900) (lf 8120606761) (lf 8120606761)) (node (lf 122610245066907) (lf 1044926384021225508) (lf 122610245066907) (lf 122610245066907)) (lf 3227961)) (node (node (lf 1843357) (lf 864793387331960872) (lf 1843357) (lf 1843357)) (node (lf 97322144410151951708749891) (lf 134705745100848) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777063) (lf 7969876242132420296752) (lf 131407277777063) (lf 131407277777063)) (lf 3408241))) (node (node (node (lf 1155211) (lf 954857684640038923) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 8855301945472603127860) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1044943974328483848) (lf 130305886822541) (lf 130305886822541)) (lf 1728691)) (node (node (lf 1812127763) (lf 1116998268757737483) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 9150539935839179931724) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 7453232285785140805654) (lf 46734814781461) (lf 46734814781461)) (lf 3195157)) (node (node (lf 102815008792731) (lf 7084369465202851627036) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 1103490770423824406) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 8781559996377811468324) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 15235080355) (lf 112156897542184) (lf 15235080355) (lf 15235080355)) (node (lf 6778626117) (lf 1103500669249847366) (lf 6778626117) (lf 6778626117)) (node (lf 16040960227) (lf 7969885257028256448574) (lf 16040960227) (lf 16040960227)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 819740903148535836) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 7084360466799689891884) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436399685) (lf 7231790284410349322248) (lf 5436399685) (lf 5436399685)) (lf 13503521126143398363182)) (node (node (lf 7526974222789667537028) (lf 1008905281637974068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 7084387493895012302902) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 7969741114352389636108) (lf 16040730831) (lf 16040730831)) (lf 2023607)) (node (node (lf 14295408787) (lf 123152013983755) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 1103473177297993736) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917878626533526) (lf 7969903249436533407766) (lf 999917878626533526) (lf 999917878626533526)) (lf 3162407)) (node (node (lf 10537361549) (lf 9150666010240467468316) (lf 10537361549) (lf 10537361549)) (node (lf 34638576148527) (lf 1103496268921569316) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321433) (lf 7453376409769309945894) (lf 15101321433) (lf 15101321433)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 100064618266664) (lf 4630683653) (lf 4630683653)) (node (lf 3288670247) (lf 1008900881242652716) (lf 3288670247) (lf 3288670247)) (node (lf 12175256455500821782538) (lf 7674584199774221926408) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 132507192074449)) (node (node (lf 1695883) (lf 954863185889493046) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 9150539923744552026166) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 8781559983183671934988) (lf 123709085573325) (lf 123709085573325)) (lf 210014640652350)) (node (node (lf 1252030384766599174) (lf 819740897712603164) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1107989974220161174) (lf 1103478675124649996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 7453367395972985421850) (lf 15101272277) (lf 15101272277)) (lf 3522861)) (node (node (lf 1826975) (lf 98962757812264) (lf 1826975) (lf 1826975)) (node (lf 860289795624386718) (lf 909820591069544490) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 55531981545509) (lf 7453367404769078444074) (lf 55531981545509) (lf 55531981545509)) (lf 3391845))) (node (node (node (lf 1122439) (lf 136348502523944) (lf 1122439) (lf 1122439)) (node (lf 11611234467) (lf 7822257255745224917044) (lf 11611234467) (lf 11611234467)) (node (lf 1495239061920104460) (lf 7305766411889671651336) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 811059)) (node (node (lf 1187981) (lf 1116994971229945914) (lf 1187981) (lf 1187981)) (node (lf 106114751766673) (lf 9150503900445091135552) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 7674728321559367811092) (lf 6107586627) (lf 6107586627)) (lf 3260681)) (node (node (lf 1777813) (lf 9150359765465805717532) (lf 1777813) (lf 1777813)) (node (lf 1405189058061565992) (lf 1103478675661520916) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 999920078253801626) (lf 7969786163542802956324) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391803)) (node (node (lf 1843393) (lf 102261292744744) (lf 1843393) (lf 1843393)) (node (lf 15235326147) (lf 1103496270666399806) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 7969903263730184568880) (lf 135805189808295) (lf 135805189808295)) (lf 3506545))) (node (node (node (lf 1155085) (lf 1008900880973791243) (lf 1155085) (lf 1155085)) (node (lf 11068316686594672508940) (lf 9150503893848021368884) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8707854109071898132620) (lf 1044946173351772168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958549)) (node (node (lf 10403111059) (lf 1008918476045942860) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 9150566961834990714964) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 7453250300183650320406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227927)) (node (node (lf 120409073901723) (lf 7527109337371195686940) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155389082) (lf 134705744887830) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510338127) (lf 7231916401692590342182) (lf 6510338127) (lf 6510338127)) (lf 3227975)) (node (node (lf 1351717) (lf 1008922871206674472) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1103500669518282826) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040681643) (lf 7969930293024530235454) (lf 16040681643) (lf 16040681643)) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 1117012562409111592) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561454579844) (lf 134705745363024) (lf 116561454579844) (lf 116561454579844)) (node (lf 130857051963562) (lf 7969930296323065118788) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81000834017453136196747268) (lf 1116987273641295883) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 9150539922645040398388) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 8781623031379431981064) (lf 5436465223) (lf 5436465223)) (lf 991351)) (node (node (lf 1220629) (lf 981901276328181844) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 9150666041026793046100) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 7453340372176197894166) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195163)) (node (node (lf 8043618171440365453450) (lf 7527136358968959959068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 1103489671180615706) (lf 4094124061) (lf 4094124061)) (node (lf 15101321423) (lf 7231979452087373643814) (lf 15101321423) (lf 15101321423)) (lf 3195211))) (node (node (node (lf 1597603) (lf 954848892238331932) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 6863008545114027376684) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973270537) (lf 7010438362724686807048) (lf 5973270537) (lf 5973270537)) (lf 132507192058031)) (node (node (lf 385041) (lf 1080962874132037643) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 9150422830154240180278) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1044931879968833548) (lf 16040714439) (lf 16040714439)) (lf 136905708437720)) (node (node (lf 14295474325) (lf 1117015862219309152) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 1103490769484300296) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7969741122048971030554) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 121506572181645) (lf 954857684640038952) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691405487) (lf 1103478676869480486) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976714764496) (lf 8781559997477323096102) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 105557411561483) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 7084369478396991160372) (lf 2751766537) (lf 2751766537)) (node (lf 13758980291) (lf 7231871349203642138632) (lf 13758980291) (lf 13758980291)) (lf 132507057660081)) (node (node (lf 1695903) (lf 100062269456395) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 9150620988537844842550) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 7969687075554907602964) (lf 132505178579089) (lf 132505178579089)) (lf 3227907)) (node (node (lf 1237139) (lf 1008892084880736284) (lf 1237139) (lf 1237139)) (node (lf 3691421737) (lf 909804098395127820) (lf 3691421737) (lf 3691421737)) (node (lf 50033349713947) (lf 1044946174559731738) (lf 50033349713947) (lf 50033349713947)) (lf 3375413)) (node (node (lf 14966579351) (lf 918834384642424872) (lf 14966579351) (lf 14966579351)) (node (lf 12953567408) (lf 1103489672657010736) (lf 12953567408) (lf 12953567408)) (node (lf 1892455) (lf 8191264189316566958122) (lf 1892455) (lf 1892455)) (lf 3359079))) (node (node (node (lf 9740061023700435124228) (lf 819749693805658123) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 9150422829054728552500) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 7305793433487435923464) (lf 114912724082829) (lf 114912724082829)) (lf 2007251)) (node (node (lf 14026940553) (lf 954868683447631936) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564880044) (lf 9150539929242110165056) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794259) (lf 1044949472692011028) (lf 1794259) (lf 1794259)) (lf 3293453)) (node (node (lf 50031738724379) (lf 7822230220953321111580) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 1103496267847827476) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853197) (lf 7453367401470543560740) (lf 14832853197) (lf 14832853197)) (lf 3162431)) (node (node (lf 2886000675) (lf 981890277923356712) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1103492972534120516) (lf 15235375299) (lf 15235375299)) (node (lf 136905372803303) (lf 1044953872617635888) (lf 136905372803303) (lf 136905372803303)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 1117015860944044072) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912860231) (lf 134705745477726) (lf 6912860231) (lf 6912860231)) (node (lf 16175177933) (lf 7969930297422576746566) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 837768496066019380) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 8855446060660679245876) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 6125012663782550487052) (lf 6375989323) (lf 6375989323)) (lf 974903)) (node (node (lf 46732801187861) (lf 1117009263874179083) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1117019159478976612) (lf 1482805) (lf 1482805)) (node (lf 14967054535) (lf 1044939577221431318) (lf 14967054535) (lf 14967054535)) (lf 3375389)) (node (node (lf 33537051025429) (lf 9150449837458353291292) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074925) (lf 134705744920602) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315920) (lf 8191210143922015158310) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375437))) (node (node (node (lf 1409359877) (lf 1116978478555529244) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 9150422824656682041388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352457) (lf 6125012661583527231496) (lf 5973352457) (lf 5973352457)) (lf 1974385)) (node (node (lf 1187979) (lf 837769595309211702) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 8265006136212335362102) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434573) (lf 7453367388276404027404) (lf 62127843434573) (lf 62127843434573)) (lf 2007277)) (node (node (lf 99516339626117) (lf 136348770959460) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691307031) (lf 1103503963624030216) (lf 3691307031) (lf 3691307031)) (node (lf 8120967257) (lf 7969759136447480545306) (lf 8120967257) (lf 8120967257)) (lf 3244331)) (node (node (lf 4228112411) (lf 819754091852234792) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 1103492970520854566) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806307) (lf 8781623047872106397734) (lf 6778806307) (lf 6778806307)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 119855827861544) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 8264961099116549947444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 1044926382142177288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1085498367919390896)) (node (node (lf 1140957193) (lf 1116992771199516679) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 8265006138411358617658) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8855446076609906966672) (lf 1044926382947483668) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3326211)) (node (node (lf 1237141) (lf 6641602571436743295004) (lf 1237141) (lf 1237141)) (node (lf 8120623145) (lf 1103500665357533196) (lf 8120623145) (lf 8120623145)) (node (lf 1558295504352788506) (lf 7453232293481722200100) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424567)) (node (node (lf 1843359) (lf 100062269456424) (lf 1843359) (lf 1843359)) (node (lf 5033746499) (lf 1103496269726875696) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 7969849220534656024624) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8265006135112823734324) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1044942874816839688) (lf 114912724033677) (lf 114912724033677)) (lf 2023603)) (node (node (lf 1204243) (lf 105562445217856) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 1116998268758032448) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698569875) (lf 7453223278585886048278) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 8855247889082935050268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584834534455804051482) (lf 1103478675795738646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101304989) (lf 7969903257133114802212) (lf 15101304989) (lf 15101304989)) (lf 3309887)) (node (node (lf 15235063971) (lf 1116998268757737512) (lf 15235063971) (lf 15235063971)) (node (lf 46734412128323) (lf 134705745264708) (lf 46734412128323) (lf 46734412128323)) (node (lf 16644907238) (lf 1044942878440718398) (lf 16644907238) (lf 16644907238)) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 774704907143184412) (lf 1204359) (lf 1204359)) (node (lf 98967120789636) (lf 1117024657037197352) (lf 98967120789636) (lf 98967120789636)) (node (lf 15503777987) (lf 7453115184498247565320) (lf 15503777987) (lf 15503777987)) (node (lf 7584211047) (lf 1044953874765119568) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835717) (lf 954862086109429812) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 1116991671688265780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 7969687071156861091852) (lf 14027448523) (lf 14027448523)) (lf 16712130743)) (node (node (lf 10182981059645553156100) (lf 1117012563415990362) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3557072917) (lf 1103464381204840456) (lf 3557072917) (lf 3557072917)) (node (lf 14161600663) (lf 7969876227838769135638) (lf 14161600663) (lf 14161600663)) (lf 3178789)) (node (node (lf 10478020865789331144716) (lf 9150593952646429409308) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356244535) (lf 1103490771363348516) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 7674728331454972461094) (lf 123710025212113) (lf 123710025212113)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 98965106622504) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 9150503889449974857772) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (lf 1657386792661942320)) (node (node (lf 1695889) (lf 864791193341919286) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 9150449851752004452406) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 7674755338759085572108) (lf 62128917192781) (lf 62128917192781)) (lf 7986864223)) (node (node (lf 10256632915856606773254) (lf 1117024658312331376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 1103472078054785036) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 7453340374375221149722) (lf 16711950553) (lf 16711950553)) (lf 3440941)) (node (node (lf 1302683) (lf 954862082686615592) (lf 1302683) (lf 1302683)) (node (lf 864796144299327646) (lf 134705745018918) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504007331) (lf 1044931881982099498) (lf 15504007331) (lf 15504007331)) (lf 3490145))) (node (node (node (lf 188423) (lf 9328951336) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 9150404814656219037748) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 7674638242969750470664) (lf 42336231399437) (lf 42336231399437)) (lf 974931)) (node (node (lf 5435957257) (lf 864793392096739386) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 9150539925943575281722) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 7969849205141493235732) (lf 6107603027) (lf 6107603027)) (lf 3178761)) (node (node (lf 1777815) (lf 7527046286976412385308) (lf 1777815) (lf 1777815)) (node (lf 8120705065) (lf 1103512759985618956) (lf 8120705065) (lf 8120705065)) (node (lf 122610245001371) (lf 7453250307880231714852) (lf 122610245001371) (lf 122610245001371)) (lf 3277113)) (node (node (lf 15101075613) (lf 918836583665713192) (lf 15101075613) (lf 15101075613)) (node (lf 13356277955) (lf 1103490773108179006) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 7453376415266868084784) (lf 128108608413863) (lf 128108608413863)) (lf 3441009))) (node (node (node (lf 1269899) (lf 954857688331354156) (lf 1269899) (lf 1269899)) (node (lf 33538393350157) (lf 9150449850652492824628) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132676) (lf 7674755336560062316552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1108019663920054450)) (node (node (lf 10134659219) (lf 1116998270033264704) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 9150593979034708475980) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 7969741119849947774998) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 120407194837147) (lf 7527091322972686172188) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 1103492969447112726) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265136760400524181660) (lf 1044949473765752868) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3547567)) (node (node (lf 12013887651) (lf 1080976068271767592) (lf 12013887651) (lf 12013887651)) (node (lf 6778691653) (lf 134705745281094) (lf 6778691653) (lf 6778691653)) (node (lf 15906463915) (lf 7674755366246876266558) (lf 15906463915) (lf 15906463915)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 819740903416971292) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 7822230229749414133804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973270597) (lf 7305577260705321746440) (lf 5973270597) (lf 5973270597)) (lf 16175194343)) (node (node (lf 7527046280383705464964) (lf 1008905281906409524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 7527109351664846848054) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1044926382410612748) (lf 13893198023) (lf 13893198023)) (lf 2039929)) (node (node (lf 99516339626131) (lf 123154631262304) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751396) (lf 1103475376321282056) (lf 134152566751396) (lf 134152566751396)) (node (lf 1108007568621060246) (lf 1044946174291296278) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211559)) (node (node (lf 14832345243) (lf 810742494416699432) (lf 14832345243) (lf 14832345243)) (node (lf 34638576148511) (lf 1103500666968145956) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321425) (lf 7674755353052736733222) (lf 15101321425) (lf 15101321425)) (lf 3473749))) (node (node (node (lf 4630814725) (lf 100059182333963) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 9150593961442522431532) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500754599946) (lf 7969732104954111623176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507192074417)) (node (node (lf 1302663) (lf 981884783385329718) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 9150566945342316298294) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 1044949472155140108) (lf 132505178595533) (lf 132505178595533)) (lf 210014640521278)) (node (node (lf 1252030385236402182) (lf 837755296490520604) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1107986125593821334) (lf 855760902866583564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 7453376403172240179226) (lf 16711885013) (lf 16711885013)) (lf 3178801)) (node (node (lf 10671579287) (lf 1080962874132037672) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 1103492970789290026) (lf 1581121) (lf 1581121)) (node (lf 1603345245797105732) (lf 7969876238833885413418) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3424613))) (node (node (node (lf 1237127) (lf 136347495235595) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 8264979113515059462196) (lf 12550774955) (lf 12550774955)) (node (lf 1495237412451287052) (lf 7453340364479616499720) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 679987)) (node (node (lf 11879456909) (lf 1116994970222805003) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 8265096213702441074752) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 7453376399873705295892) (lf 1745107) (lf 1745107)) (lf 3293449)) (node (node (lf 1777801) (lf 6715425576528734748700) (lf 1777801) (lf 1777801)) (node (lf 1405189058732671016) (lf 855765300913094676) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 990912328639266970) (lf 1044931881579446308) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440955)) (node (node (lf 1008911880251736208) (lf 1080966172666970152) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13624729795) (lf 972881980969123902) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 8191264192615101841456) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359091))) (node (node (node (lf 42334217805837) (lf 1008900883859898412) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 8265096207105371308084) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 8781559980984648679432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958517)) (node (node (lf 12013723795) (lf 112156897542155) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 1008922871475208276) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486509076) (lf 7453277321781414592534) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3277079)) (node (node (lf 120409073868947) (lf 8264979100320919928860) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816283967642) (lf 765696606900404250) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913153249393756454942) (lf 7453277330577507614758) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663)) (node (node (lf 29140078370853) (lf 116554944118824) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 1103503968053215306) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857723248842) (lf 8781623061066245931070) (lf 130857723248842) (lf 130857723248842)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p27214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157a385cf430e153e4607584cc8edf1ebc3b74f8b855601640d78f531f163b2a7c3c23d1f0d3e3e6c58dcd18be341c14f80d5047e3b660d6832f1db13e361e08db29f171c843f2876a9f130f047c3c24118a93e16195832d19e93e0e0d98ed88f1b1dc43c64f818fe61c12513c399144d3dfe0128011080d396e0228e5a9efb06e40654f7b83d20852771cee304a93dc607a8f7082771c943d7870102751bbe37780ac9ef30d3c5694f4d80b23d32034c019002601a27bbc0ed0932032a7bac0ed1ee7126c065414181ea034c0a04f71866604da7b7c0e901951e1e1528eca8ef71dec3fa87869edb01e415880ca9ed70b840654f6980c20acc0654f63835e01bc7b14f678006019a7b2c3331db13d8e07a833302813d8613382149ebf00b404245c98b9238d2365c0550062079436582549ebb1ba4056421b843608827adc0d51db13d661cc89c29eaf19241764f5580aa08ec01880669ea70da41d14f519e321d0a76cc0551dea1ebc392821f000e000c76c4ef580aa1b7c3808ef48e8b1d14765476d8f9a1db27a7c26705c93d3607a81ad00e20da4199816d1e8a3bb43844f4b8f5e1cca7a4c1eb05291dfe3b8877e8dd71bac0564f259e4a04427a3cf190dc93d1607a81369d870184761424f80e2093a3aec7fb0eb93d0e3e687309e830afc1dc4e5980ba010c72c4f3f84a2020479ec7330f5e1b9a79dc0df05120b9279cc07501be0a2478346cb8e66002c3d786ca9e6f0acc1164efd9dfa1492761c2b31d853cd626985908f4b1fec3d24f339dda1cba3f5c7ed0fd51bc637880ac8f371fec3cd4f3187060bd41b74f2f894e149239fc72b0e7e0b3a796c1c107793cae17d83a106dd3ca606e8ec69e4f1d943bb87ab0a951d6e1b786d58daa1d6a402c807100a3ac2792c6f50fea1b62791c49d01953c8618b82089e3f12a42c54ef981b63be2771c0ad1dc61cb278ec7f30e553c6e3f287209e331f9436d4ee780b208fc773413980ae04e278bc8070eb53c5606383bc9e271fd43714e358cc21ab471a87de9e233c3435f4f0f8cf23ac4786c6ad1c6a2012785ce270f753b463308ed10f753c2673a85c08ffb1ff43564f078096026a782c07100b2079c77b82510e3e3c0e3fa872c9e03016477b4eff87ea39da77ec1570a353bee068827505a53be603a804101351bb637680ac8efb1f943be4ef783ce08823a2c7450e45050602b8140827f015c09f4ef580ce000409b4ef3808a395a778c081059e3bbe37187f50e813bb63f286fc8e8b39f409b46cd8d9a1d12763c07503463b1a770c7f30df13b2602b8ee08d93019c0568ec90dad050605686ed0d921bf40a04eeb8f9a1c2a3e9c7d30c693b5676a871c9dd306b409b4ee7805e019a772c7f30e391c1e3fa87069dc71fd4375418580ee0612770c0f51dbf02b437686c90dfa04e276ec137043e3b6e37f87cd0e453b6609b80671daf1be476ac7f30dad3b4e3fa86f49da3201c3ef4e858d1a3a12767c057026d1c5e38b81e5062e00ec1044ecd8d9a1c9210dc725015a1b3437842138426004c10d418980ee0622765c1e7043d062607e81889d931fcc3744ec78092026a762c061057e3b0e0f4822c9d83018415f81e9045d1f6631a86d38da61f6275fc6870d7a38a671486a29c8f011c7234ebd81ca0ba21dbc07703110ed61db80c507693aee34e814d060e0cf275cc1f303ea19da29fc53f0d4d3ade34186b49d6b053419f4eb38d121a8a0c9c16703253ac634386be9d5f1a8c33c86d10fd13ab609287f98d0a1fe2755c0eb03bd1b5636a87f78fee1ab274ecea90b1d1fe617e83208b271ab42c98e9d0ff13aa63d886d18da21fe43564ea78d0e1a8a752ce7100513a8602582148a671a0426f85331d413a8e34786be9d4304c42824e9f8b1e1e6c74ec7fb0f6139ce34184df0a6a15cc09385048e931ab473987489d371a0c17f812d06413a662b386b49d2f1a5474ac53b0d4f1a0435347e18fc21982749c4c70c9d1e763f6879c8f471e8c403870e8bcf1a042f386930d493a463cc8e8f900e1e8a746c0e905c93a2e3f687489d130b8c16d80ca8c7718ec35a4e878c16159c22484769d0b1aec3198e83900a201c3e944d38fd61fb43d944c9899202dc2694e8183da07ac1bf4e5187be394218fc685063d1cfe3f9873e8ecf1fcc3b34e7f884631d273ec7cd0dfd39ee17f831e9cf302f406180289cef19ec2e28e758d5a1efc739c7ed0ff939c60f681ef0ced147634c851d00c6127c20d4e6f8c96194c15b8e6d8952032a735c56d08f939a633586710a3d1aa634986a89ccf15ec2c947ad8fe61eb2732c0b1017e077a731c6130d691aae34086aa9cc3167c72fc49b09a1397606281de9cb7017472cc0e500d1395e02e80689cab046c10680289ca70adc3164e5180f6127c22745238a4619b428e4e4f8b461ad22cbc5970d69393624d84d10166162a71fc07b07b238fa725c4991c93018c1eb841a9c8f017407380689c8b06f42cf8e438936162a720c05d0932106a71fc463092e113a71ec6671c7715d435a4e398a9238de35687a31c6b201c3fb4e3383e20992718c7e90f7b1fec3de4e2f84f238b635687390fb61ffa715c56d0d6938a63f38e27900e2012712c1030305139627184e50051388e17d83971c430e041b64e1f869a0d5c4e84e1d859609e2351c6790d45386e25a84b915ed) (q (ReplayFast.packedGroup 6 0x944104871b0e5d200e78686ba900306341a047ff81d6132a3fdc14f19a11fd63cb87de8fe73c6c3c347ed89a21d14266434181e61be219cc3390cde0d021d1c7310eda0e8a37ac29d0de91cb600a872c8fcb01b4778421b80b2086a365c0710d95147628e851e8fc704a472a46f9854e1be23f0c2ab1ec51f6e0318f768fa301b47af47cf854a3c122e1c42f1cfd019e02a8066887719ec2e1416d80de05b210fc059043d02160368084810f01b4043425180e209420b7c06f02dd05ce0378172810301b4040441380e610ea02dc05b0825088e02c8222844b0164112422180b2088209ec057027910e60398438887b01cc21e408380da020a18dc67f063513fe33e84fe89fb19f427e44fb8cfa13ea12ac07104a910fe039843e89f319f427c425380e2094a0b8c06f02e11f361c58e1c8b8b19ec2e245bf8cf616fa2e0c67b0b811f2e3f687e08f931fb43e447838fda1e0a3a7c7ed0e9d1efe3f687be8f231fec3c847118ff61c42363c7e50d8d1d563f287548e371f9438d46f78fca1bda3dcc7f31eb91b0e3f986c28f0b1fcc3e547778fe61e123bac7770ee91d963bb87648e9b1ddc3a6473d8eee1cf238ac7770e291ede3dc87b68f531ee43d447a18f721e823cbc7b90f2d1c4e3dc871287ab1f6c1ea47958fb61e523e0c7db0f811b3e40386ce8f8f201c3e347718ee21f423d7c7af0f9d1d663d787588eaf1f343ab46c58fea1b1238cc7f50e311ab640186ac8fbf200435647798ffe1ab2330c7e30cc11b3e3ef866087ab1de41ea400b8d9e002a363c6c700151b16362800a8d871b0c0054e7b86d206bc15383a28f0f01643c34e6181ea015c7744e3380c23cda299c5730a65389634a853e8d531a043544dcd80a6395a39fc0eb1cc1113e03d844e813f01d404f43238d0a0c8a116c061045908d6030823484630184118422f80c208ba119c0610465099603c82648e6701e471945058d06141220dc0630835027603a809c813701d404d40a180ea0282285c6830a15141e34185068a071a0c28145098d061422190c68506410c9634283248d4b1a04352472b80ee38920c1c0770305060603b8180830f01dc0c347218d0a39ea38ec0e71de51c1623986b48dd3010406d8e56826f0b0c79140ad826e02b43748d8a8deb1cfc12846e99b72079c69b806f1b9a0a7c0a78cd50dd232ac068826d006a063479f46e99a6e053c66a80f31b72079c0378dcd053e01645ec807501ba055462f80d5047e00bc77386d70db21fcc3fa86c30e3a1cac37a800b1dee3b2c12885b10d220ca4133826904d63584025809b0dc7062c36dc113095f136471a40ad826e1ccc38287211ece34b4650814f19a206346bc8c51047e035402c81af00de00bc1508ee70dae1b6436d87f30fea1f9437486e30e8602b404184af1f1a0b52257c451090618bc2578f911b853d9e0a782a100e23d9c6628d25186632540f3826d04a23e2639787e50db63c1a7b3c071029e0a840d783691f12079c12a872f0fca3d9a7c7cc21031a305a7c4c0711936332c13680f3031a094c385816c8e0b1ccc38287219a6235fc6d9806f06d20aac0f387208e0b1ccc09b87051f1231427c5c5b900513e266bc823f01aa01645df82a100ea03740a78f8d19a20cac77386d70db61fcc3f2871d0e86087c16781e304ce355c025809b013e3e0e0d28f538c161ad239cc7db0e711c8612a872f0fca1c82382c07105421ccc09b870503ce053c7b387e50e5e09541b48c33198a3c1c76a8f529ecf0a84390c7211ea701641958f871d953c1e06a8ee68e8b11cc727470581ba01c41508733026e3124692805501aa06bc1b4814f1996092401780f300ce1b5c3f987050e5605b40c5876a8e67055409b47258c260a4a37fc60b08ed1bf61958f8a8df301c40d783691f2a05b209bc6f9026e362c6e68db91a0e34dc07a81ad053e0164197823d0e8904de09b8d311afe36cc67f806f06d20aac0f382550e5e1f9437e8f44826f04dc39987251a5a33f407183330dfd3b7602c81e3046e3b72392c2a100e2079c3928f6719d91c960f3807100b20a841998f070666079c038805905420da439282549e0f325413682510e4b1c943974733854235e46928cf5193601c40d7836901ea09b412987330f5e1c340b6818d02b6332a09bcf07026e34b47a98cfc9ee3184c23b4f538666036c37fcf450dfe1f343918059054208f410f81e31de6355a763c267042104de1508f7119da06cc19981368e4b1f943908f52826f079c038805901b608f476587250e421ebc3f287010e5e04dc12880f104ce3b1c6624f7183ce01c41508f6786d2095439787e50e4201641508f851ea708f47654f45835e01647b84f079a4a33d402b81af1af20da406d82a11e8a062c3b58f070e5d3d1667a80f500ae06bc1b4807102da1c24783c7e50dfa3e147a246f98df23e3c69b472d804e086237cc72d1afe35e46248d2519ea3e1437c476b80e201d412a825303ca099c7838d4e8df306bc06a805506d201c41508f450df21bfc37e87f30f9a1f9436b8f670e621dac12982c71ea53d9e02a80711dea1ebc3998f6704a91cb67c282ab0e5a30cc6988ced01aa08fc7c1472d8556016403781af1f2e0da40f382550e5e1cb43f287f50e421da47658f891ea53e5e6d982ab035e33f46288f5b847e3d6a7cac70b04a93e4e2c58f4389ce) (ReplayFast.packedGroup 6 0x18c6e04c8981c2069c238809c97330f5c2014b65804e10125a3ce7104291d0634086b48deb032c1618de08db7122436d81c91b8d1b6e241848b01960b0c6e544af858618b2135c7e5047a09aa194c1e71dca3c7410f8255053b0c9c1b183b2851f03547838067005a3222135c4af051e03543f281e7053a09ac0a78f8304da00b477b426b895e0a3c06a87e503ce016414e80711f321bd4135826d168e3224079802f1e0e1b5c36c8f191dca3c743618ed3043e3c0412a85b106620ca436d85c70792120c208841b19691b6e37681650db51bd60f3829d0f9e09442e3872f1e321bd2385c16d0e160952257c28f0fca12bc05647319ce20862371c4a71c9112be06e81bb01aa1b8c02584af1e52068c0a7815d04ce3bc41df8f9916ee34743a2842f1f3512be371804b01ba079c14e84af0e3e3b3478186df04a23c1c3a08267013e3e642378cc119c6055c39844af8dc6012c06e81e700b20a74038821f1e021a442e38f9906521bd436b86d91e3a3b4c128826704d6026c04f818b034a2d94079802f02221b0c089867f095d2d965b28cc102ae3394217870519c51bd678386f502ae330237acf070e823394217842719c6392c66f46e39e0a079c02c829d00e23e646778157029e35bc37a8cc904ce09ac0798f07005e1b5c36c86c31dca3b4c10f8f010d220ca42d886e3009a10b46b346e397320374371809a8e83035478380670066336a257c5b1095d1cc62178ce48deb03540f3829d1ec609447c48cc8899f1fcc397428f8fca1bd4068828f182e11ce0aa8f8285a3053c644428f8dea036406687e51ebe2ca463b8e7f00960a3c133809b013e0694382428f815a1f947af8e7f0096036463b8b290376029406681e7053a094439787311e063c6c7758741043e0c9c7cc8c29029e3084079828f05a20efc3a2818b1dcd0a3e06c8c7703760294066862f051e062c0ea81d302da0d8c1d980c90586133c2398602851f012c594809b013a0a3c70e4e7f9cfe1bfc6104e7f9cfe30ea7afc15b0082036406687e51ebe05547cd8fa1034a3ddc1478fa388e6027a7bbcf991eed3e860aa8f9b008202747cec4711f323e727cdcf991a353d7e0aa8f9919de39fc6604e418c1a0a4a37ac7e50dea079c14e8f5f182e09b4128872f1e963bb43738e41029e30a40d680f50271390660b8f8f1c8230823bac7750d593d7e0ad8f5e9f1b1c8c3ab83589ebf05547c1826d1ebd3e0e7cc8c8c9ebf079c14e82511e961b9c7cc8cc1191a3cfe01a818d0101390601a80808deb1f9437a815b0dff053c7cc8c288deb1f9405680dd0dfe2ca461080f31cfe30ec02586f504ce026c7c1809e8deb39fc61d8b2901ba079c14e807104a21bd439783bf0dee3c6c10f83451c82062c0d28111007a3d7c6344e4180962ca406e81bb03be026c04e856d1e7d346616183ba8dff03743f2829d00823e3413382691df2027c0c581a51f3603cc0aa815f1f3233bc68e86ff03ce0164038846f1a2600f427b81130de63b943618f0107920f2c2e38e411a313e7e73a843a8dff373437f4f9d96ee1c1468d4f9b82aa33047ccc32f1f2f1e1c76d8e609f2b0b0c0654f8d81ba02b43f281e7053a01c412886f50e5e1bdc78d821f1f1a0cbc1a28f9101e639fc088803d02aa33bc6e68d129f2305546604f8d83ce0a74128872f1e36087c03886f5077e010406e81bb03163be40ef809d02aa15b4309832f1eef2ddc35a4ef1853a01c416786f50e86000c7784501885e10946d08d9d0a023d9e1eb84069ec707940188ef69ebb183414a4f3d806e07940408f3d04a13b2e0208e568fcb3b2c64d826d01a21f947ae815b19960634079803501021b9437b8eed02aa33d477ace61068e04423f2cc9b01a209b414e8ef51996063401a87e501021b9478c8f6300ce31227b1cc9b199600d4068818d01021b9477686f701e605540888cf5068a398277acc9b01a2056c624802d029e019c67a86d7035a03d477081389dd33b5c19383ba9d9702b414e807100ea03747658ef50486353c1248c491e461c747744f5d8492312277acecb064e02b477a8ccb1cfe353c7ae80d901aa367c38e8c488e8b02743a281de9ebb012c079832701ba01d40dd829d00e23c8c624802f00ce1b5c36c86df1dc23b4c3668e6119ea055c6d08f371eba069404e856d03bd3d7606e8baf1eba062c08984f71b2a3d7e23a86b487b70f741ed867688eb012c1478475013d3d7602580dd175e026c79fc28f0d693cde06e83bf03a60b3c133809a9e470c9c0dd805d02aa33d402b81ad1cc239f4377848301960b0c6d384950916368c6cf8e450b3e132c2b38f929deb0a74794815b04ce31240a780d519ea06b477a8e611e9639f412886dd0006019a76bc0671dae3982765c6e9189209243748c4901aa03740568f051a9e012c7658ccb0346027479b815d00ce3684019842f1b2a11bc6cf4ecb9a9e012c06a80dd175e03cc01780670dae1b6478e8ed31e6e062c0d281d302263c8c67a81571b4213dc6ca8ecb04ce027c23a86b49d970a7476582529e6f1b7c366804b01ba06ec5d7829d01360274133828f059e0efc71581de9e4700bc06a806701e61b5c77081ad02713c1606a829d006209a40f28ef784a21cbc778cf1900cd3ba606c8d9e9dcf05b4765c363076939fe14e82691cab00ec4034e1d88e21ad2403c1e5062e))) (q (q (ReplayFast.packedGroup 6 0xbc0568d8b056a0f1436582e4815b03cc05641e583ca02ac09b8c4903160fc223ac1371892079405583f19e72091c6a741a788ea069c35a43ed8ae21ad2001c20b0dae019c00080030df1082e1b482a71f023c743b5800704a9079605580df00ea04dc6248d791a4a2ebc38d81e51b160ad41e281bb07a6353c018820b014e035c6cf87db1b3a0fb40d18ccb1e9e201a1f6c1df0b4a0fc21e9c3c5056a037c79c804b05120f4a105c0670db23b4c10581a3199603cc24441e598920fb40d18ccb01e600bc056c6f90ed607840f287091a9e1bdc02580ac8ed70da40d7816c8e3702ac06f8075026e31246bc8d2503163ce46a783ed1b160ad41e281bb03be082c06b8d9f0fb616946ce83f1884e3682105c1bb0062079402a80670416332c0a78ee919e9082e36c87191da61b5c03780f3062e1b0c104820b022a099c1f88cfe87db312479c8d4f0062037c5d782a706d21dac3978f1900ce035c6cf83ed19963ca40248c890d970a3435a43ed8ed61cbc38d803103ca03cc18b88070d96082c13383ed19ff026c0268d94994b0ee4386c3bb060a0dfa09bc0ab026e1f946928c9b1af2056c66580f3006a06343868d8b056a0f140dd815519ea06b4652870902da334e1b183b8994b03cc37b8eed1de931563248d9e8e1b063401a80f3054e0da40d7880102da07840f287090e1a353c37b8f4b008a0444129830f1d8d2f2e30882968fcb02ac3e7c0e51d950ea61d480ca8f0b0a2c302867303de0c8410b4771856a07247ba47278c1e38ea35bc1c91b79198631683d18b66181209bc0ab1af234941e883c5026e326c0ad8ccb0d6e029c33080350f091ade0c682b501ca1adc37ac2a91b4e0bb431f8da48db7188406546b799c6198672d8d4e826f0f1415a80e5175e056c6658137014e198479d8d4e8cc301041e282b501ca00ec40382671df20f4e04f82eb034a183c35a413782be368402e81bb00ea032c09b82a91b4e12742538d9f0846367209bcd2502aa33d407a81ad00ae01740dd80750196120c03786ef1e461bc477583b31e960d8c09b876a87a335e46928d8b06d2055419c8f8506fa270a09bc18b02d902b60888289061e0842055c0ab1a6235fc05687e518aa3e1c6d98f9919fe079c03782a500b22f2c37a80cd0152035c0678ddb194a01d409b8de10db6375c2e587cf1e02099c38f87271e523c0c3b88cd304aa1874079802f06d618bc362873f07a60f446ef86390d6e1b4c33046db80ea04dc6f08db3054a2f3424c8d5b0b8e3c0439387710c3a18bc36d4d5b9c96374c28a842d1bb91bd60f3806f054a016437a8ca5005a019c36b86d91e3a3c4c769825104de053c6ad8cd301e60634361811301060f24278845107de374c6e0c05308051bd60e2805f03ce0a9402c807501ba370437a8ddf1b7a14646f085cb1bad1bd606e807500de06c46e38483092a1bd26e3c6eb0f723c0c36b825100ce099c0178f2919a5370615287cf1e02099c7668f290dbe334c3f9c02f00cd04de0e2805f026d1f960558d7f01c61f9411c8ef31ab51f960558db31afe34c47cc815519fd1e1613788068ec300ec244c317022109ae1ed840681571f94135823d1a5a0a7c05580d901aa370c62887f3051e39843808ecd043e078c243c71d1aad02ae05687e504d608f4696829f090e314476c8cfd0156328424481b11b8e055c6e28c510a32109c6e04745895212ba244c23d18a200b403386d91da63c4c36b8f81053e3b6467e806f00b20e543dc8157029e371466880f3031a05bc0b681110226020c26b8383062213dc1b687610ec61e543d4845b09121522055c26b0fca0a7c696823d090e314476c8cfd00be02b40dd807501ba00ac77b80ab0362371c6de8dcb029e334478386d70dbe1e143668f3701ba2efc14f8e6d0c3a18c46e18e450936167c3a285691f2539b62e58e7e87ab0f543304dbd858639b2015c06f00b200ac024804b009a019c6688d571b7a1b6407981e3062e3b4c38c86c5022a3c161f8820a9def037403a829f047a3b6467e805f037601bc02c814f19a23c1c36b87b90906032c1618dcb092a124c76ecdc71cff14646e0448784d634b42438ca11dee39fc76e4ef78056010c0228cd11aae03cc0c68275062e3bc604081110dee1b9276ec26b090e32843f2823d1a5a0a7c0aa815b19fa334407a832f1cc2063401a8edd0df61c046ab8f131da63b340408111043e099c18781e104213b9e3048604890f02b43f2826b047a34b414f87f3090e39fe0d6828e890f056c66880f300ea038c03780591dce087c0f18d57090e1bb47768e7e890f121c38e8dc29dcf1c8c73e8e7f9d9e0a3a3f9c32f051f055467e426b8fca079c14f87f304da09443978f1b1e3201f4135823d0f0e0cbc676814f051e055461947f38fca09ac11e8c9503ce0a7c73f8f2904ce053c1288ced0e5e0cbc3f94e7f84d632543f2823d1cfe30cc7828d23009603740f3829f198a3c1c36b8ee51e3a1e1c128832f04ce33b404d809f1dce350c0ab842f1a893b9e0d28b8b0e0939fe0ad8cc51c3a08f4078832f0f0e1c8c73e813c9c3b05546764d6f8dae3b9478e878704aa0c9c1b183bc9a3b3e343c34ce5865e3982671c26f1e79337e17a836c99b711640414cc98ae214123f2cd250fca35e2321c6430db51fb624c84ca8db703743f646438c861ad2243c6db090e) (ReplayFast.packedGroup 6 0x90419587870e3e3b3478186df04a2019c133802f1e523312001c0ab01d2000a1b3cf470105000e09b80ad0482000a0b4cc8d10023302001c137015a0a940f3807100b202ac3838003035e0d9c655802d00ce1b5c36c8f1d1e263b4c12a825102ca05a4137814f01061b0c6b08cd508a20f2408984f107de37046f54367835e2f6415281e700e20164162807d0d963ca466a80f3005e019c36b86d91dca3c743618ed30f0e3c0412a82510b621a441b5836702ca044c26c86cf0e6a1d84140416f834a1ad2001c0ab015a04dc38382a503ce01c402c800307aa09541b4836b17b232ac01680670dae1b6477287b91e263b4c3c38f010d2205bc0a78cd482df3e040b743d5854a01c402c872f1e063c6478d86eb00ce3c042418033005a103c2e38caf1c9232d2001c0ab015a04dc0018707054a1b2c1ea44118c1618121eac07500be0a940f3807100b206e47948cd501e600bc03386d71dca1ee43618f01090610440658df1056e37ec28c84951bf1000e15281e700e201641b4800304aa062c3978f031e723c6478d86eb1eaa019c78084830066103c2e38d671c9235aa0b7c0f3031a1b0c0b78083022616c420884dd07de0f52383c2a503ce2ebc6838369000609540c5872f1e323d540338cef005a1c1a5d7c2a51db11c1e79c8c8c8d97099c1448f631ac104de05680ab026e1b2c6198e1d0e0e08e472d8d228e0f0a940f3870703560f1462482b5175e1c7a383c32f0e0d312619787868d9703a43654baf9e06334c12a46ef9e06122c37546cb8d960ad41e286ef18520714652476d878a071415a82a50316053c0ab8c211f1e31e40798f39187608e401d83170652201c3798267022a026c27b804d18d11bbe15a82a503ce01c402c81ad19ca1bec73e8c7d1e061bbc128826705d218fc3248c7f091631da365c76d0d951f867cc8cee8edb05541e282b5054a079c0ad82e504ce09443978f4b1dda1b9c79f876b99ca33023b4c23919dd1b2e0aa81bb078a0ad41528769031603d46468b7703460f4c6608cef01e608e43b083290de503d60dd83c5056a0a940f381ad01ea1c2c1b183b3064e1b2c7304769878a0ad4152815b0ed232346608f391df233bc13382391ca91da615281e719ca1b2e37d82e51e06099c1284137815603a405680ab026e34dc3658c328ecf010c72b47078f0e1c8c73e813e8d971c1c365871b9c3a010419581a3198a06940c582a503ce06cc0788ecf0df63b4c781876104a2348c133809f0e13074c6e6871d05de183c23b470784a61b2e64a8e1d066606cc365815b19891b2e15281e700e2016401a80f11d9e1bec3808e7d0d8a3b3437783c9044a120c20885c7083634fa129c2a503ce3ce477c8d2304ce08e4128832b099d04de056813703ce1be41298c5f10023d3436546fd856e0b92129c2a519c6094c7798d6084a7079c4008f4d04a51be603e82a503ce063437a8c5f1f1e0da412a872f1dda3d140a78c288deb1bd40ad8cd48deb0a940f3836904aa1cbc7768f4504a705540ad8cc0826f04dc05681e704a6317c37c8f4d01e61b2e614814f1841094e09b80ad1d9632ac7a682528a03055468344899dda05540b943f183ce1be47a680f31f2107961958786826f04dc0c580ad054a079c038805903ca317c60b8369035e01d412a872f1e063bb43758f45090630a41d1c05f1ef9079605682a503ce02ac0f28cab06d209543978eed1e8a094e0aa8c8c83cb0a940f38f391df2099c128872f1dda3c6c0aa81731e8a3e1467782390f0d05ce6728d06826f062c05680ab056e031415281e700e2016412981df026e167c0b98c5f18fe31ec1b481af092a3b8a0b9c0ab056e03140ef859f02aa3b2c6558cbd1972323424a87e0826f02ac15b8071026e07947658c5f02e631fa09bc0ab196e04dc146860284a70a940f383bf05ae094c6558369035e0cac1d1825484a73ce477c8c3b18be08e437e41e580e232ac65e817386d206bc2458ee2826f31dc77c8cb6815b02ac6bc8137015a326c0f281728417191c35a41e5878a03a415a86f51a4a312410580cf03760f1407482b5005a0b9413380810dca1b847768f1d04a60d8c1d983271cc233d40f281571b41082e15a818d199603a41e2815d1b42079621782ed18aa36920b9c137189235e46c582a7015a326c067817319c6353c0168d2504161b84041808104ce079466584891b3e11440d7805500de2ebc05580e90a02032424182e50dde1db41f8450181d2132c26686471c9d1226027842b0a0236520f2c20b0de603cc40081110226078418783f30422014c6ca41739a4a362c0d78d7906d20a9c09b8c49015a326c067802d00aa01bc5d780ab0316063466580e90912019c1238d4f02e6079417282670516094c7818f4b0dd61b9c24187d108a212b46cf8e4f099507966928c9b031a332c0278d791b160da415383f10ed23c0c12a825303c23d820b9c0e91b16015406282b71b4e05cc1f881df02ba36842178d9f0d72167c6d141739b1606bc1b482a700de1da43b687071e061bbc12a81e5000e150c0b9448981d206346658d8b035e0da415380cf00aa01bc36b8f811e3a1d9c3dc825504a6001c13381730a8607941f882e488eb167c0ef43f1877e39ec0a78f8483cb0adc6d3848b092a367c7228da2815b079405580df026e31246bc8d25175e11d40d181a51996)) (q (ReplayFast.packedGroup 6 0x1c7c3918ed30eae04541ae852d02ae371209bc3331e8a3b6c10f403b82b602b4001802b0fca32840698dc3026e34b405280a7015633440c6803b056a0f140dd82d102db03cc0f181a70de63e04772816d053a087a09bc239090d00ee0158d2d0fca3284668818d006a000c05380ad01560a3c6dc80f306663d1437d87011da63b34088821f061e07840f18d57008a1364108402b8006029405380cd015a02ac01580d7019e00ec5c58d43192a04dc662816f8092079209bc24100ea04dc15a81bb0fb634fc21084271a8e34f46a2864908de169426441379a6e2e2c0f3813719da0cac3c3871f1e060944133816f02e206940b9820b05d505ce5c580c90c86351a0b8c09b02ae01346a2842d1a7905be5c583bf1a3a0c5c691813b9e72012c0d281b0826f0ccc078813b0f0d00ee001802b019e035c05380ad015600ec09b8cb682d309043c34137826e32ac15a83c506d632ea09bc24102d100ee001802b01ae0334056803b048201240d1814f013a3e747cd403b815600ec15a83c503763292051c3db080500ee01580ad0482000c01580d7014e033405680ab0076028c017816917b605c40258d61100e099c09b816f0c8e074c177417197b6029c066817302de3ce404d81711ac104de5ed80a108e21c12051c1e7026e3352043c499083500ee0f381371bed00ae00180ad015600ac61980871a6e0ad401d8c9501a6350c1e2836b1a8d021e0ad80a5198a021c64a80d31a860cac05182390e3a348a051c7870e4639f40aa8ced01e23b3a043c0cd0e36094a015c003015a02ac01582b5010e08240ad8c1701a631dc1e280a28653137c2814209810e00ec59486ff04720f4c61d41e5991206c635a8173851a3e8a043c2b503ce02940538173010e30847c780f30e160d8c089c3c501eb06ec1dc40a386d631f2043c155078a0ad40f380a3014e033402c82e504ce09443978f4b0dee3bb4373876b01e606c4069818d006a03d408986c7010e346c1f78e471a2506c66728c8c82e7029c066803b18422ca415a83c503760f4c61d823906523e643798c290eda069a01dc041019a395a015c02b015a000c053815b029e06c2015c0ad03ce02ac00180cd014e00ac0b981e502aa00ea0b4c1e7026d00ee01d816901a6341c6fb8f9904721c746b041e583ce01041f884890e5e09441338ef9013e06940f28f990a01079611c87091ac105ce62f8341184105a60f38f4d02d100ee6558f4d191900ae015818b0df200ec0b98155182d05ce79c8155047230ea01dc1e7036200ec0f38f391df2099c128872f1dda05cc7a28768807732ac01d8c8c8363079c62f8c2900770da47a28f3304a900ae0c581b10df200ac79c8472805706c40c586f90056055401d41b183ce317c09bc3690656133c12a403b8fc204dc7c1803b1df205c61338806826f317c61483331f2d00ae37a8c208007000c05580ad026e07940b88cd11a5a09040d8817119a2068c01541b1994200b403386d71dc2053c26e402b82e233441208d2d177e037c0158f39013602746ab8267051a078c0188f550dae1b64770871919ca082467e830f01ee0fb4099417184820e5469682c501e600bc03386d70db23e047898ed306ca069c0888113062a0c442788ca1010209e439a8f171d1e0db40b681710362135c2a444f19a5a090401780670db23b4c1b281a71aae2efc1e94365848200bc03386d90e32062c0c68ca101be00ac79c809b1aae099c0f18f2083cb04dc0018d2d015a02ac6dc82ab04823b6467e87fb0556090419581e51aae06bc5de82c501e600bc03386d70db23e047728f13043e07842788ca1031a0d92278c241005e019c36c8ed301e600ac1448f390422062c187811086cb02040b683651c5d07960f18f551daa087a09bc003015604dc15a8c5101ca07941e282e505da184426c829689bb339467e440f894e106a1eac2fd063d04de055800318a202b409b823905a104de0018db9015631440728d2d015a079409b840f1aae0f5417284d9808a056c3c243d5800602b46968db907aa3282207c32b0556078c10f87231cfa3d141474137800632846dc80ad01560cac69682b71b96103c26c8d57008a03940ad8785026e180a26cc1af055601bc02c81e3043e1c8c7668e7d0de23d1424a84931dba33f2207cdb907ab0cac0e9815502b60ce4668818d12790b4672d8d5683cb1f3c62841a781e61d8209bc60905dd000e05680ab026e000c0f281a7192a0904168436b81da3d5a168c02d17120e5415281e700ce1b5c7728f1d0f0e0954128838505f61d6a0d3c24101be07945c582d106d61b5c7aa80671a4600cc0178f391a7a069c662436b83560ad415283c506510b4606f807517160ad416886d71eaa0f4c69142d1854a01c402c8ee50f721e1c241832f06d633b20f2c24105a207940d681b1056a01d406f83d5078a136402f836b09ba1dc4252840f084a3cec6b544dd9ae22ffc1e944d98fc22ddc1e9440f9ada2fec1e943d583560ad415281e71ade3d520f2c24103ca0b4615a82a5078a06ec19486d700ce00b401782d11f050dae02f81c50195079615a82a5078a06ec1b586d7065208ec0f2436b878a0ad47aa81e581be0a940f3807100b23cec17282ed1ae6099c324863f04a235b43778d74800704dc00180ad06d634dc1208c95005a019c36b8ee503c90dae69b82a503ce) (ReplayFast.packedGroup 6 0xe1c35983a10cf201ec03c886910821de43e086050b66232446582011911115e153810d1086204c22b83a1073222da409c10d0d6619823adc3a111810d061d0881e854f043468e8843054e0d0440f868b0d6619e43ad8661817a02ec03d80790cc2180a3adc6b300f601e422b8817070a180c30a87599e1a1af222bc6b300ea01e416f829486830a9c0868843029e1acc22b83870cf201ec03b81dd06821f7c36886ad0f6e20243b2836f02ce1d641a4889b09ce15842bc8eb08eb301ec03b88c51182139c2b085650af234942c8445780f601e40a78d1a854f210c05c82a71a3a207c69183870cf202bc03d86ad0eca053c19081df05e205c41b7816711d10a9e68e8823017202ec1d9810d1a3a210c03d8077070e0a9c47484e70ac20e7e2bc8f0e854f0e1c17d807b00ea01dc0b38c931a6e0dbc3af879d069a0e7c29c856b0ada0a9c47388e3020e135c22b84fc873f02e405781de821b055c086434185e20bec17a83211119043605c8d2d1a3a210c05d814f021a20a447483bd1a5a230438583a100ea0d040ee8d3d073b335c0c68cac868301dc69c81dd1a79043605c814f0e16347442180bb00ee04341d982a7103e22f445b8167073214b469c42a7854e0d3429688e6854f208c03c807702ce34bc69c8155054e0e7c1a0410d83ba04321acc7651e5504361df814f0e163474421807500ee05544098167073a22f46928cc7192e30d4087810d019e1d6c1ac80670eb21b7a3adc0bb003e01dc120822d1a4d0e76409839d069e214a1cec2fb02ce0e1c33c875b02aa1c2c1ce839f068214ac1a7884c868302ec03d807500d6007c03b8cc71a8a325c61a834f065600d402a80cf00ce349c36b823506821ee46a5848d0bb63502409c81f069e204a6a3c3851d5d350e0678f2500cd34fe268847c91d323041a688e890470d344114d318af6152a696c07b00ee3d0a68ecd1d1a6234b269ec9070a56244a696c1d31a5934c603a80770d66053c0d44d2d80f601e469181251a35349645e852b1189348e69188b706a62232691c34d0692224a68ec15700ea01dc0e9814f03521acc5c488d511ee01ec03c8345115a346e19086730c09344e3e5880a9a0f0b1431b4cff8da61de2375c6eb0ff92ebe5d784f899fb1c741f48e76908722c474b88e1069e210a67ac2b903e208ba677c2b319c927c64ff83f513e133b60a684df0a06147c29084a51c9107de0fb81f90ced33960f4822e8ef712341e7805b0ef610fa361c05903c61b0a671c56718a9123e039848f0f713356094832499a71a3435e4cd181d2332e0dd80ca998b03a4660c1bd019532f6158828318b707ac1324805900a316c1208d84900b08f41248c4e8fcf20143f34cbb87ee39da12ac05f04a91bce27386f28fdf32dc065807706fd10f636987ee8553181c305844e84ab018c291416b885e10ac68b40098bb608d2002c4910552034c22a80830dc23c743bb8413087a0014004834102d6095265ccf47010132de03c82bb019532d6305860080af015c76f424f84da079c1274caf8b6a1a6c33b4cab85ba184c048829480d3032405b8069045d328631882d49843127c61042ef83820dd415d83b285cf0bbc05a82e699370e941828378991b0cb467b4c898b56170263fc5ab0c2e17042e787c70f7531f640485ab0f7a170263dc79d101531e6092832098ef04b41904c698ad61ad262fc56b0a053156273855a98a303e40c04c3b85760eea619c4e10a0530a630486b498430f7c20d4bff8cfa2ffa60bc67d0a522ffe5d784fe88170144202440188020054205446788ce13225ecc4b9177f1de43698638977b11a41ec8402975f1e843ef4b898d2a1a9a5bbc79508b9201e2bd85909003159427085048ff71fa475347e5889205c23f0c2ff06fd1f3e3cd87bd0b7e1e9e32d84f88edb138428445b180da01c42d8476b85fe0c8a3b4c2ff06411d860a687358d3a1492397c2fd0e0d1c8e34e833c8e3b137c283471b9c5a09fa385c4df0a091c2617e83228e0f1a740a6833c8e0b1a1435a46ff84be0dfa37cc5670892156237bc7b10b1d1bd634e814d0a6a147a379c17b0ab51bc62bd854c8ddf135c3d386eb8f3a13ea373c2bb07711b3e3f486a28d9714ac27c83e9090212ac2ca46c789c21562323c2d91ed5190e33386b48b630b2c13e45018c163ada278c10f032d1376039806d096a117226ccf170e1d122612f8600890f1fdc17a8f1706e511d612f837888e7097c1f8c2ff06f10f8e17a837287c301cc03683d287b704c419243d3896e11721b2c4d70a9d0d7615d83751e590d0603984910f710cce03a80dd01950846008821085a3159c2af429d809a0272147c0eb08e90a360de80eb1ee5094e342821684a316cc2ff404180820272104c58909ce15620f2c1bf01fa06020f0c61308fd06c61968ece8203040417f8180834f03940d2c0471cad05ce0d983331d9d05c627385630b0215620b7c0f9036e066c0c0416d842608541808320827706040c281030ab104de2dd8f8a819b15c475b40ad8ae61ad2055c575013d00ee1f183e10ced00ae2b68476800702ac0568003019a029c052802b177e00ec62880d7019e370c650816f1a5a2efc09b813b1aad04de6688bbf047604dc15a83c50376372432482eb051a05b4727818b03bd04de11d81e319a200bc0798db9026e33f418b832b043e)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc10d4c8b9c2210bc7094c318ce219ac2904c1f8d0a38ea60ec6450be52e0e1558f6496ff15c43854b5f8d0e1aea59fc4490bfd10e61e78438835b06b47644921817e005c71d8182923f16ac2df491b884a10ac4848d92922b159c382491380c6244c212842b19b1244e031805d183e107460e49098036003420346a58d2a1a92483c161024a399247ec697119923ee031805f09be148247cc0c30162132c74c88e7818602c4268860f0995236e14182e491b30b7c10a48cd80c2017c17e833e919701844658249048e3532465c06100ba310c1218c368def210c37b48c984a60a5a10dc29f043523160f182ad0441230673c841a9173175c67248b78c5216cc2ef48b181d20f140ef859d02c115562aa83b68f173ae41164413882618743d7878a911303740ce809a836306cc07881b0844b0a9411242098ace110410448838d0a398a43fc3f50b7d21660dd8cb6908714a4420c3f70f9d13d632d84f5087511861c98460904b112423f48218f2e1f0a230c07f0ef21e54230481f8af615221e8c07b00f20f42348c0030d22207c34a8690903f226c2f686a48d23000c44d85eb0006226c348800300f601d403c8825103e18343028857052a0a5c30185a9058a07f430a86351066170240fc81f069e232a40fc84310420d3c40f88c890671efc3eb481f90660e1c40f48338cf208e4416ce751911208605d801f045a210c05c807900ee2082412c0bb003e08b442180b900f201dc49888d510c20874410cd7b1a520da41de8d908d2324dc466834f10b1115e007801f042d000e00188b110da3a5c470868b0692223c46d845711b214b40e9882107263aba22bc12d18ee0c9433a81fd03a620841c98eaf1cee149c1f48506824f0e4c3684003824e14dc09381d708ae000c44488330d2215b43058eb710491a4608680bb017201d403b890500fe1a44416891a8d2324bc48280bb017201d4010800f066a244420483bd07f20e84654412780063a5c22b86910a020cd448d888900ea01dc42088330ae6049a420c905021a02ec05c807500ee01fc416c16719160cb41de8c928a0315c4280469180063a5c444838508ae0bec488867d105a210403d80790c1618142d485b31c6a1a44498487b915a043c419484180f601dc26a84d705a2246a416c0031d2e115c08689051222249c05e80bb015e0084007801f0806132c11684b307e6365c1978d14905708042e2482987f239da413c4b50c65206e2d5867b1c69205e34986a48f4f34341978d8e8eb712cc2c744578006115a2a0c5410d4d14de29b8b888007205c00181dd11891b562b68824846b15b442040038f4e205c08681d3000608d419a86790daa077448946d585f60e1403a800f00ee059c35686d50eca1d6c1b7826f06560cb46758f7b19d108d60ee882a80071e9c40b810d03a6000c40d81dd0692227c34282351ea623f211ac909070a19e448f87df0f2e114403f83f9046a118430484b512411d6e17d8c8b065a0dba11ac2fb0d160e1433c80bb00f601d403c801f00ee180c30286150ce216a42d9855f117208d403f88830fee059c3ad8e270d79209603d80750042003c414481b80f601d4010800f104e206c41288298c1622da40dc3850cf21ff43df87df0f4220b41fc8349103639dc2df81fd0a8f196c192810709f9000e3d38817021a074c43d856d0ac61acc17d868b070a19e4001807b00f2209c43f882880070bec1c2868b0cf202ec03d807500f2007c03b86050b5216cc11a8003117201fc3fe8e3511061efc2a38907122a22f61fc85be917323e471a84d711f5220e645832f191d21ee35982fb0d160e1433c807b00f2242443d8567122621fe26b86050b5238d243dc909070a23f41a4889f0d6601ec03c8605123e19cc1fc831f03fa39da439c7a109f1205e3d3881710e6207a43bc57508f9207e0e9881e902f1e9c40b8877117a0cd446081670a5e1a0c03a80770a6a325c03f88b90ae23d4a43bc7a710e719e41c286d10fd214bc34586a290d3185435e48178f4e14ac40b87a110d2195c34584f907ee2322434c52b1a8d205e1c286790fbd1e9e43488e710ee074c40b834910ca077443f83870a561e9c439887b0cf2220c3ef87a111d30fdc27c47a78cf21f7c3fe87a10f7e23a4083832503fa220c1fc87a7087523a627f83f9110521ee03d807709aa135c168887a91cf239c4344127824e06a2473c8e70692137c29a8865025a1412473c33510f619e42b9881711c70e1c1acc16706b21ab2420c60f108122de203847e913701d403c82df102522360878b5890a715ac298870a909b1ab438a8196908301ec03a84c308f91d7e26b84fa866b01ec03b856506690d0632b84fa866b13842af410d817602e44218d1d021a0d041de83348e9f00b403343359d2e20cc46a838705f621041b7875f0e9e053c03b88d5026a330c0ab81551a7230c4426868f0669213603a80771926033c01a80791a5602f401082a50482079c03386d71dca08842e38427083634d2420c841070e23540b3891b1e1a01ec03b84e70ac215e4751484180ea01dc33e867f167e2e0c48888ad031a04b45af44579d2e23521a0c10d1086115c29d834088af210c086845690471de436986328dab01e403b837316fe1b52409c6110529115e5c4834187422352153c7790f8216fa086c4571086347408682a70682) (ReplayFast.packedGroup 6 0x1d343d08ec79d8e0c6a76cc34515813b2e1aa89e89d9314b44374e4786a6391a763c65f09f93ae63d084fe9d6f1f3c3fd49b3869e26ca758c35113f13a661aa89e29d230d5c4da4c97892e325a73fc7bf10fd39b61d283c69ccb0c146574e558ad205ec321855a9c970d1455e4e4786a2283a71ac9c10696295a386c1830e190ec618283b106f138a61a8894c9c3b15ec7884dfb86f207040c14df98d3217926fbc34906aa27422c8c0c70775134e2c884d30d45298633c867b152d21c64388a611be323cc1a488b29bd7053c0ae85229bc30e241c18ad29bbf2bcc1a88a169bbb0d5c4db4ddb802a085a6ebc35306922aaa45dc3531175374e1c487f69b9b13a401444f989fe13e418b84f49b970d345394dc994d60d34525499d933a29c26cecd9d14dd371e0e580ca9b8b195435146cb8aea1fa43f8879b0f6e1b2a6e1c7a9101e1aea6e0c6990a3536f61fb84fc9b7308e42e74db389fa369e3d087c29b4b25b41c68a729b470cf46d0c1bf01fa060a571c35315c5367e07584d09b3b0d345274d9587220e244c74d9392e20e3453b4d578a72146a6a0ccd11d4d34ae2d582a69a331f543194d15897218ca686c68d0c2e1aea674cce906a20d144e84ce993da0d1c55a4ce589ae207a275c4eb0ced336e1a78a4e99a7207c74884f899a30fdc3e787e89967014c2034ca192760d3c4af4c978946193a243c67f090d325629584fe96ef299c583c9b1069e2912532c2dd053129861a9834511a129661c487758eea0f0a4cec34d14a126264ce810f160d25fe33c867d150d25be30b8cd2925306dc065491d80a60a6247fc383072225fa476c96f070e2992248c49114b20e1c4b148c991920e441c489889193259c1c68a6a91770d2455848a785be0f1a44ac0f90265221653a8a55069a2a6a440c10f121a0d2445d44878706121a43cc38307220e244bd484d8cfa0e44087884c90eb29841c3896a90e32244454834d111521be36887fa89230e341c0896088271244209486b84823b62433c6af1191173634685cc90c7036465048398a6a325a412c29f1eb520562558cb283270e1c0c947d18c1a350201bc0371a191ed602c8d148f2b339467447938ace2092069c0d319b51e3e15a8cd08a9b15a42a647338386355a379c8531a55002616080088bef072468c428f837a0a3a1f1c0cf0fa109ee1c183e281b7070c06d427385721cca0cdc609033624a4139827b00da01cc038860d107222122d8c4050a0515360bd855c87c701bc03883e289bb12a418cc2bd0195066e379827309ba18342d885790d6601bc0398383071e2054435819b0f1e1e547138e8f0f6a153443c817b063221d4270855f0bee326c1be8867072a3a8a18cc79304f60c640eb8863096e163c2958b89110d066e3c9860d04f601cc036845f03360fe443a44dd84e619fc3fa827309ba09ea0cdc07300da09ec22f83e907c2218c30686b300de01c429e850b18be06f479484e1033632542fb8c908b63183443788710af209ec33f806f00e601b444085b10f261de43fb87951d1e0f8422f854d10c60fa41fc887910ea14f46c9488190e219fc716486f90e219fc3068e2d10dd21c630688948de709cc379888090df01b4038886f10e223b2440c27b0cfe01cc036860d112a1de44408b76912b0e241c7886e910312d413d46f384e609ec0ee886307c21e3c3ca8e8f1102229c30688950d661bca44ac8ff071e225247fc06f00e61bc443c48a78c1a22541c1838f10d5225633f8778910319fc3bc881587220e3c306881490fb0e3c438c20504fd1e4e30688808633149c13d867f00e601b41fc845f0f261e543df879d09fe13e427a83190ef1218e13d807300da01c4306887d123a20e61c7820504fe20e439d427b84f6182c47f445d8406170213dc27b0c1a182c438427b8cfe01b40388205071e1c6a139c2730c162252139c60d10c61824453827b11460fd4039806d096a11743c987bf0f2e19ec2e282730fbd20e63cb83f508bd1cde2d5887e84f720e4306860b04f6218c45188950e6e08043df83f50b8909ee036807104f5364e2708c5e84f7183443188a3040209ea6c7c2b30465362e0118011042d35fe0f4823085530aa43004d7b8cea0cfa6bcc2ff06f535d60f18239043d35ce2548d718392162a112c1e704493496027813299870e441c98a24873b0e7469c4cb3884a3492645c0e505d9170e6458c830b863212645ccc319151cae1ab89f48aab32cc6378103805a1caa06dc1030aa9010606d80409adf07ac10a4d6d89c2156a6b5c1c318a1359e2db80289ac31a1c71486ba9ab714ac7574cb98ba6103a395c0cf1972019a0cdc19b0e55355e25085570b15353e30585b9088e17fa6a5c56f191d351e01780d500cd35160e283ba9a83097c1494d3d809a026a055c0b1001a02ac04d4d3789ae13e210dc1e3043534d638f82209a5f3aa42ca4d2d8cce198c29248119096204408788369a57017c0318523018602fc400858a9a4b38142158e10970706cc5c14d2380c62fda68ec56708f9346e031800d0032094c5cb4d1580e2079c3624d0d84ea02122e6c6170b9933b633a866f0a4933ae06a823f053e1ee402b86d70002019a674ce05085a384a672c421084e382a66ccbf3198f10ac5f24cc3884e109470b4ca9854a3c0264bc69d19d9324e63a841f18dd323e30886b48437)) (q (ReplayFast.packedGroup 6 0x19fc53046978d2e15023c2c1bb116111ee141878488f311ec3598478835b01bc0d6507b808a3a9283cc67b0da141de16e82d70195100e0288402a0eb0e1c3685073856e33123f3c7e71d4d29962bd8ea2811b023453250718c0209cc2f2506fa08a0ba2836c07500f611fa835c07700f6157a834c795190940be811902ea0cf053477a86750e4536767c18d9ca0cb19cc335833ca0c7135c27e506183920ee27dac49709953ea67d48fb4a0bf02c406184ca9f3300a40bc8f98a0bb0c147f14fc38d3a3f0a82dc1bb18753ac67588a7c9d333a64534505983d23f8a82bc623208a193a82ac6230c01414e2c08c54a0a314bc4dd504f8c3e1802826c6590d7d13ae34c84eaa09701dc03c837ea08701ec821504983920dea513c39b144d411e1cc836e9f273e4c2ae42e581920b92822c2b1056e18027e5c0b31f950b9605b82e481a700e4069421180460842821c3d9005104e60788138a0830b7c14c4cdf8706337a1f2c3e5089d40fe33a83209f5314bc7d4497f8cfe25fa81ec14d1fc61c8c15f822ea077129420d5039870a3caa81bc087081e1942812c653204a193281aca030a52283a807c69b204619da804d00f2011407e1eb902a9eb3407c7ac89c49bbb3e8c6ee8a6aa067373c6b182691b7540c605a80b3077140be34e84eaa05b18143118264823f047c014502b86020c0c0144f4183923d02811c307204540a603080c11f49409e51f85291475409624e84caa0470c2401450218936132a80fc39b07422752675c2c1045d016602c8ceaa0132b4c1d08ab69c8f391c804501d939615ec4e643b79f560d4c7d641cb8352072c1db501ba0222b9a43bc09910ed40660a68338a02f049419250158cea0cea809cfab1f5a0d4c1a28fb59f6a2af2550c52b15413eb67d68ae70a522bb27d6c52d1f5938861cc8e20959b2b341d08aaaa023280c1a88a86a01f0e6c1cc8aa6a01b2ba42bd8aeca0170c9471a4dc783a2371a0f0c57503c13b2e2b485589c8f391c7658aeca0132a444dd835714dd401e25a8bbe9f4b017c05f83b9067138d61d48e349f1b183435a4e359f1a38d24d9ca7715360b344e043a99f4a26ca1d3c3a7075140163068ffe95cb023416e8294950b2a1457250038d321782800c17b0abd3ffe2b786b49ffb02d405983ba9ff7081410189ac9ff319bc3534cd199a21a8a7fbc2b507752a161a98a849feb290c1028a9a9fe718943274ff19f821fda786c39b1e1a25ba415c3f7105513161fa882a897b131425e80ca9d4315cc282499d83d63a8245dc8bb13393f767ee8ea69fdf1a6433b8d678b6a359a7f6c3fd0a113fae02984050cbf009c10a454b8cbe152a7f4c10707d2142a7f3c9e7069a272a7f2c9e5069a27223e5c2f30d1e1f2a7eac15d1fa93f8e34e8eb49fc313a46574ed99db22a427efc68b11151dde3bb86e09fbb3cf43f44fdb871e1ff237bc5290ded3f6632b854a9faf12dc5df4fd5829e148204ac123012a06a2419c8330c711bde25c86f69a3312e44218d189fa7369c2e24fd18a3e1484252858a9f9f12d422d4fcd85821e2a7e5c0c709953f261ab89c6887b10f431c4fc785fe31e27e2c2c90c693f0e27486769f7b38dc7de4fc19d1e152a74fc3f3096614a474f8d3698770dfc61d837a9f7f1b4440486c08b1f12ac2bc858e9f7b135c2a5409f8352037404f4f778cae2eba698c4d71a61291e7bb8a77071628924d9ca47069a26ca523c9af06ae291a7ddc68f0d793ee61c782c9177d09e616482789f6f0c2c1bc4fb58a522b027d9cabd068e280a7d8c355069227227d7c34913993eb62978ade9f573eac5488529150d3eae297852d14fd3ea62968aba9f4f3e947c6cf8d068a0d1c4f74fa586a60d541a489c48883126c22084769f470d4c1aa89e49a7f01d403d80af017a34fa7d0cf9106f13e7602f805d02c138d671a8a769f370ac406f82e89f330dec1be80791f213e5e03b807906f93e46185830d00513e3e03b807503513e364e98351156d3e2e1bc85fb0ced3e26259852f0b1d3e1e24e84d09f0b185c3194f839db20d241a98aae8a9f058c2a74cd389ae334a7c0c205040626a2056c68301593df61c7895c9eef0e241c78a349ee71a6c2db86769db33b645764f6b8092037c04d495b87220e3c4ad4f6586920d544e74e319c621a8a1f6c6830c1e0fb27b1c67306f13d7e2b284e11ebd3d8634c867690df19e44374f018cf23c027afc50310023d6e1ec840a9eaf0c141d78378943b15942708053009e1422439c8730f85258e50e894f0716258a7a7c38907220e3c4aa4f4d871e1f7a7a5c38f040a39da7a2c22d0bc923a629488e89e7f135c5d74f3d87f21f3a79dc9bd069e294279bca6d1e670d5c4dc4f2d81ba026a794c35313d53c9633186650bbd3ade1fb852d1d6d3bae2b68eea8e1b060c386837c9e471de43fe87c11d160c6c32e85c09d733ae43e14f21802638ca78ec35312f13c0e10e8d5495ff14bc57f4a398a5e28e2780c52f10dd3be61828ef78d360cfa5d7c67d175d3bd634e814d0a3d3bae26185a69d9319f476448218d3a0cfa22fc45f104210ea73fce7f0ff93ba603f845e943b0e4c1c68a1c94670e241c78a329dc70e3c10288289dbf0bcc18d4edd860a0e941bd471b80fe1c6a725c07f0fbe1e5c22f4dd7809602726e4cdc9150e392c5734dc99bae37223e2c7c30f8a) (ReplayFast.packedGroup 6 0x26bc5278c07166212e41238a5503622e8a3b7c42117d51c0e5b68ba9065e2dc22c3c3f914f9120e0dd83c51fed001607481070d62198c33486810d5e1a1433380051c6a1c1c75a81bb056a01841f585390bde077c2eb8f8f1ede438c3b043eb8cc61a0434286691c6a3ad403087070b0e3bd489140058d02001431f85f2800b0f143348707000906c616f8212800b3ecc433876f000a300c48890f90d0217bc2f98e89083210945fa40059f661dbc0178fb110ce0f1407486650cc61a0434186671632055c0e981cd0bde17cc5bb85c705b60b7c2f285251e8a07c47b484a10026009c241809b080e001459181b10e061dfc66c842500b60fac5f44b2396ea10845b94b1990ce19943318681036e2c645bb8b2296db0cb41958b6c96ef1a046ba476f90ce0f141df86812096057c3b781b716322ddc6bac0630bde17cc20c8e8896ef19943318681164717942f74b19836e0f1433481f1056608b41bc802303a606023b7cb230cd21a04342837b16321dbc0f88ec3163e2c6c1b4831716ed1dbe59982af163a1dbc38081b1162e144435c8b2e8edf0cac3b78ecd1cf635d458f8cbd1635412e43386630d02199c59690f912220554290851f094a3a242f94fb3820e149c88b91211dea44240a6904a9f631a0434186851f623ecc5434fb18d063ec43418685221b292c1a789b699b70d5466d5109820e149c77a912303b22444892904b8d021a0c3428fab22124432433c669003e01e400780752096219c00151258cc6199c28f8521094a1ac433487070756032c8358fd0a247244434086851c6a077c0a680e302c13bd635886630cd21a0434286671f1e074c71a814d0e0e3ad477a8521057e12946e351218a4e43e288fc0d701aa2f3a88ecf690bc1446e29789fc827b03c409e5119973a19245c9422383c608ec111511783b6077429386690d021a1471a85870e0d445634086851c69444e54b89c104022892888c9bb151608045104f819f0228f40ff8a08a21f0d544e4510d9f52442e1a383491405442634086830d0a3eac08785290a5a265a883c685008a085c0f582130d5e1ba472d8294905b0c5418b882ca20b097c64d505597de014c87d4bdd972e10945ce4bdb885a10bc5f44bbb884e2f925c2cb2708462caa5a0c46f053900165c28bbb16822f8c5ee8bdb031a00123f7c6650d5e41522c3c1cf0cc619a433390f91dea3ad42c382bf0fde0ee2881c997021e2c0284cc91121f2198c333909901954406581852916152bfe2968afea1ff1994357807900f6181287ec4a70a3543ee3418f669223198c33381bd0372147a43dc1070d621a0434186851f1e21ec48850f78cd243da87cc6630cce017c0318520a1ef412c08650f5a0e6192a879c5f3200543c634783a1070e1d62877c60d21db16cc30050eb84be098c10a50e9845a07cc18f478b857e1e2a873c2d10f9f35ac2ac46cf8f9e1b3a5b2c01316c94396180831ea05f40bc0145073895241ca419c247049220cc2e2454d88921532871c4a909420942824c1c320910f9627383e4859f430412282cea1c3137c34e814d0a414216341908496bf15ec5af50df8ac615bc0c150dd8d660a5237ac4df0de9436e429856b0a624366028850286db0e8417d836c9e9f16cc7a750d78ae61422742c6171d0900ae261802aa1ab187c12850158cda4052869c2bf04593616869823904863612869cd5f047a35527ecc57b1c4e3a3c7ec86baa1a319f436850cf9426270410289aca19b07fc1008a96a18300c486050cb8d0631a2864c021080902060168080a18f07dc132413b83820dd409d50c58baa08ba861c54303050f761ee8404859f3d4416750c1848a019a85dc011217542fe17d836ea17b070c0c04d3580e201bc64842a5854a34d285dc025080934461978d10838f071c72141f183e20ae411650b984263dec85bc2fd009e0c8269ac7b51a6942d630882928c331124168457d8c3215f435d50b3858208ca7cac6211f2942c685590231fc542be0298218a15b40ac014811b064142ae2da84170bc5416617e9059207942a633d8eaf0caa3c22689cd130d7d1d062b48740a14f128422750a58cea19bc28f50a3825a0c92718ce310b8942861d283050e0d427e64b86210bfd173636985bf0b9a10743194c7d98fa25ba84ec0532085426e5638af1068a2a6271dc60b1c75426614684990a35425e0db8180a12b01e403a82911069424e0f4822c82d30cbc0b4509180f20ae406541f984ca07e42ff508d867e23426b6c5651ad93e96060806100be42347d2508f8b661222846c305067d422e74b88f2a11310dc2ff508780c2017c19c4d8986720e543f34d11865a3622679c06300c2017c6888cf30b963412842c5650d6942063ae836c99f30cb41958cf8924704cc0b048378d3a1a5441b88a911a20d1c42e48378d3a248c445834f106d248e34e8355069220f2466c69d119922762bc87e690a3227442848c38ce619ac19f489d913a3a5c491489d803242041aa834f113a230c17e903ca107184416f864ca1030d541a7889d118641fe34d88cca0fb0b141e350538912097c7b144898c1a1222827c5db19d540063fc82169b2736546c94c7f8d1a31fa431c2a310c5209619788249e9f182482741e1813207824b1c569200103467a78962806f034401b47938c161e4a619c56320a529862b28c329163))) (q (q (ReplayFast.packedGroup 6 0x44645d2842b084a122c5ca8b971a3610042eb845108fa2e441f1849f055a1b847b681ab0f7104661448119028610ac7ca8b948287046414488ee82670124099413f809a1a0c5de411985120b1488c8038820b014409940f78d0a0b8430886471eda01d422b8296814b041416c80230cc619a405280f705be1a143408e35067e08bc19380f9027e362c01280110d0618440e0814517ba00c41238407023210ac30e4119970e3b5c5b941058cc619a405280f705be1a143408e35067a046409f80250022005c00e82e10c22035c06786b10d061e3c0dd815d03be13042d38b4d080e128423b809c814b19a433380a5028606dc0824145a09e03be2eb864a814b1a1434082df028a1a146c5813f05b2051c0128011014a2e74341840708562e52052c6690cce041416f80ef0d0a362c09f81cf05b2051c052802500221a0c247840700721a0431f85ef0e2e05cc36b8f55044505ce34085ef0b8e05cc111c2230bae2dda111c425198d05ce7728ee1047605cc11188c519520c9c5f182ef17851c5e2158b72891f04fc16f80ef0d0a362c0e782d9002e00743238147014a00940088b790e2e1b5c02a86810d06101c5f48c070c7e17bc604842117e6127c25285d717f630145d881b5055a123a38bc13f004a004434086831eaa00e45d884070bde175c5f4861d88422fca052c6810d0a099c05280d7019e2d9c5a68157050a2de45e08e35064e3b3c7708b9d048e1c5a0a3c017003a198c33387db1eea051c29241cf827e019416f86850d0205140b0413f80220b8472b813e828b051471a413f827e2cac0e0c649007104fe16f8011222a051401286630cd21a043418f8f080e17bc592841d164e175c19f40a999ea33bc14b40a78cd2199c3b090ff0ee21c1a01cc0391f1e1994341861117de301c200864108c617fa01cc0a71f1e301c2108bf709320b7c88a8d23085a302c33186690a2a0cf401c80750f1d00e60538b55019e0b7c3429115064e3e3c603842117ee126469180330cc619a417082d90c222df419e80a9052e115c01c87da81530a0c7b68ba30382091c76b8b8e814f3e4c598403983562df409f8b5500720fa47c98f8f0d021a0c34282e105be099c37d8f13014e02a41f983f516063e8c54040a987c62cac0e787ec814f1c043d786fb1e261ac430882670c5e1144240847f010a0f8c3208c21014e02a459985c70c393e4e1708e5700862dac7d9815f18153e3e17084ab1f1e10ac5988e57008600145b54f8f9f1e1ba47c98bef1f2b013487d4f9389561c0a7c7c6110956192c358868317de10047c7847d0bfa0a5a7c7c6b10d061004029847d1edf0f642034d2f871a34ba7b0cd8f03e23d3a67ccd55048e313a3d3ccf90f4d3d1e1bf81c106f1168e2d187fe8aa3070c2a881849e8b0e641cd8aa29e5f162c71680ca98f731ec69b4ef5884a10746374eb5804e101a41dc3531075223e26f8f6090db21b4447838510c939ee08784fc9797115c5e54e6f80f601e4773486d87060e3c4364bcb80ea01e45e5477587021dd2716c0bd017201ec03b8f9287a318341e84e298cde19cc2ef481380ea01e440947e180f201dc3f0456189ce15826bacc21010e11f25b8c02509da0b4485e855896db097c3e8887b852e037c04e48638e421da402790ea8fe738b4140477f8832032a225c44b0ab11c0e598877f180d0016381800519b107467a383e2800b1fcc43d80050d021abc342864f03a222a443183c703b2073416186b70196129c5d44863800a2db438141d18fe61a0c34081d1121a0014357864f10f6218c3f986810d061a1480d41d1821e0014357864f0fe621ec34081d1105e218c58cce29131d218e1e381d9039a3e520e8c6af0c9e199434081d303a20d14479886283a3074433186690d02188458c8dc7074601848464b198cca1abc82b4863a0ae427c6e345878b0e2a1a381c0050d5e194c3f98fb316321a0434287028fe700147d986af0d0a218c3f98d7516e2194c6058c0714ea14e425c8a6e9aeb35d43178cd91aea0d5c3f98fb30d0a302c60384b90a7226ea6bac3570fe60014357868516e2194c4df4b71800a218c5b6c6630cd21a0435786851c6a17bc2f98eb50baa193a477c425172d1fce1a9834910c6198c334868316da2ac44778ae11d6a1c1c08782bf131607443f94b6d9f660c5418b90a89647110c2ff47f38cc619a475a8061029a06ec0028fb30d5e032c5918b6d0c9e33643f94863800a1abc5b886150c9e1a047d983bf0be61fce6058bd5180e057c06c8b3104921fcc7a8886299b31a042f94ba98cc6199c77e4b7788562eaa5b8c005078e0e547d98ebe96db3ecc331866701862db460686b721f92db600286810d5e055c0af8b231666193c6098c090bd210642128bf89647030c33186670d6e3cba0d8c89b000500167d9800503622c66605831702be301c5d18b3112231094215905517ed1dfe2128bf6836300147d981b08e072a6c6058c07097214e454841b18d021abc34281b11382302c29c815f1522301c59884b9048e09042128a9b17462edc5fb864b03d2413a0d8cc0b01d2041c35886630cd21a0435786850cce14e40d88e350e0e3ad40dd82b503be3a34176864b00c23e3c3238e6f094e1d820d8c15f0a72055c33486830d0a0f143838fb103620d3c38189bd056608b41fb8013004e101c5f741b18d0a) (ReplayFast.packedGroup 6 0x41346384e91a1a21ec425985290b2931565098aef06a22a5a28ece9906a63a420b8c1710b0214724c1caf5021e264247dc83711f514762738c5503ca1472476c8ed07060e444c14a4f8a5e293a47fc8ff1e8a25a24fac9f50abd3d1647f838714bd3d0e1d08ea29e6b0e0c368411d823a04ac0144eb581d63ad2127c29f049d223e341888e96e311145b84f298c12427a21cc48d087111560768454933b184c48a4285850a3e6a156c2871339039607282ac9e4315c47f6402b8c1e00aa78dc2df21693b8629a90e082270ad40894ea58d3242aa701c06121212f0630890408d8f159436341a383462f02700c60921a934d60368d34837f137c86d4189837e06225a0c0e1168136de02e907a94b319fc52c4d7b8c1240b23e5c67f0f9513c61c884f098e30e048234c6b8c12415a04ac575012911062b3844098cf0c1c7b943198bfe18142538318853b037414e4b77809e3a92040c26d010108660278218918b09945bb8db70192400c20d45dd892e1772336c66d1af5088e4628223084e108c20f8c6a918b2314633842d085231c2633ce01085e319a462c8c51c053b6615f82328d9f0fe429586ce9b8b04b4385487f8cf21ff475787bf0caa21fa2a4c52f0eb61ec43d987bd0fd6371443f445389ae1f7c79f87a908a6152276bcf351d4d0296255843701493b560b38d3098db184416f8c6d208107ee11481fa8dd719f43754ecf8b5216fa3ecc1671fe10f061e087d89d6b12743b34e7f8cf616ac73f4e638d261a9a725c3930ff9383e2968fdc918b23147074e2b80a63ad410c4885910a38ac55a8353159138ae1a2834915e5115624e84549b9b1a642904db784ca16cc064841a8fe70e4c03f87f29b3b18142ff82bd0c59356687a86529a4715c42814d1b8b4a1ffa152c2f507060c6a0f3c1e70549332e7fc831e998f16ac45e4cb9874228ba653c4e70df1329682c83d499471fe41ea81291ef513e629483f709f121a62d4865510d2180264cc7ad0ce21862639c3f717fd31b610982170c223d22620c1371dcd25ee03086691fc51426270844921ce14222a5c5d521650dbe404875d0f4a152c1b7495592f625541c0895292f70e2c1c2897a980b018c80f49f58302061c0e1855893e330144fa83f313e13026028826a980b0fdc4f840a181ba0282229c4531d392f9e027804b03512f8e70b8e0b0856321207dc0fb1b992f7630890848f9f1f3c7a14bc381f2060a5e0c0dd177b012404e4ba58d0a40ac33b4b8f9b3a3b625c2ccf9048208e46204b3f8c162cfa5bbc02704ca0af46a74b598b761eb25abc023002208525aac60d04be0a5a319c4b70c652ce63078e2a84df04bc1374b378c3e423a568c61105be194a36dc6230db52b3685b83d49543053429c88ef04520f545508aa589d2105c2904aa1944e0116027804502c1289e014811b200123be17e8fe291b7184c14c433b85fa0f543fc833b009e3dea137c20f0ed509a61378ca7193209a465148c5844610ac63943dd8c120f742ff470b8a6a1c2a43bc3931c951c6e1c9871a8fb7183412f86048f731e4c1fe87af805216ec13187ad8892104204dc0e101351e3e33e8fbc8f0b184c43b47718ce619ac19d47678586332a137c7671b6e09bc6af476784ea09b46ac46e18c5a128c302464b8c160942320c0b50459187626684c11cc5177623184cc8bb33c6c11243a385620e8a2bfc2b111b505ce31f82b705d901a672b806902e5144e1eb8cb8898313342b684d0895b183414c448f8bb2177433b42af89160abc37644558c821342225c02708350fae06a90c087c7175c11743a385060ba219ec0e907450bbe2eb806908350ab67908e568447088c63684251c0d088e20e84211901052e0a58ab107422b420a5c39b07322a920a3c5130a1a19da0a2ca2714520e8451640f781ee0e647a2839b154103de566852b155e0e8456740ef95ce263c0878a768153408c39140a782960582052c57508ed00e616f91150cd23f8c0778039014a192459840a5814e0b7c88a80a505c218440548229028a03da054c6830d0a02a40a383ea81ef03bc01c80a7170a2cb2053c0ef00720b7c88a86630cd205740ab8b15067e0cf403081bb01ee0014331866902ae0cfc0308499014d03be340868505be38d40aa80ef055a017433286630cd20b8419f833d037603dc0d280690c3e177c324800516ce088c5b141c1973e3ecc5ac40ef8cc619a417086110dd2395c00982ef02b20cfc82780a9038203ba177c2e105be0fac156c2e10ecd088e20e8b60839f054c0028b1482e7005420d40398d0a029401c82850d020b8416c82df1c6a053434286811c6a1a0c0a3807500ca1ac433186690cce0cf419f81bb1ed205cc3c2811308961c320b9c1bb033a32920a3c1a30265046679489bc8073046401886810d06099c01c86490c7e17bc2e38173169a302406781471762175c5f9842117d2100422883e30dca3c641114147819e051a0b9c681007217bc31f811901ae10940b981cf0062088e1238066839f1094217842b0d06099c36b86d90f5a3c4c1f18451096612b422a840117ce2fac5f2849f1ca2018c28780f70a862fb40d5857e82e7171c5ab8b450bae2ce40a3c23b1eaa3b54462411982320a0c340803902873d3c2f7411982322cdc067806d0c220a5c02a86b10d021a0c17082c504ce00e42f786490c7e)) (q (ReplayFast.packedGroup 6 0x17c060852509aa02fc1a48881103902fe44b888b0d161a8c3f4879b11d22282058c909044502ae006885c8033018c02e891319c233742108c22801b005c031805d04aa1db442886f30d6600341e38019107a12e425989331202193c2b885750ace35cc4868909105e088c0ae88cb12260c8408788a88033095437986b10eda2144255905f11f215c448b890d09ae14a42ca87b10f3623a4495400d816200343248820801b1bcc3b6885104aa018c03080c3096624042b8800d0482246a006c76d10a2095437980c3096624042b8890d0a5215d441786b30ace1ac4490801701620b7c055806100ba00346268c2f182a06340ae8c1a801b1db442882550de6030c25989010ace017c02e8239001a309419780bf11a1003600b80b105be003400c82148187005c05882df00c2017400680190186312c11c82151879030e030800d0032091c12082151aa102c63b6885104aa030c058806109a224cc25c8845048217cc6d5484584aa24cc3b68851097202c406184d100ba17cc641483d907a018402e8d810482315a379c06100ba1bcc402884511ae17ca379c06100ba003400c86f30e0a30744668b848de70954030805d115221c41a38b8511a2307444842558eda064c428834f0de60d544458fa91dae15e412a88cb02ba0c82379c35500c6018402f908711de19b43b083951f5622720c9c53503261bca05fc0c3017e162c06048d7801a006443888f1042908de11b8b1c919b0a2c10a48cb80c6017c67647d9870e1f6245fc3871e4d22ce3068600915f183c382489192f61ad2438c00d0032085a422cd090482232a41ec06100ba09246874821802e018402e800d0032201446c8b848edb077400b45ed8aca1db22c0c543089d0ece04c88da832704b447d40c180c6018402f866d0e69006e098903f21ad005e2f68845002e0d341ab883c802f17b474b8845002e149c41080c1017e006c00688d103260ecc46e83971166224421088eb00c2017c46b8d0283271c843b48e9b03fa041c486892b07ee3f4c27f40179042233443888211d2e17b406080bf00be017400b816103aa041c12a85790b02060c1dd8d79115e20bc48b819311b922be1a6881d117e064c45748719042017c02e89069043017c0308e9710e240a418288209167018c030805f1165235e1978d8691673444682489180c2017c02e8c45065e309a2f6ce970bda22446f8884580c2417481445ed91ae211467d85ed11fa22cc1a7853b11e5343e11e8c4a91fb23f483f85f09a1301744658239187308f461c45ed99f6235c2f98e630bd933ee46b80c10162018402e884505da2012679d0eb07e123c63088704865b0cb41958cfa8b4f15ac2d348e59f36364246bd08b0d3e030405f806300be017477c88f11f3a22cc6f8889111ca235c1d983a11d72343c6138d0519e618f42128d089d73422c77c88f10d3e3e746f888911166239446b83a1017e03041d9806300c2017400d800d1a220cbc6228427084236346c388eb8a6a101a472c7210ed23a6c0fe810711ca23ac29683f70b563ae421d4f9d9f9a3e9277cc0c1017e018402f8f9d11660ce477c83b89f3b3e748454fcda1161a744598f9d869e21127c0cb3f0ce21be2797c26306fd3bd633d8d2a92b7256c511839312d53306029816c98ef19cc33786750bc63f34714447b8a6a11ea3bfc5f30bc511ee09687f9064a3a6c7ce847b015e0434779816088f704b41928c770cea141c2828e9b06061fe43bf909d08f531d6339866f0cea17fc30282bd218d11ee35980530ce608542ff847b0c0a1d9c1e382bb1e2924a64948815902a3bd463a4929990638242108e10902f187c2f7477f860231da320c4bf098e3cba072cf81222101a603b89288087010c115805d00d2038c0dd8e57001e1dfa034c04304560174071815f1cae003c20c8cc120cd010e0728043078e0afc817822c808701a47b98817205e1904021900aa05f004c0718e5687cb127c1f24e139c16384c20e8e16a05b02e43f083b8a03f0d344d04ab18d3a1484618867515613f0e16382cd14853de633d867d16052ac67e1902e93d7047428349cf871a0e1c54e8f7913a927264e48ac5139e0d5c55849c99392284c1a58aee93930d3c1a689ea928325044e48975069e263a4e4c34b06ae25e24a0c93d129a0d344a04035806a2722758ceb115b92ad61a78ab4a003285c4d682cb13dd0bae07483c505d53fe60de85a69fe33d546ce4fed8fb6128c2444a6994d20e241c8898694d329a41c689649f7b0e1c1c189709f6318342dd825d0c010bbe12f8f5c80d30bbc2eb802700d202d411744dd80f213723b3c3c703b21d9a7d1c5b90b7604722c7ce870b1e1be2320c6411cad3e6e1978d0e92a70e0c4a94ef189ce147a768c7690ff20ed26b5c5b9089a181a0c7c18f21a130ee1da8f9118752726079818d1de103b607684d08aa327344e9852b1391036e06d8d6b0aa2141269ec47d1a7a11da39bc7370b563b427c9c4490c953e3e346857b0d7d3bee25b86389ddf00dc7778efa9eeb137c38585351dc204741eb85029ee7038c7794e99801e4322387c7ab0f521d944078e9883270e640b381930e1e389c78b8e989247003400b805d12453da61268f4e9eab18ac1284f2782ce135c79390be9e3b3c744af474f819e1d3a62fc4df18bd3d161cc87f71e223c5c32c8c709d33) (ReplayFast.packedGroup 6 0x31144c3495192a225d2681c6ad0eca40e2454c12d115133ee2df8ceb8cb613f20e4c07900ea0a5a080c101039133862b88dc4998314d426f8d2293c70d3c4f1481192821c844e743db90220f6c01448f18616096c439c37f1e8e2f0a2b1c56311e10ece3e6831e802f0ecc00b825487b705e40dd887282630f6c0988cc1003503fe07f8320988b0e341c0897292a30e341c58950919b183c466468b8fc21a2a19bc66f066d153e295854e8103033c0404b71870a3112175c2b505d52db62b38b70918b19e47bc482d8cfe20b242ac2731189214634c8854842f214410b48458d3a2112364c0550d9114262b3850883030cd40c04acb8c1a2db2167c0d5059d294e07590989473294c84d4a319462409a417cf97105d28c62968a3892eb25d41c98a28930f2a741c3897492af255c4c383931461255e1c5838d12ad25f64be8acb070e261a4bec38d070225f255ac6990ce62ad43e646319c0e37543188e0c99bb02ec8164ab5882e179252ac34f14a928ce5198a1f071629aa52acdf714a9286e096885292c3387c55a89ec929f286c4a7838512c133164dd852b136d26366d283910712263243cca8b0a562a02248c879092131de0be8c510aba19d48244c5182fa157a489c2ff12261da2559c66918ed294e52983491b95294e559835314a524e66288391071e24e2628c93b0726267a0e4cc51064104be18f8325025e1f320e2c1c9038a148a02fc7cd00be0c8260dc34f069a2752561c65b0875286e1c98387143525ee4bd83c710e2194a549cc1b0525200656183491525065e0b181968f9f1f3c40040cd8c26033265bc53507f9317e840880898af0e4c1c689a4988b0e4c1c789609883158c3824c3b83b20e9a617c3c7184f0734379422f99ea08ba612c09108f90b8617087fc85670a0c64d422f845e0acc1494c2399ea33ac30044e5875a139260ecfcb1d55306e6eb8294982b011c0b04ba59ee60582568d08315a221c44534b77898e12fc0654a2d816e031c0ef4a278ac61ad24aac955144e0e1c1c98a2c9563009c00a821495431a1c3ac49a395160d5450441f983f2180a285c50b071e0e0c4d147cf89c215943e7450b93620e144cf4505816602dc2c545038d06138433b44e582920ce219bc675066e1492271c6af0ca50ff62b884e30a0a140c1fe811c89c715c427184e5023a0ffc28548d18526234414a4a27871a2552495c1bf125527ae86c850492f71acc3264933837e14c4495c40518bd1cc627087309247048c3dc418781f2061a490c305074a368c76e47318d062874398491b871a0e44538491785fa1fe4489c6cf063d24361c690d0921303ec08d884a920f3eac1a48fa889d313a44254901889a1f6a345c2ff04de1bfc0bc868a86df0e1c1d08a650af6059c1b748fd84021fca47dc53118bd23e61c9907891e70e1483c48eb889a17fa473c3a11c4e3c5c7518579217e058c6b648dd83e2400a46cc24d10d1235e2d98cb489df15d427748838ada220a314c6290c56032a45bc629116e127c12848d18096085a153c67b054d23361718e928e1304b438448cb825a1fe2454d0a30642083c10686751e422072450c0b51cb913760ba8820839702640e5400d801a1372034c00d00d122760068ab0912f00344f54767801a1d9a448c00d1f45222e0068f74910300345bb411d801a0472439c00d18750c66006831890e3003475a485d801a356242cc00d188121560068aa090a3003451340fb801a03ea427c00d1acd212e0068fee908b0034858483d801a2e9236dc00d0db502a600680a8906f0034807482f801a3e82410c00d20ed207600690ac903300348394811801a3e623f5c00d1b8d1f8e0069042874f00341d347cd801a40aa25ec00d09791ee600690228f6700347c847af801a21623c2c00d1ed91db60068cc48e8b003465b4647801a191a199c00d06650a36006828c8d6f003435b46f3801a3a22367c00d0fc5032e00680ca8053003401444e5801a1392345c0c1091119061248c468a9f0fe436786550cae21cc2df44ef813207840d484370a9d134e3428b38899f16cc83843418c9e00e459c42e19d160a92158c7390f821f342e0824d0b52180212ac61301320a5a061c3fd07fe030a015c00d0c3205f437c84490ace18240158e87098e190436d82610c05093e006861902fe1be4224860906ea310430186b7098e022c68e419384be3d8c3ed4181801a1ee41ff8792827704dc1ba8618826f182c22487ad0c0616cc3a2411f8df21534338856708921eb409d855c81870034202861902fe1eba060c00d026d02fe29a88008163159c224860b0df2157471e84ef030102ae2b38f5280c718243274061899e093a02fc00d025e047a00cc00d01320ecc16c82e10aea06a403484bf08861e1200bc0e905620bb2006ce970032017c29380610956003400b806303ba21440c985950f621ecc3cd87eb10ba204442583410d45018e0e9801680bf005c0e9805f00321db4031405f80c2017c491406391ce033482f4061803212ac006885d0eda2144473905f0a5e033448a884b109e135c2ca87b10f3623a442a405d8c1615b438240198326018c02e80b102ba005c02e805f03a61db40b0852710a202ac484801900c20c8446585791dad018603088510156017c41b80bf0af2362406088811fbe134a060c81d0692206205fc0ab00c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec05780bd098211e2076c00301472b341ea8f7b11dd000e076803b0c1e22bc051800312f617bc01d80ed01460f1c00181bb115e04043b483bd016a1192090c5772069000e3f088130005040601d80ed014605740a78101063a013c3078915078e1a140908e6909d207ac7a74101878e183c48a831f02424292051c0ed014600ec16f8c4b020230840a3832506423ce4171820b08f1051e08080ed05be00ec051847b1ed6051c02781b104172ac404341b19842197c23c414781da0b7c08080a3184200ec30786850e4231d418f410181da0b7c62580a30832309a076c0a308f600ec0768101028e30846d181b1064a0c8433982e308f2012c0b682ad0c2618120d8c5f10416013c7b381b0841717c4080831f06020b8c094881d082a367c0d8c15d17c5051e01d80ed0202028c20c8417028e0c943b483210ce60c0c18082e30f9a083c2f98d9f082e10645f1850f039a425c0ec8ce30c522154154410180f201d43f0800321ba04020a3c0a3083211ec0d8804f1ece367c18e804f082e1a1436785f3042a07bc0a38be28363105c2b040ed814611ec01d8d0f050a03b419283211d863ce433982e308f2308460290f281db00ec23d80a31a1e0a140d88c2101da3ce4027820a850b003c03a807b04173d9c23c40ed98420c7c339830105c604a440e841501da11e414284108363028c01d8685082e1584027831d036208346e541b1809e2d5c427860b1b01028e01d833f0c1e245405183c70c8a04863078d731c8a193a051c03b08f60484051833f0c1e06c419086750cde082c25f86450bde2172105c2db04161bca0d8c47b067e00ec307812101460b7c0d8804f16ae12bc22a8d86895f17bc6ac433f88f6048405185f103620cfc02984af12510cfe19f84af8e7e191219fc47b0242028c2f881b1067e00ec19087cd06020854309867312523dbc6a78d9d09521912247c6871c610cfe0d8847b0242028c2f8803b091e12bc203833e895f19ac558850d095e14922bbc52d223514965b68e4d1bd514362f8815d0b85123e23d81b1063a048405185f10d0a302419fc15d0f2906c6192831f0cea19bc7ea41218d0a003c01080af017a1f8400181b10c3a17cc203892881471a6401d80a30c1e245419f8321063e013c6888121004607bc2bb85e30c7e18943b3433f8d3219d43398fd5039a19141928d111e3e1792051c69901460cfc190804f024207bc0f4877e8677111c20841218d0a0c7448441018fc2000c3098d3e81470cfc18f403b9d2e0cec1ea90590202132419d83d50ff22b34051803b05fa1a14477848f0a1a175c5cc403b85fa1a74342803b09be0484738888111823a642f9848f1dee14545f140a386761a7417e8acd02021324342847b014624a408085f286773a5c19d4497892e14922b0c31f02521f3219dc561020211ec3c586510eda1da43488321064a0cec1078ab30f9919462b0878b020211ec328804f0eda046c19d820d11820084559c415039a20823b6c4011b0519462f8876d0ca11e2e2b081010d321e2c19283211d8619cc2f985e11566301625382b701d2073417483d101951e2e23d8561020217cc328876d1d86013c18e878a92271f84489478b820213243428dc717311db618f8b85060238ca19dcdd7067515862b083210d0a040423d866f0cea17cc328878b10091946264840113e227dc704456188f6040426481290be605745cc449782a6146a201c41715650cfe2f98ab286772ac420d41019d2e0cfc16f81010d3a0f1419d4101867e040423d8561092e106424f841508060c943b48321197a19cc773440382ba100c2f78be2892f158419f847b020219142c484968c8b37ac19086750cde3bf22bbc699109e17922b0c33f05be312c61783c5067d125e2bb87050802191449442e399263012105c1b90eda1492080c33f05c61a147e587ed0416132c810849708f615dc2b081011bd61da219fc685078e19441ea87f9159a0bf4477814d0756057419f88132171194632883c7195e1ffc0dd83bd0586018a45ccc471aa119460ec83c70fc230ec3b4815d029e22e46188419094e17bc3284c3198623ca245cc7ed2042148a19fc69d067e07a444e80fb117200ec24790369baf032405b82e88417082c2644b998b862e645f147958f2a41a26e5c5b309d1371e34c85b3028e178a274c4eb09d200a26d2cfcb1c8512be107848919e63fb42574d838bde360a5f1cbe31b4a10b42148c829b4b31bc2178e089a4325344e98a0f140e0dbc4f049f79a4212cc25c89f69a43283425a89f282d734840b58c2a9b4712646cf4d978ae615d4200487190e20f1a46ec61f11ba3d3a267c61f099d36262f78ad08f171e2c1e34c4b8fc2000a623cc47189610b46cb4c47885e10a462344658c12187c70084650c9d361e6b78d6c8dc31b843004d83899224a26c0c0e920dd0af615e82649adb1804301807b0181359e028840695a3226c568446588ca3ed26acc65f125135466268d99085636a26a6cd4d047a090462c4d4d989a09246c14c8d991a0cbc1958d0a991b32346c64d2385aa3d440334d099ee6342232fc65f080d34467618ec5078d343e24c80ec9a13056c1924d058492091c1208d4c9927014402983248f2b1e546494afb89662bea657c0c91e29311633e87790f820fdc2df865b175d20de657884f106d261e12286c892eb) (ReplayFast.packedGroup 6 0xb3c0ee863f1272153c484839109ba0124371490987aa24e449d89b7070e01244d8487f881a0f54167869f0eda209e850894e8edb293c6c4463f93760e444a3440d859e077420689450e421db41a7863f153d1db623d876c881b000c206476d8dc60e1c3b6440d859e07744a4854f081a0d541a7910d12be0e1c1c98a450092286225ac9c70fad10360ee89490a9e0b3c4de893b221a0e1c1c989b10092267a167c1dd143e0f541678355081a2424437440d8866077450f83d5059e0d542068a8f08b31a7c33c85f3099212d45df82431aed10ce297887e881b0b3c1aa81dd143e0f5443789091e020b3c1aa8a1f07aa077422c867912d2103416f8f1b114e16cc0ec8f290f5d10360728a0b14410b3e0ee8a1f07aa0b3c780895a859f3c044f9826703ba26a450f83d5077e19e44dd886f0ffa1efc3ce89fb13fa19e436887d50ffa1e0c506869f1dc217cc264840d13ee0fd44138433177e35dc30d82ce93e7077450f83d51e0219e407289f313761ff41428e771d1619741f483f9063620b44fe49a9943e11644d48a4f85be226c45381d903760eac0658a4b8b663ca24d4ca1f03ba11641ea8f010cf203944d489f3128e282e7b4871a92b729e41aa89f291bb16cc46e445983ba1a7c4ad8a1f07aa3624780867908b20d545478a8d0d0e185c3fe89c78b561efc3e48db9191111664dd894713e6282c22c8a0c928b25141aa8349138d287e0ee80031495256e0ee895b07aa21bc29786791cea287a4adc1dd12b6292e495886e9493182406282bb0b85287e0728c8914160d545464a05948a0e1c4af482d820e215222cc6790da21f543ef87131f0a3bd44168459033107e630481f91dc127362d4860d139927ee29583f9117a251c32d8e7a93bb106c43749598d0e39b42f6c6790d461fa44ac8f3d0bd923f616488fc937b0e441a4893c93033d9479d4945928a26d243ac2051dfd1d6e3ad887492b71c84440493f92b621ba420cea710821fa2475c355069e29245258e0f14a12106420886e83f716dc0fd433b8b720cea39bc3811e89072e2ba81ca849f19ec39b413b849e04ec08f477b8a3a3ac22f6c96520ea296a26ec391070624fa134c5f304d1023630687d116aa023403a809309ba0e9c7f68673018205e437f404984be2b2c4758049002200542f6844f0ce637ec37f444f8fb63fb4227475b87220e0c4c0445b8d06116a26ec25f03260df482984a309b9116e3068c68886314bc3ad84b307ea15ec22d877b086124561648efa9083210448a49ab937a0e3c4d549d98de60e9c1e349779dc2175c7f143f38a5a0fcc4bb49d795c62a0a4e6c8271f9e224e30a90889077224c1ab883a9127224c1aa8848912f137c29a889692f715ac41c49778cf21b443f48f770d45254e29688c8876f1a7c1db494f929e2dc41c8895283f70c1c0fd497389be14d434e814d1fa1259e33c8aa08673326c76e8cf51b420ce213fd10f149509f613e827e92532954494495992ce41d452e495587220e0c4b9494999b63ebc4dd492b92920d541a4892a929341441a78a4e928b0d3c524492b8a5e2732494c9d1069226fa48ac91507220e3c4ac4915943e0e4c4b349098a5e29e20e8c1d10e9d23ae565804d16a923060e180ca834b038c0d246e78a5a21620a4c22903f63bdc80a81490dcd22be2968d369103000c851885912aa3b2213ec24304f9133e30484ce90ef0fe421b887690f70d5c4d048599fca0d5c1a78aaa8d231a4480042238f2a18f411148558a6a1c723b5c0490ed51a467e18af31f861a423c5c44301951dfe08d81290051027e5f3809e8edb27644ee89db0a9e275a3b3c34b158d1b8e4a48947128a153c4a146cf93f6356c5024691859228d2335c611016a0b6415d8a93052a11c4327465184020a12322c2311afe439231fc38712ed189680f89a48c3b0a3c42e45fb96020fe457b45cf8b9e263c1c38ad28beb12f473545f184be21ca2f1c67b1f3d173e1c6838113090126565804916a9008600780208b871b6c30040218042101c83645258a4a39ba2c8c029089a21622bbcd6d00f2030447580288ac316ac2e7453189523672292c67120d5103e7af87ce85b70b6c51a82db081d14362bc86151f0113d61fc8db3117913b61fc8ceb117913a61fc8d2a891f0de47a383ba84d713a424741f9984207e4013826a836316ec06081b100f235b2274c38507162b4a260c17b0ad213b4226855e895f03242c8448f945e0e0451a44658ef22ffc5d787c109e9115605a80b70c5906c606085fb0bea02ec0d8426b8b7209aa20fc3f7091d106e57f9100881f0e344ae43bd9c260ef470484231c090ef6214841f1c210c7643d829285c70b8c18e8b0282e314e40b8433f8c16104415e85fe863b0fcc1fb8af885c70fd41fb8af485b70e4c1c5898e855b37f463184251be90aa62d582858cf63c220fcc41b081e308406481f884d718246bd85fe842f00942b2844d13e9082e5b685671c5a00a20d8c5b91ada39e4316414787f221da097cde3047a36aa001cd090005017e097820d041e017a001c1d30005040637185c281db0e14681400383ba000a01dc53111f60f5c49540039d2e000c1ea8acd01da083401d889b15a2051c2f7403b80060f54076820d0076184c34e82fd159a1a1423d826b0202051c82c410180ea040469f414785fa1a147f082168203)) (q (ReplayFast.packedGroup 6 0x20ec2a781f90a6a02a21f1c57110710d0637a81bd12e508ae115834107aa4164397885103ba33721a0c22b03ba08ac34f883b0f4a37743e785f306820c7e707877a845713b417e831f041a1fe402786850d3a416438388ef04560f8c0018cdd122e03ec24b8e6520c113b63af876d0c221a7c3d287830f9e1e2c34f8e471bba0edc1fb8ea70fd21fc43de879b0f6e16cc30f8b3f09ba23a464a865b08760c5c79984ec8f9f1a7c2f740a9829a04ec02280a90f723b047f147a5829a14d477085ef12ee105c18387b9112e047460a478b85be229c0e683ab03b22ddc7f980ca8f071d7c3b6869f0a9e0b7c3b7c8a7039a0eac0ec80cb149617ba3b6c89b10751d7e34f85f28dc70d541c886e28a9f1a7c3bd8e470a9e3772386c25f0c7e1c32373c89f0a562262363c6351d0625ba27dc6a30fd21ef4644907912da0e1c8828a62862b1e6c3de8c890b8241e432d8391062a13ec4c942619e9e380413084430fd5190e3058e6b0bfe1044047800c8a6314c42ff455d888e00a22a8c60b0159140630585750c8609f21cfce7301ed0d660e980f684ff11547c3427d8892258a0c7c5ff04c21e2a0c0c60b0b163c7c59141778aea11240bb855c82e31dbc5fa413b804e376a08fcae5074d03de34f867b01ee047c09d894106a605c44e7834f069a306c1ac89e682e3047c07b813b06a61a7c4a0827d02e2338434f8859030214ac3c1855083033a9c3f487a503020d5c80e8f590fcd06065568a9d1daa2aba0b8c13b023e286c0b886e71d4d05c63f4869f128209f447c88830ed904ee1d4811f84fa140409d811f0276000c75387e90f4a1e6c07b868702e225247578181069e0d2449d818f137106063d2879b03020d54526895f031f1d7c0c78d30830326f44d7411f8006047a09dc27d00ba3adc0b8411f8d3e241a07bc27d01ee047c1d487e10e421da443181290c7e2d6410a411f84fa03dc08f80c389c20cd41f686830c161be430c8a27018605fc72f80e1030104de11e8c7e823f04ec07b827d026e1f8408f87210ed2218c5588b590efd04de0ee8949026e14ac0b8c27f0692443209bc27d01ee077409b413b81ee09f42b3860f0d6a219c2b3860f0d6a1994333813b0df22cfc2548c2e826f1b5442040f784fa112407b85090f9e1b1c1f485270af23a9c6b087e90c2a1ef47678b3e81ef04dc343827d0d3e25044e78eaf0fca139c07b839f0df104de001813706920d3c0b886870cf62c1c49d83871d5e1fdc4738cc4826f000c0b88949026e3c020b8c27d16da159c0b84791929e21ba3c1c357155d1db643d8a288a1b3afc28687e68e5719ec1028e2e89db29bc53584ed14d90d06261860b0c3e0d02384c25f091d030e27080c31d0d1b562b38e2d0c7d18ae309856d0daa1ad433486650c5502ae3098567089202ac33386650ab20b4459f81c30c461b6c5bb8c248cf32d7c449881e8c7f11243ed81930ce204ea315c25f08ea3fb465583a6826f2554502411f84be11cc09b811e89db14ac40344678c2a093465a427d84fa119c00184ec8a3b097c847862b091d12d64318f4e88cf1a7c13e81f903fa119c4a08eff096a273c107860d05fe11d437f825f0ed203e424782c31ad913b6276834d13c513b67e48aa889bb0fdc45744b58d3e25044a8834f18ad119e001827c88b30bfc12f86ff089e3d1c219c02503050d4e3b4886305fe21ca13ec94506a607e40fe827d07223bfa13ec1f903fa10cc13e8948886707e4219845b042510ce4758e0f136d0d4e650834906aa24f213ec68707ea14bc71841f983f209f41a9872b15b50fce48d838912d50d4e1a9827d03f21a7c22c435388660d4c13e83f3086619e44b58a8b096614bc69743f387e609f40fc803b11750fce219827d06a625ac540838d07e510ce233843304fa07e434f87091391119e0fc827d1316246c219867911761bd42bc803b15d63aa47c4443383f209f434f843308b30f544e4443383f209f44c5891b07e62b8213ec1f904fa10cc22c83d514d1116613e83d503f21164219c4b5086607e428e443384fa0f5423381f90d3e10cc723446788ce12d61ea827c89230fe427e446784fa00ec0fc8466807700ec77044679c1e3772218c39911b109f60fc869f04fa20440fc827d086211660688491009223244a98fdc886329a44ab876b12f909f60fc867904fa0d5c1d4834f15521f7c3bc87a10f820c94851810709da2162206c5431ca109f60fc83a90e421a7c7ac89410cf2259c3fb86151e2e09f41a689c311021834192831f023604a41788d6d059f0934710427d83f21c8433c89c510922754440835906da3ec44f3824d064a35ac3bf41f9859e10341ea81f921421d6a0fcc2cf081a077421881f907aa0d5453d8459152907e60ee840d07aa0b3c218869f0eda42841aa8a7b12d6288c03f86790d5a1cf413e824d1e9e21bc0fc887888630b3c0ee8f0114111036167800313010b3e167840d07aa10c4233835512ca0e1c8508a5a88cf26d41c8894288631034850840d03ba0b3c43f84dd07aa0d54413863f11da12dc2338387096a10c45314467859e10341ea84dd06aa077443f88270c7e23b425b84b512da10c623387d50fae1f743c887830f6e10c2233c8ed096e18cc77d8615058a090c124860d04a20a642338041187912d63438f850c2e12d231fc3d5220a23fa26ec40d07aa) (ReplayFast.packedGroup 6 0xcdc100867b20f21de473b873901a5049e74b801901862a444e08a2504022a6c164867b12e2330c83c87d50c6a245430a8a7d0c16049c53b82b10ef1049e74b801913820c9c1df835b0ea204dc772812681873a5c00c82131ff6030c350424b845203bc8088351021e2532061c1d30185034e3ea8729059209e431c828101a610ac37285d90495030e06180191d2e1b8c1df83270cda326c12686ce8dc7330c7be46cf9ff61a7433d82290ef2262439c8279129a1b2e0878a028d3b0894114466d9ff619ec19a82290cda0a142d4822513121de4369873904f20b2434e824d0c6a185465a8982844b28ec087895c81873a5c00c821301862a6c4e08a2505920804112850385ce140a112c0191d2e030c4e08a9b064e0efc1ad8751026e3b947398127944a0804164867b12e2330c0938e77177e38bc394842b044a092a061ce970032084c7fd80c30d430b9c34885038be6357a061c0191d2e3fec10986a103a60e9428185eb0672030c07284c91aed140e182869b0b66140c49046a180323a5c19a86788d3b0b2448a87f3132d19e67fd80b9845239dc08380b88cdb3fec1af885b10be26b44a687531e9608a4142803d021216b42d786c48c3b38042f745ed871e0c522dfc67b050a39dc32d83e914c244145448a670aab15ec3ec454f94fa2cfc544454987f20ee2159c67b056514362948434826f1a3430b89c70fae18d4121813685670e24159450b975e196c153443587ee210c25c8781106610d2232c67b08c913ee434828489ef19ec5ec44ed89be319c44544e98cf60fdc23244dd89ba341461c8c3689bb090c11c8247188513661c0838314ed12f630684bd054a07f414c829300fa09340cc84d919bd12f63a3874b1e2e1c4c66f8199049a01f47ae443b8cf613a220accc9080a141a1ffc67b1a560ee454c43c187ee0ee633d8e770ffa0c5c3df879d19f50ba62d582e8876f3ef4533839113090cde8508335866a28941c28a66866b0e3c1c18a2e846b0fdc11a431f860a11d20f0c3050612078404c8793088e248c0e542e9840a0a12134c4b904d1026e025809a85671a3430b877907821d62134c617104508d633d87fd0f3a1de43e085bf0cb623a2105cf0b123d07e65738389150d063e57983891535039670d8afb1619034630785c30db6063a05cc3e910a9006606880bb015e01d40078079003e006434f821501720f5441d831f03ae07e411a82e904d102e600c80d1001e007c10a807701723b741ea82b3066a003c00e801f042a07e4436820b10de0394373433583a602e218fc83506aa219205cc0d1017602e441d87e107721cba159c0d1066a02e44b9422b840a3d2c7f4822881a30344001822b03ba0342117cff1097908ae115822f0032084c0fc80d10d3e0acc850894f063e3eac072c67b0fee3a3c83c88090d420d5407286cf062e39dc14284f70b52196c4fe860b0cf10c7e00c90a1129e053434e86a10a4e084c0fc867b1de215e44018f0f0c2a0e548328b3e862b081411442b38456034400c90a10f2108be00c803a8457074c06840e586aa142c11480e5040a14ac4d342298cf63c8a068c0190146006401d8ddd04520344764422983aa006401d83b710de3504519403b80760f8c65b830704523f8a01dce7311961a7401d81f90e620d020d2c61504a1052641b884f029106063148cb4812318242e140198032000c00c80910227337439740a987a239bc6778770812300643fc83d5041a046c02782fd0d0a416407d884a803300640ee809103a60062048c0a9003208ac08981f90c26072404881810e0e40640e68821083238a42548336830307e4048861303921a6c1d688b71041024630981c90d36073414c82930122025c117884482270064054845702260b7414181cd0c5243ba089c22b003202a40898457029a362c6928ba50a4e0604309869b039a07640d28ebb20322344117c8b71c05069634d83ab116e032a0c0c01903fa42a4371868712b20acc2f64113808a07e43098cc10ae207241ff843a808b3b8420b8535029a362c22b8045005208a442240a98032074c054801903f2184c11783a5075a044c309822f0392053414c82930122025c67a87451fc619b446182090f72060420a876081530c5400c81fd0152149c0e981a48153115c05443159ce63b8437a83e3207604ec0fc41a58d0e1a8c3f48019062a13ea00cc22b003220ec0a6831f0a7206fc6ee852d07ee302c70581a51ace01440138417113906960d28160837f06fc2b5843b908a08a4445431f8d3e391c00c852f063e377442187fa863f1a7c723883b0d06137c37a857918ce152465b877a803308ac00c8539107602a418f861103aa13740fc431f803214e441d80a90d3e10ec7398017063e377221dc01912f613b428686890a9e3acc3f487bd0875153e4a98ef48a1b26344eb852d188913b633d83f71192275c542886f0c2e10a441144dd8c3a3baa21dc91f131a3aba00cc69f09ba39cc723854f1bba184c04c852b09da3a9c3f486cb0f7a1e6c32d83f7087632540fe8107003113b626e8e730a9e02642ba86131bba20ec0c5822b04ce005c09d80a902be35d465983f7102a1554637835706aa20cc53a44dd8d3e391c276861307c6377429583f71d4e1fa43de879b09ba23a427f865b087607f418b822f072a143479b422f8e0e4064183822e89db))) (q (q (ReplayFast.packedGroup 6 0x10c29789ab10dd010e74b800b1425007e67f8fc48033127c18c400f8cfa19fc540400b8016010c00f800f07aa08541e88043003e3a5c00c89310016003c1ea821510c204dc49b889b10263374054408587ee178a021c00b0d0a010c04287f907aa083c10680fb122e053439788ef20b2105c7328f410e6901162dc8044810b028c0054045920217c2021c00300173a5c00c800b10c222b41a888f703ba006474b800b115a21841a888f708ae22b443082030086074c44d88ad00ee3b74470838310c2080c05c80448087249c05e80af126e17cc26884b91aed002e00581d501a2006474b8085001619ec0ee8a771b26010c06d8a8707ee1ab415383ff0eca197459b8f4f059e299a06dc0d10246010e74b8019001602140ee8d93138219ec2f98a9b136604dc54c869b037e2a1c86883f70a161ff415387d50a4e1e742d4865b0c6a13f430a814d020e177c2f0804302c1034600581d500323a5c04289c1144a0804109800b0cf625c466180db14ee0b1c3f98a7d0a06034465d8a86810b002c0ea80191d2e036c6c9810b010a03d4091c6112196002a07ac08500323a5c06d8d931bbe17cc07a810b8782406a07ac00b1d2e19ec07a877b07ea1f7c3bc82a70f2e1b4c4e640f5837e0f8a042c0191d2e036c0618b191b26021400c8e9701b6030c6c9800b0ad614f411540d18a7a15ac341860f09860ff47758ff903b621740098023060e17bc42780d102910216042901a81b7077400540178cf61fda005c10b0016036c0b28e97002e006409180db1ce62a1c53384d90216002c07a85871f56142a06dc0170016042c09e80191d2e005c723812314ce364c4b88a770216002c06d8a87024e2a240558e910ef5049e1cc857b1daa059c38740db80323a5c00b812314ee299c1cc897100161bd477085350f4a036c252812707da103a093ca891ae2059c69d4123824e042c005812302cb0c1459b825f0dfe11d40bd905d207a3b0401385bb04aa113a091c127002e3a5c085800b0032378473980f50ef6152480d40f5829a02ac091903101ea0afc4618a4882470534308872320324194183830903c2308c0e58e0102461f8a093c0170016042c093813d860a2cdc12f847507623d5c82e903d1d82004c011870d1595049e00c8e97002e364c08581270496006474b80170216049c6c980b8824f2c646c9867b04060c5c4f789e1073212f4162877482173a5c00b800b0032042c4e08a25040229dc1638a470cf60a1471785ab049a3d3c54c410b8016005c74b81270032030c7fd8a47021604f430483051d2e006483c8f4b050a202482e8707072a21a467a826105c5042e00b8e9700160064523813d0c12006474b80c31ff619ec83c85ed1e961ab4142880906221d94085835107ee2b9a09ece73024f006474b80171ff6291c05c824a818726b41a88a34802f002c74b8019002e030c4e08a250402074c5128a910cf625c466187df050a1ea42d4865b0b562a647008f4f0c3e10dc126881f0e36153a00bc1d300163a5c00c801701870b7c3b78ad0810b043c18a40178dc63fec00b804519360e9412683c7058a1cac34e40458dc63fec11482851cee16ac02282e31c023d3c30f844304e62334272874520310116582810f1335005e371867880173a5c00c800b1536270400b8e73150e011454840179d2e00640058a91002e364c4d984f71535005e0e98016808b3eac21a4017a1423a5c00c800b1536270433d83b7002e2a1c0228243197501165ec8a90802f00640058e97153625c454883b71382030c33d8bd9048614d42df400b8186002c02280171d2e00640428e7303f20c146ef812702f61bfa093ce970712391c00c900d0ded02161828085040641e4404860d08ea097c1ca84fa810b39cc74b80190782280a00bce97008a002c0618019010a378433d86d10d5a1f7c40487650f52005c11482851cee041c188865b07d21834085835115ce0fe43bd809909de1e4c574410b93de27842188e20802f37840fe820314060ee400b83f90ef50216739800a808b074c005c00b008a3a5c72380191b2619ec12587790ffa080c3e0879d02c9011674b800b0032377c6c980c30cf6011472380cd0da21dec3ea86331df618541628fb10c1a097c468404580323a5c58c8e970032364c33d86ad0eca011410180b8808b3a5c00c89ef13c20acc17a8e2118e2285412681670f4a14d45038045081e07ec1fe400ba1423a5c00c8085076e002c50b89890213080c114400b9d2e0064042867b076e1ff43ce87790f82002c4cb84f91329002e74b80190cf60edc3bc87c10da2202419381270a860654101845d045239dc32a85ad0b5e043c08581091602242c487800b0d8a15f43c686fb087e04f40a685f305c6112468f41959d2e006433d83b70ffa1e743bc87c1141e059627c8a02824f19ec3ef87a90ef21f04093820308ba08a432d810f16022b5c2aa8afc824f283c5018a071daa2782042c0c31d2e006404280b9220a0eda069c3a506721a6c49040859d2e0efc00c832704060c4c18b8a1706be25343a987551e26021488289e0810b19ec35687150da21f541018a0f10be216c103826701a62efc31a8efb096212ec30d86ed010a05940ca40d3858a07f4306829900fa0662061ce970032084c0618a9b138228941648201024e140c0c58e97003228944e08327026e) (ReplayFast.packedGroup 6 0x267c4d08345134908b60098e630461060619b801383e2004c8498d7f058243bc0a281f11c6a0cb41f88f5900263b0c6e78dbb030209b4656804b1ef5004e71a9017028a07c419683f11eb2090c8198013045a02d40c082910e4a2ef419241818c4a26b2009d095002606020a2c3391c6a05147618243a1ca38ca0c0c027076505160f883391c6a0cb41f881451afe0d74123824306b505160f883391c6a0cb41f8818106b6090c1ae8f73028a050c642435d9c6a0d744e4414583e20ce471a832d07e2424c7b982c118c640244b090ef059205121aed0171ac603dc804435b83e238d419683f118b2373c7b99009202e08be07b89c8830307c419c8e35065a0fc412482471bce36d46e78d5d0a96174480490931bd20d5c1a780bb016a031435c8a9d0302181c8778de506d22ac41178d3286730d0419c8249048e0cdc6ae43419cc6363a19cc3391cc608c41198013016a395a19ccc59048630fc19bce631afd0cb61da8ec50e410c9e005832715760cb44fe4327864e2b7a196c003068e29fa193cabb069627f2089ca910226283a18cc77f06410c5e05a82b722390c462cf90208613150c71f430784ea074217ecb6b0d690bd61c083f902ed0b86005835913010b3e005835884f3002c42c4273942a09cc13c8af08567002c257425784ae0a52140c17f0b2109ce139800b05022b1a158c68f07423872156c67b11f90a061a38a1484fb31ec532427980161d9a139c003153109a6384847505861a2a031c0631e9d095600589c8844719fc79a410182022f8a103c2550b4e3bac6848b89044502e615682070171088e111840117c502a617f80a8844710042f785d3044509960058dc884c325e40878abc84ab2e24125c1dd01a108be2ab90a684571ddc041420b865a2392103c42f084e37ca0fdd0cf03f643347fd8a2483f7284c8668a4083f303dc7fd911283c31b8c661897083b734742fa85048387185c3478e270f8e25bc1958560837f002c1da416594fa0d1c55c411980160ea2068c00b1c69032665c8a2a816327bc1cc89e080eb01d403d847c810f2f8c0438794815b002c51c4063842635bc05880ad009e000c0f5857f0ed209943118062816335bc05681d5009e07ac3b482650192182460f84ca815b02d44318c5a810b0e9c1bd402b91aa11240588ac91c022b1c056897901a228ac1c98119158a16ac09180850bc62af41f484e10055046608c8abd158a0216056897901a228ac1c980b1159211247008ac70b56048c0424119815a25e40688a2b072602c456484491c022b1c28483e9158a16ac09185e281a302c456488d5015502b60588ac90c16235460f8a57015628ac05687e515821404553838305ea11240588ac91c022b1c56285ab0d1a048c479881b0bc61ec426a83e909e6163a058c62f01a225e408c81650892182c46a8fff016219942c28583045e190a056c0ad1579046608c8ac1158a06fc68c8abc837f18bc068855112f103465648ac50892062c27381db0c321be40df857907d2070c48f824d06ba2b1c2d9864b0d32034412f826306ee05fc7c58a2b111e1a140918abd020a295c857888c81a318640b188d5154e2db40688487002220f452b41db8cf623543e087bf0ef2392c1c38a2b0c7e2a9a0e1c411158a16cc563820b1a1906fe30c86f9038615e4224860b11aa11047438793095603840658f551d0a2b1a09ec393027a119c71741958dfe19cc3ed41778cf641e42f186ad101219743b282cf10d105962b4860b089209f42a68c770cce19c42cb8642829b19a41bf4149a0fa18da09ec393003d048e10089d2816305dc05841198c2a185c7c98ac6821715c40858a0e82270d1c560410b9b8a2a441a3800b1581036e06280b305d9034e14582e6817331742118c608153123c15a83f08077416c1bd400f893a18b2005c00f0016044c001800b801e002c452885706aa3a5c497400f801e0bf4342803b1fc223bc48b8ca280773294007c00b001e1a5c01d80a38146315201dc1dd001f002c05481d3001602a4007803b15a2229c1d583ad01a6139c74b81d9019617bc2c484190ec1003e005800f0153028c74b8c54801f002c08c80d30152003c74b80db2142106c005875b10de1b4458887d504d23a4468a8b0f01722be2069c00b0232042c069411993463a5c58540d381a6002c74b841b0016003c3ad811881b7036c581411990de2c2456c89991606135c2aa410b839a25ca07dc91b07e6262a07ac4d91bc2299a01dc00b01ea028c0ee803a81eb00ec0ee800b0d2e315205cc6151f25010e62f86bc807702e401d804281b727fc1aa8a8081a3159c22489f48173010c297800b0146074c005893e814704641ab835514e1010e74b800b16163a5c0058a9700860d440518e97001629048668aef21422b640548b030172074c4cc40b994820e3c33f810f05c102960258f2c8147028c0058e97008622c454b8a4116120d441c7857b15de0d04581841b1d3e2be430790a115b202e405289988173043c3778ed48147028c74b800b162102a634185650151029626b8f3f1d3a38e41f480a48147002c05180b906aa2a2c05c852f0972028c1aa800b14463a9c164843c81733a5c0058b0b01463a5c00584b911622a5c7dc8a40815313b441c40a3814602a401dce9700162a2c51e838f00762772054c0a31d2e002c58540a38016)) (q (ReplayFast.packedGroup 6 0x3e9a02ac055153506be01889868353002c80941a18b6606c20c4c537142e06244f681998016387a0c4ce97000601860308a1682ef31941208d9082e705dc6a58c8f0e1205cc23a417784be19a43f7870882e7188c335416f83420bba0b5c5ab0c2e2024405880d0f7a1f242e6416582ca3a5c54841658d3e05045454145801625220a0c00b06b22e3a09ec2d904ad04c633f8f4c8247002c1a38ac8822f2bcc009830f003e285a08acef30e410446005811114be04544ed411182222a8a08ac003159e0d2c5514111868e276a086cbf708422fba082c2a500162a9a03cc0791455040e0f88ec5052503ce1a38a88813705944fc408b84c2295a00fc34b00350036280800d0ace183c382801f0892022c6b7872d143a183c04d8cb308ed026e3078cb3013611fa006c00d0117183c2b384490a4a32645ac84110c060a040be86710c461b6c5bb85590116076a03cc1231589018e34c86950bdd0036224860f0ace1ad400f860f0ace199c342868318a20b444b1855902fe0dd40318d1d08fe12fc26381051c061e14006864d0cca198c33486810d0a17bc6fc85190a1e0d0c0e081fb03f22602031c66705a20dd42b3896318a201e403184c3097e131c61781de814b1a0434280d080c7199c4b1801f0ace1a043078d3d01be017e30e8652803f26745e5863e8037002c562800b14ae274c00f8a2b0036017c55382ff008a1da202fc0030016006c4bc83870cf6235455b806315920b340798ab90c2622a455e805f121a02945df8ac10faa0fa4255856d0c6a3dc42408615012e111c7d8881c81e7002c55b82cd070e19ec803406380162adc00d8979070e0d8c33d88d500c62ae43fb8f1701e62af409690a30642083c33a82f10f9a31c410b8167157d03ce1fc80a480c7002c55b801b12f21a1446a88a9157a017c59c8ac080bf002c09380d6803719ec00588d5024a31e402f87690cea0c0c553860d0036072c2ba809903a611140d48ab71d96058c2bc87368037002c0928769154e405c0fe8ab903a62adc804838105ea05dc55e83e90035007e00589d304ce018c564813704e616cc0798979024a04c43b48abd154e0e1400f40f38592048c33d82ad027a2ae2031c00b0cf6274c031897901e62af423d8e9b156e2a9c80482c70ee903ce1c9800b024632ea031c00b0246099c09290170ed22a9c1c282850b56018c139401f8592048c33d801f1cee38bc30a83f9049a32d455c40d780562afa069c629211d029633d8e770fbe0a9c0fe87a10a8d02060058e3321a60f1a030c00b1251015654a804f859e1a7c009c00b1109001e03080131b1a001c0a280d30472396c6b140079a1201540308cd700263634027830f18c6001c0178161021a079469c806f01e6035c0408dcf1e0e1b5c36c8ed30e320454052832506420a1c1078dbb0f9a0f243da40a59e5a02940268d631bda078c78286c281030c3c06b81b901d2020417282e70f0a3ce405083230c1e19cc2e140d799ae34e4079802f195a0e746a1408184ce0c9479c8cad073a040a003c06500c2004c0408145000d020602a83210ce60c94032804f061e004c7ac82411a9a33346d680e902e60584086816b193a033c04082670516083c01a8ab51a4e06243a085ee81030b9c746864918d5001e02a832106020bc40c5804f061e01840098f5917be363466b802f01ae373c14f8f070dae1b647728f131da6044408b800709b603cc10f82211a720cc40ce8cad0206020413382771b760af42e48dfe81af015419086751d42004c03081d5009e3d6466b802f1b1a0bc4192818b061e0b140748cbd1b76035c198816b195a1d3c08181410dba09c44f289e90eae356c1b0416b864a012c144816c828300bc5ef874f02061b5c36c826707163b9476986fd1952044408b8dff09b6172206bcf59138627143c383810e3e0f0c769877302221d740798c7080ab0494030804f00aa3d6406b815b18c5035e0308013009e01547ac8d8d0282035c6e74141809e01547ac810700c2004c162814f02de32346858d39138a25d449e8e61078639f43b986dd0e221d3c0cc411b8d3e08ba06bc0d5053e053c0b78d0b10d634e202ac061002601540a78c8d024a2e241178ab681a7363411e8dce80ab004c02a815b1a99015672c804f00c2004c88a81450236053c092909700aa035c62682471aa6034c6d640d78472090461f8c8501a70dac32488a101a6393a02ac0e900aa08e41208c3f186a321479c81730282306202ac0e9069636a46268d2719ee035c02a806f035e39846d68eed02e60abc6d74141835e01bc1a582ab0482321c6158c81091605020a2cd8d0482318a027c7690e42013c679806180263ff41da81450e4206040308ef31a9901861da81450ed2053c1da814505fe31e43b48061008b01144894061828a0ed474d82ff038a1da42478c791ffa1c847798061058621cc0c0804f095e004c10a865f03de2cfc26689f102d622e4318832f13a101861da814505fe31e43b481c510e6123c74d8ffd0e4206041b18013222a22842b18b39014227c42008dbf1baa345c6cc8cb1065e01820e2cffd095e1eba0c0c57f0151024e0498294828b2e2406840138026051476c82bf07761aa42eb81c4828b004c0c08ccb0302004c1a0814503e208b481982430d4e1aac349854b1f6208c2116c1451eb208b40f88fb68487) (ReplayFast.packedGroup 6 0x22b400f818b0142052c5bf83fd19820fa40ee8165029a0dbc070414d952e23c40f081fb1ced052e0ee801f01c60d1c0358b89069e2a1c26b81651f562a5c0a288e90f3e1f044158a2515a20426286805481430774071834f00d62e2404d834702ca12cc00f818b0af60dbc533810900da02840f0814b169636945a8414b8af6164a084c4b30212203c3db8e66821315ec3478a650d760e5430a905281c701ac08c8b890016038c0e9897881c72e2400d800b158a080c0c5839101c6041c67e826081c7006c1c8801b00160424562406b9d2e052c1a3853901c60d54035801f001617cc2f78ac50a6a2af426b88e90f323804747843719c9052e29c852700d6059429a8145803e04642f985ef152e2a1c1fb8e01086e334a035c527023205145688e9702962a5c5128535150e0fdc4158da700d5052e08c8e97028a2b44005834714560e3c56285270a6a311455e41459d2e046400580df028a0d1c54b85390226143429a8a86828b046400581450a72044a0a2c11900162b1428685351579038e00581451581007e0a5834f003e000c74b80e28297002c0a58e97157d052e005801f06aa000c526401f8016052c55683571d2e007a0a5c14b069e0d2c74a8ae882970d3c1a5869515d1050600583550692272a099c5fd08f1048e1ef83e70bc9047e08f88050246171c568800703ba1a9450784b90c2e36ac13f8db08247002c08f880502461a944e94123900a047c568800706561a940b58a12823f000c4028ad103ba002c49581450d12001c35187f10f6e12e42ca40fb8232274a079c6cb1381038e00580f3157d03860058aa714ce0d1c4f0409b8016026a06fc0550246001a051c0a307ee0992039c49b118100460c28183002209c2038c67d0d5901be001801c80db29f44b8807f144901ae5438d371511005e005806d00d6005c1ab883e80db005c1a6806b80d6000c005801706b2231c1a488a280d7005c00588b5069e211a00bc0171d2e23d400f885e80bb06843ed4017802e14dc0358831002e0384443806d1156017442f890300de182449a82ad125901be0708887002e01b4455806b106201c41c9806f00e61c14513856b1232243c1b2867d1c6d01b6187819b01c2221c038806b1062005c037807300da1ad4513856b1232243c1b287a309e101c603680710d0a1abc34188ab121e24b406f873b10f903860358831002e01b4038845b0c1a243c06f876301c2237c0ed825f01c6289c342814d167622ac0bf8133021e2d6a071c903106201bc039806d12320d943d5871509e222ac22c876b0b5207f449683f908bd03860358831002e01bc036807106c60e1c13d837106e622ac1ca82fb0d0a234c51383d50ff2061c1e38f390506324206fc06b1062005c037807300da1c4c3d484f106ca22ac6208918819b3fb4042c60d04be047a035c1d7002f005c0358e9701be237c066807300de2464042890f06ca1ea440790a111a629941ca80e111563f1c17f83f11af21da40f88da1178641243d340e180e601bc00b806b1d2e2464042890f06ca1ea440780cd01be237c85088d30d1e1aec30a8a65072a414c443806f071e1e3a06fc07300de005c74b8919010a243c1b287ab0eca09ec07140cd802e01ac74b857b1231021600b806b1d2e11ec455867f123201bc03986f11d1e39cc41883910fed01ae74b8924802f3a5c00188ab019a20c4492806b002e13040bd85011206066c042893507c21e5c098888704be023437f8d3500961eca042c17b0ad201ac037807300da01c435a8e550cd22e045c58b35094202142fe80df01c2193a00bc92d000622ac46f827b07063c5c00b40cd819a038e00188aa819b19fc1c880e3110e1ab439e80cc81c70e4433f80fb121e1fd407140fb80de01b442640e3924a01cc0368bdd126a0f4c481806f00e21b5424388de819b01b4038887d125902fe44d866081730bfc13440ad80160d6405c869f0d0e02b413281410a56334205cc0ad00160d6413c852d001603dc80b81fd015a0d6420f8278815b002c1cf40a7819a007600e812d01a100ee1eb840a803b215429a88531ce6137c00e804701c6055420a81df07ae06f4291401d90a639cc4508a2d183a21545b28e99017e14d400e81a30016137c05381610776060c2c5833d04ee10541eb851b1b8219bc190803b01f61dec0568e7f029602e20d1ce7303460a7442a42778a6a137c00a89eb112e1acc48e4271905e10cc1be426d9e920a6207dcd9301ee03ea12bc07b0ab9091e2d5865084870e3c174422f80a61052116c401080e013446d42218b66174c72885fe843f16cc1f285fd0bc9007600e90ba842f3b646c783c68287050c2f94215848a0c1a0f2c3f703c907e60298b4683cb079462982411af9079611e8640838b09cc005835901590076011801d07fa3dfa0b5c16b12dd06662bd8fbe80c30e847dd4007800e3a5c0304189800e07144df40078332041c0968a0103122834294800313da001c4a5838d18e628420ccc199142e0624506800313da001c4a5838d064a0c840fe866f0a7e280429484e91421001e0cc8a170a66000c4f6800b13a2066450b8fc713be0e5c0c48a0d140214a429d80068333066400189ec83c7002c78e401f86a2007a08dc00b0235076e22d862a812339bc04841cb801625020e2c00b19d10706075831082330b8408c41b18016)))) (q (q (q (ReplayFast.packedGroup 6 0x34b2067c00f0d0610b42138be517921004237824508a20c1c5a240518d621abc07490fb00a23ecc17e403f801e03540678b3c806300c4592803f16350456468821280a7014c00786830d5e1a14109813b04a61024237826c81f71a141098457001e199433186810016004406881191a2203ec50985f3023e17840e240ff8d021a0c34280a281f7003c43840e9885a2fba018c03300622e52052cf9501fd00e60fd8b9e801f002c0528867014a0734074800f0cca198c34080390832032c37985f3062d00e6331800b001e19945d488191e4a17947b08cd8801f00e434085e9022a1a04007827300720b14008800b0d021a1406f80fb0386185c3e94115801e1a04062400f8d021a14007800b038a2002007c66500721abc82286e1001e17f46098cf5176e172c6108bf6801f00e433286af208a198c33385311b3a17fc00784a71a5a146c0ac870282131a042f7403980721a0434282130bde2e8c081c11903f503fe2158bee81fb2c7459385cb1665039e341842b084a2f9400283d91ace2d8a070c259208a3d72042c0850b663fb206dc30b1e5d028629680a0818b004450940bb95b2081453340b5996608b202bc1b500ad02be31e81328157295c10e89c0815300444f240a18a5e0c9a04dc6831ce207e410c8506812306741474017802e06ba040c0170d9101fe00b821a80b3005c02c4057802e015a034c0170d8900ae22a800f093a17747f8401f8022002c690401180d2000c03480110016191403f80bb044e007c33985b50631007e015834f069601fc74b800b002207c4034832d07e2007c57982c10c8a32d4877808115de2b741358691131e19ec7eb81d515d9020665a90ef01222bba03fc0690022002c84990e880d743b4139406980d601fc0688069002202042db81f3111d01ae035807f9c4a01a6050801f00d23a5c02a406980d2077405081651d2e00ac1a780a1013501a601580a1069e0d2c53b80690142007c015834b00fd01a6349854100d1026e543850d152d024656e82ad146901fe53a8a73026e29c2034c01f00560d2c0508a7514d629c4286816480cb00d41d9820d103900d61078cd48023007c74b85f3003e00ac008823d04720cac01a806500d205dc72d8dd080d3007c008823900560cac01a8065065e08f403488051a02054403f80ff042101fe008802b00d2007c11c832b006a01944028ef300d2004440280e7025e02bc11e802b065e34045ea801f04720cac01a8065043a0d3c0ac86a51bce09cc21186991d4a376428b8db680d3007c01a82ea80cb36145c28d65056a3af201ac02b00220cbc11c8035170a0554678403580560044197823d006a0a0c40281551a0100d601a80b5006a00ac008832f047a002c03280911da220140a88d0080cb00d40158011065608f400f820b02ee37440a88c8b06420adc33988b2806b00ac008832f048208f401a8d011cb630b201ac03502aa201201ac3c500560044195820b02aa05da008c01f00560d3c050807f00ca092467c8805176a2edc05480ab041603a40dc814f0746333c062826705ae0a2c14486b5193e033c01a8d2901fa067c84b806921be1a9400883f10412059402a8971013606447eb40c580fe019467c8213000602a2055c07f00ca20141e280a980fe0194402801f0016036c7fb807f00ca33e4402801f05ce0a0c015834f0696028400581770d4a29dc054900880ff01fc05580b58d4a0342055c07f189e00ac00580ab00fe313c015834f001605443b486a5076a40246c840ab84160ed47fe811480ff07646278ef3021101ae015834f04e6007c0508055026e2a5a00fc06b00063a5c035801f025a428c670801d008b3fac42a401f80d63a5c015834f06961a14005807f008a158c00f80ab05fe05ca055cae709ae184457783f70d1e0ed48048ad305f62ce46a58add0802263c1278def117e09cc03181430af2088470081f1043e355a022c07f00d63a5c015834f06962bbc57383f711ee002c7d68aed008a0ed4804827d003e02d41928321041e08341818611015615dc200861f0bde37ba05ac1250b9e3112022c2ff0ed23f1c022407f80d63a5c015834f06962bbc57383f7146a20ac3dd87c31e2e1c4c3d0807f1f5a13fc62281070ed209aa03fc02b06963a5c1a78a3500d6075416d898f016a2b4c17f87690e42134c08381291ade2b741bf807f032d02d6015903902c6059c619801e81230ed47fe818080d700ac050834f069601ac74b8a7680d702440358e970bdd01ae01580a100d60d3c00585e7152e02d409d821317ba0b7c6888a8719663dcc0f240b580560d3c2f380a1152e01ac05a8a250c3e38047c9843701360fd426287c30f2e3ba40e98970816b002c45382df0c222f0408186e909b9024600588dd001603840f88233046202d406281f5012104265c28d8500560f140aa820a81c300ac050834f0696038456882131d2e07ec781827281c31a9453b40a186aa0282015c0e10a6e0424005802b0232295a084c0e1061e042400d81d50006046a084c53701c33a5c015801b01c600ac07040e380060462015c3550055038612a80ad0035028674b802b868e002c0d8830f01c6074c4bc8391158a080c0158eff157101ae0358b8901c60d1c1a780a112e239cc5c481d71f5605945438a97028a0fdc6058e0b1b2e30a408440a180d62e24071834f068e) (ReplayFast.packedGroup 6 0x2600280e900120014028800f0d5e138c3278b2b084610a459385131649002600285270016000400786b10d021a0c35786850b3e07040d48fa90042294c1e3832f019d00160008051001e00145968027164e0024592841d07962cc4595849b0c7a144487f8b17002203fc1e3815d051a03ec58a82bf163e00f40788b1d01fa079a004c00500121a042f78b308013001400f80110011007e2e386830802003c590800100a21abc342846f009a04fc271864f1656101c59484a90c4e175406c848502762c7458d807f03560cca004c683080211440028685001204ec65940099626003c59080510c5e2c6c77782a30c3e2cca002c001001e1a0c00484a5003e009c5e88beb08023e541eb8e4908a22d3c6598005060e2e7a013c50f0001007e0048001001e007c2878bd0803f002421580270002014406a801f0986143c605863d181a0a8c28c8b7b005a308439985d7171a21ac5d9402d80020024215802700a2007c2878c0b0c7a303415184510d022ff41e685ef00a218bc2e38412804f00042878c02803f070400040098002002400b842b084207045f940178d06100400081c10265002600b801f001e10845e48051021a10ac5f9863d17f20a8c3178011001e10845e4803300120efc07f401f803e043434186af0d6200840008051001e04cc5e38be50b36131c06a863d17e21444151849316e606b45c38073004e091411f8b9517560ae408a4027801e2f1c028863d17e20a8c22880010c5e009c0188b9500123bbc1df80911685009e0078bc700a218f45f882a301aa000431786830d0a009c5a1804b005a099c04c82d3112a1d0c5b08f191a8d00b60258888804f1ac4357807d0e6611fa00bc451001e1a0c342801717ea2f24013846f168a00b40e8826704ea38ac5cb402d801e2f241228053172d009e0078bc901aa1a0c35786b10042000402884e30c9e14445ba802d08fa01342038027005e2eb411f8b8317ae037435b402f85824312016c0e717e5005e3418f7f00021094017859d0d063dfc212802f08a200040078511002e2f3c5bc802d17f60f6409f8cb3169a08545ce402d884a003c5e780510d5e193c27186831efe1ac40108437091a11f408485d5005a2ec40d58058805b000425480510d62199c313858b0196003404789f4802f1a0c35786b100423dfc212802f00021444028800f098e118c237803f005a19345ea8b7d18021adc2468be1054206cc00b8053174500b6000849b00a219a4016800d2092162a016c0011c8a11bc01f84630d063dfc3588451001e199c2a189f5031600dc5e68b49005a020c3728f1907d6014c5cd40378d0212341e784390f121df402d85c70bdd00be228800100a2003c35886630cce300c5e884c308c611bc06a8bfd169e00b429081c70a8600344fa8439031608aa00fc171085a2eea002c245025e175c5d14001800200140ee814f03a6055c00886810d061a1408c894d206a03cc5b440058d06014400280370002007c017840102ae053c5f58fb316c100be02880050002003c34086830d0a130c0d4802f02ae2f42017c6830d021a140028051098606a426380370002007c00880d508a2055c0dc814f17d62da40ef846f005e351c0c58367169d007e07f8033001643dc008862f077e055c00f80090536294a00fc00f085a2f42000c037000a0144317800f0cc6199c28f8d2d0932019c0008033002243fc07f83bf078e07640e680fb02ba032c14d82bf00122dbc5d38b5d177206d409c8edb02d1002606a8d228003014400280370cc6199c28f8d2d00ce1264007800900022f1a004c683003e1002000c0d50022002c5b981b5104a2eac0048bf10546125402b80010101007e0288005098e198c333851f1a5a14e487f84990d621a0434284630ab2034408c81d3039a276400f40678932003c3418bd30022346c228806717da3e541eb8cb316a60c1c5d040678d0a00440078bd301aa18bc34086830066019c60786df0c7a1b3460882a305aa0efc05140378cc6199c052851f014a2cbc0028d2d0a72126458b81b50d021a0c34290ff02ba1ffc58a845102721bec3808f131d9a00dc59280a301d6004400783c7039a03ec0658b1f057e312458e4037801e2c843418f9507ae32cc5898037163502960ab80a51659001608d8129000a2c5c0e78b2c800b003c02884e30d5e193c0948135023604dc6018153000a2d9a09bc00f00a2138c357864f025204d408d86630cce109421581370a26125c0028b62826f2fac28a8132826b2de469685130e2d04ce5f28be9084a2c92094c13500a2003c357864f09c61a0469685d30bdd046e33186670a4e046c09a851e81b3003c06c411b823604a206cd11f01b22c82094c051165604a47d98b668253003c357864f09c6198c3338bdb0a26125a08dc42f01d32c5c052cfb3029e2c52028c68100a2029408d80e90be6301a074c6810be62442052c681014a17cc59840a58d02014409485f3180e0294074412f825e04cc58d823f172104ce1228236825f003c5908b9304762e9a08ac00f0d5e1a140f48114809f013c7fa412980a21a042f98702823f004400340fb81d61eba074cba3001e1a0435786850532040a028c0fb0d0203a42f98050819f0afc58e405196622e8c6058051019d00262ed844b001103a60ab80e88237336459840e981d61cfc2d284d10932)) (q (ReplayFast.packedGroup 6 0x15ac0398114810705ec0e7819f005e024c21d819080d716ac33d81d10aea15bc2b9806b01060444071868d0af6135c66384f50f76041c71387f902d61afa041c67b0b5601ac041814d02fe0e0477a408381060216756816a81071a3433d8e1d1f1e0e0440480a90f7a331a035c145026e03a409c84d70af60e643468d1305f63ab40a1401980323f1c068404d8022028a01fc30f0225009e00180dc8033015c0ea800b007e006402680e50119006634c85b30c12009c7a78e010c3e01ac0f881230b0200646fc403f9f8e002c04280c503220334013803f015639cc0418d9702e617bc6cd40cd80ae002c04181911f8e040c10980c5010a17ac6aa80ab848602aa063c4df13d616c205ec617032102e61a280fa811f03f425c80fe811b000c2f984c90206084c6bb408580ae0044060407b886e069203bc1a908a501ae0e8803280af015c03581d100b101ae062867b00d601dc12f81950dfe0df403d867305fe0e5401b8489019a061c07b8615033101de026862f00d6183412f81950dfe19841be8673060a3fb424480cd0b020b0c2fb83df1a8a33b2035c03d00ee0374005857b02ea058c306825f010a064c82984370c2a1bc47ec87a900d6203c35d868d0d1e064408d8ae501a5021605e8077001605d404280591fee05ba042c395018a023404281fd032231f406f4077801605e403b82ff04de02e40478474817b058c02f80bd029a15ec01b8b370326414c0c884370c2a1a346e186f0817b017c01b81ad20a60c7c06e86151f063f6403540b7827a04e200cc0c7016e02f400c41f58c2e001a0f9c3f70189077e126802121e101fe03f81d7000614dc00880f381e604d203fc10710a5008e0ed802f067e077c03f8023217907a6700819083cf00bc0f2c1c70011078e77a819083c3150c2c540098ab600220efc55f0011076e224800882fb05f400441d9889a00220e9c553001107462b48008839f159400441c789ce0022042c3d10109071633f8fda81c3183407040d387a2034a089c00b0225070e34c8aa4817f183405f4155802205520e0c6170d8d06fe3468190810315e42bd808083770c3c13241b9862a03120dac749027e0bcc1c881b3863606c610280c4835f0d140f141ad806e11ca0d5c0110149068e00880ce833b04641d080e2827b0d140a140eb81ce0d140a940dd802202b205ac13f040a0502057c05f0039024e00880ca807b004408a403780be06ec01b800b1fed00de02f81bf006e06ec02f803d03be0374177403d9026017c308803d05860aec1d7813d216a024c0ce8e8107b600946b6403d9026017c15987ea806f184401e80370b321684103864e80bf074c16f8611015e017c308803305be2b442f78e01192e168a02fc05f01d6000c16f8611016a00546368b41015f193c40b865280bf0b7c3088033015e11ac238805e815f184416f82950346193c057865283470b7c3088295098e12fc3d788a681d707745ee82df0c22229c075864f0ca617bc2e98d73034103ae07582df0c220fb481087ed204a17bc0d0c4df0a6a37020cfc0110131066e099814306de03a2016c02d2205030e01680c2818b00b40624021805a008206bc02d01ad02ae01680aa817700b405d406d805a01b2045c02d011503ce01680f281bf00b406f4079805a01e2082c02d0209045e0168116803700b400d4113805a044a0cbc02d04c1032601680c8832300b413940b1805a02c207ac02d01e9042e016810a831f00b419a418b805a08920c3c02d031d061601681e0830700b41db4181805a26220bfc02d0bf505ee01685ce82ef00b416d40e5805a03920b9c02d05c505c6016869081df00b4077416b805a40220b4c02d148d05860168d9482bf00b46c9415d805a24120acc02d119d055e016892682ab00b41af4153805a2b4a0a6c02d15d9052e0168af2828b00b457a4143805a2ae20a0c02d146d04fe0168a7c827300b456e4137805a2bda09ac02d129904ce0168990825f00b44cb4129805a257208dc02d156d04660168abc822b00b4507410d805a2182084c02d147503fe0168a4281fb00b451f40fb805a28d207bc02d161903c60168ac081d300b456a40e7805a2a9a071c02d15ad036e0168a2a81b300b456440d5805a263a067c02d13c1032e01689f8818300b44d640ad805a2702052c02d13dd028e01689d2814300b44bc4099805a280a048c02d18e60312047c0c10199014e2b68052810707c41188ed91f6d003600683528103329c004402d801600b203fc559001101f6307803280e715ec70e87f70cae3f02035c67f1ba5019e29a832880b715b40194001800218ea02cc0011f19015e000900480a700047a94051800213aa026c0011c7500fe0008c28807b00046474039800207da01bc0011c9d00ce00086b48063000433b402f8ace0022016c02d015a075407b402d81c61a7c12a40099d2e002401680110282000c4dc402d8022002c7f38008804f000439340218c2a185c035401f80022ce200bc61721e1003e1fc8ac3092100260088a06800b16ec01182630616036c3d68dfa80031a14340824b000a057c00040058022000400786810d061abc34286e9220e046414c903500710006000801f000a0024213842d085e014400b84c317e5000600f800500120004028859f001e1abc271864f0a262f6a00fc0050d061a0405080112069) (ReplayFast.packedGroup 6 0x430c0e9805880470bbc07082ec802b097c1bc830b061a414c0c984a306fa1834330801f004605f400a809704ad005604e80150b01008e12f8379061a414c0c984a306fa183406990c31ca6076c549401f84be0de4186837d032602cc04490c303b21eca00ec67b0eb2195c6de400f8032008c018801f018a002c00e830f030a000401f80b7008a022c08c807907f2003c32e85e2808b0bcc1a2830f030a03ec07780a9040a003a01fc1dd0063002c00e830f030a0004018803f018a011402388750211011e187818507f220a4102818b182e03f2007c3f906361f143a587a1001d011618781850cfe00e40a081b5026500fe00e80010016008c018830f030a01f40178045007e442c26b85290dd50116187834701e500c618781850116036c0e28e8b0061008e011801d001600040c0830f030a19fc3fe8e8b0161008e005801d0046030c000801d061e008c0c2802b011606e2018c0d9019900ae33f830f030a1ff4745800105e60d1407781b2804700ac00e830f030a19fc000802302621ff43d08e8b008a06c418d865905e604648318047006203c40298172808f200c2bd81dd01e10116011802b077e0074187818502621e8400081b10cfe1ff4745831b05e60bdc17c81590232035c0aa81431d8e1d4c1fd83ef00d1008e015801d061e0614000810903ba008a01dc5bd018900ae00e830f030a00040c5800100fe00b4187808b0cfe1a3c3bc86d3006200aa01cc145021e04ca018c1310f52000430a8617032203141028f4b050a05cc32d864b086e207c0ed402b8eb20e5425c8148804728c4048401d81ba000c006c00d003a003401180310cfa00aa018c001033d00ae0b8817703221de4369801103ea18d2011c0dd05fe1a642d980510062071c43182ff011900760088188801b037425a80dd000200340c8801d0022037a00ec0c50b5623143bc87c1003a02641238108803b22f42e081410402032a000c01d0072000c29a800109be04ec011822f10a9008e00080030276115c712801d00be17cc29a811d03de07b40f5888f02b6021c20586130c0200ac080401d80020074670812d00890076712800103fa031426f80ab0a6a026c34c82a903210006851802303ba389400e800101ca12ac2b8803b0c2601d466080470e1500ee8518023003a000471280c503ba039401d808f19820fa47a5403b82ca12e402a40239c4a002c0118e730072057c0628e7700f2037410280b8807338940534023803a000471283e911f63304072401da1460fb402440019c4a000400e80030e42008c739812d02f621541f480388047338450d84c8803b007473980011982118c23683ed00b633042b8870b1a7e32dc01d85711a7e32dc712810b19820fa4385800b09be2244302826300450076000801d0992012671280af018a01241f483f5027e050441685ec809302ac06281031ced00e671280c50e1621540e783091dea07a200ece2503ba0374712801d11f60fa406281d50cf61dec061846100ed0006000857119821c2c01c86130392011e65b803b8c26072412e8891052e11a4302403980020fb400085711b8a389466083e9018a02ac3058075196e137c33d8ef51cee06440278699104600e40104023818a02ac33d80230da239dc404807914ca01e406483a1017500060238e251ce6000442a8107025a01240c2803a8093389405785f28077031402483f50075012605a8229027d00ee0818d6880033894023800100de1c842f980630bde00ec26740019ce6000471280ab0092060a000c3e91c4a011c000805d00760682000ce2507d2031433d857900020a9c77a865b032238e421b8e010be500060e7870b1eb6053c000403b8076144c38586b3039e1034128405d83c60312000c5351c4a137c0e789eb018e070c2f4800107b9011e71284df1aee011c0e785350e16019c6e28e1700760fa47088427190605446e680c5032216ac153831301b9011e02e840d0a6a384470b83bd084e0f6420280471905017671280c500163854074805d000604b43908dc50646100c035405d9c2a39cc0748015004a35dc71280c5001601b405a801d015e077409b819b0c1a0172036c5351c2e39cc07480251aee389406283f51c120f5c70884271906010403681a7095901b673985351c2e38442138c83008232fc71280c509be06140368205025203d467381511b9a078a074c535018e39cc4998d771c4a031400586b301d21c74704812d02560fd405a815d026e0c7408e825b033503a67398e17126642ec20280471906109c70880e91a92151470c84a5037a078207ac18d1a9203a60db90c281bf03041c9813481b3036c0ff80a2819b0c6c00882f3014502c605580c5009e015476f80d88157063c00c8184811b3d1c861837e810b0db4030824d004101ee07a805702d101de0d780d4807b01cc2b9856f03a200f403d808512fe099403b8e46810b01cc2ba877a80e707442b7857300f600f4039808507320232042c0a9029a19f41588ead023501ce01e807b03a200642b980e30cfa0214039408d918a01ce78881bf0fee389c788865700e500f62b781d10af600f203dc07b010700640d1407b870206aa039c6b31c7201ec360406b832201ac0c8817b0346020c046843b00e5023604181a3002204d406580a50ae215b404c8127022901ce0bd867b002202c409a809902ce))) (q (q (ReplayFast.packedGroup 5 0x2c4048f1701460ac47a18f2b03a200a2009c003010a0462006c30f0156006400681d5018a0aa40c8867f0ef21f042e085c50caa19741fb81730016038c0ce802f006d00360ea80c5040a042418780ab046a03f2001c011001a001408f805f000602b4060838f0132031408181f308c900360018005023e017c090807f015a03041c780228007000c002c025022e002c009800d000a006c07d802b0235006e00280130016046c00680d502c219fc35687650c1a007c0a981df06d9004e006800502c219fc187801b002600cc00f86ad068a1d3401881048067004c006800502c219fc0058345032e1ff4745800f0209004e0028013001600ca009c005061e003403b80050cfe00340b0801f0fbe1e8435687650c1a006c0878345001605ac0738cdf049a0084009401b837600160cf800d039606ac0068025000a19f41c686ad0eca002c008801b02d6033c8788f0d006a388c30a8191012609342d990ef0c0e031443b80c0803b08d40624013803a0312006c00b003200341878265004a00341878013004a0034187807b007e05ac01e8043008a036c1658a58808b05ac1a280438cfe052c08d80fb008204e401ac68f006a02f43ac40419dc6031201ec03d00b100fe075800d810600340d540358d1e1fdc3ac8f170c2a00d41b640378c16076c2d9864b0c0a18541268042801b013406e838106c60ed40b58025006e004404c860d001900de0b882e7178a1dd201ac24d11ad00ce1a28078804b009406840238206008a018c10f00ed00be08c82b1064d00a60b1857903c9009618780110036029404c868f073619f401280c1071600a406580710eca1d6430a8031039600bc1c5867d06da09343048603086e051c0624031818201cc00c9017024a033c04f816301d900a600880250182026433e830f003600a400c80cf024a405c0b680ed02c60252014c011014a0094060838b013219f4187801b07361a3c0e58f110af200a4017c00f019d00a607688e302c6079a012c01101320c3c00d80a50736007c30880cf070200360868065004a00d433e868f00e21d943ac836d0c2a09346b64005800a0032011c67f0d5a1d3400580cc800f001c0e6801e800f001c339801f0fa23fb44104007803e017c02b860d0016097c23a8e4116aa0e5416282dd0066034c0178217032217ac0208b850382001a00fc005006e015c12f837d036e414c3108f970db6191c00f82ee800b002c01880231ffa015c12f860d0cc2031401f87d1152607f4025800506761ecc01486ff0a3a03e40c8876902be0aa201fc483004500c6011848305dd008e02b825f0326414c1bc837d0bf20c3400a80230166) (ReplayFast.packedGroup 3 0x7f400384d720c600ec3e54003801a19fc36887d5001e002c001862f04be1834008819700421a3c401875901020e5401c8015096e341c1774011800a003c05f800d0cfe1ab43a686d11012000c317801105e60c6c0fe800716aa00541ca8a648023004400580a28013002400bc1dd000900261c1800d0cfe002400587f71e2e1b444048003064e04bc07883a1002e01841b6803503221854126813721de010407e4013801a001403f802c801319fc1c187f71e2e1b44404858d06c60064005819d005e046479881c71e86058c2bc80130d66002200cc383003900360068057000a075c33f8011022a033c1c182230fee)) (q (ReplayFast.packedGroup 1 0xc00b811101c6003418781830039000e0018391001a002c05083470269000e007800b002e19fc35687fd0e9a1e740018013064e055c07882f30636) (ReplayFast.packedGroup 0 0x1d2e000400280270012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27214 : (runProg 6 (evenMask 217) (s27214,get4 s27214 0) p27214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h80 h84 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27214 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R Z5154 u84 84),Z877,Z877⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6666 u52 52),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7798,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z268,(R Z4231 u114 114),Z268,Z268⟩,⟨(R Z1102 u54 54),(R Z5376 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1976,Z6874,Z1976,Z1976⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z430 65),Z4546,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5772,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z7246 u52 52),Z2177,Z2177⟩,Z3428⟩,⟨⟨Z646,(R Z4973 u114 114),Z646,Z646⟩,⟨(R u62 Z1504 62),Z6246,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2428 107),Z7583,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4068,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5201,Z940,Z940⟩,⟨(R u36 Z1822 36),Z6742,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u117 Z2854 117)⟩,⟨⟨Z297,(R Z4290 u114 114),Z297,Z297⟩,⟨(R u7 Z1137 7),Z5421,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u28 Z3081 28)⟩,⟨⟨Z476,Z4664,Z476,Z476⟩,⟨(R (R Z1337 u92 92) u94 94),Z5986,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),Z7283,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3501⟩,⟨⟨Z687,(R Z5058 u84 84),Z687,Z687⟩,⟨(R u63 Z1566 63),Z6390,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u80 Z2493 80),Z7619,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4132 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),(R Z5301 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1899,(R Z6804 u52 52),Z1899,Z1899⟩,Z2914⟩,⟨⟨(R u71 Z328 71),Z4340,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5492,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,Z7047,Z2064,Z2064⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z519 u43 43),(R Z4908 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1392 u92 92),Z6066,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2287 76),Z7379,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3546⟩,⟨⟨(R u71 Z745 71),(R Z5086 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1611 28),Z6474,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7667,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5334 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6851,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z364 71),Z4416,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,(R Z5611 u114 114),Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z7153,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4938,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6138,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2347 u125 125),Z7533,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3594⟩,⟨⟨Z811,(R Z5113 u84 84),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z6594 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z7722,Z2661,Z2661⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R (R Z5172 u84 84) u114 114),Z885,Z885⟩,⟨(R Z1763 u114 114),Z6686,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7810 u52 52),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z285,Z4248,Z285,Z285⟩,⟨Z1114,Z5395,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6895,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z446,Z4564,Z446,Z446⟩,⟨(R u121 Z1277 121),(R Z5826 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z7260,Z2187,Z2187⟩,Z3445⟩,⟨⟨Z651,Z4981,Z651,Z651⟩,⟨(R u62 Z1513 62),Z6269,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u107 Z2438 107),Z7598,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,Z5209,Z958,Z958⟩,⟨(R u36 Z1829 36),Z6758,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z306 7),Z4306,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5432,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z7001,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u76 Z480 76),(R Z4683 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1343 28),Z6006,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u36 Z2253 36),(R Z7330 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3509⟩,⟨⟨(R Z703 u94 94),(R Z5066 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1582,Z6414,Z1582,Z1582⟩,⟨Z2507,Z7623,Z2507,Z2507⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4140 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z987 28),Z5316,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u117 Z1905 117),Z6812,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2923⟩,⟨⟨(R u71 Z332 71),(R Z4348 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,Z5506,Z1195,Z1195⟩,⟨(R Z2077 u100 100),Z7089,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3322⟩,⟨⟨(R u76 Z525 76),(R (R Z4915 u84 84) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1398 28),Z6078,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7390 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R u71 Z751 71),(R Z5092 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,Z6506,Z1659,Z1659⟩,⟨Z2626,(R Z7676 u52 52),Z2626,Z2626⟩,Z3787⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4196,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1077,Z5341,Z1077,Z1077⟩,⟨Z1957,Z6857,Z1957,Z1957⟩,(R u121 Z2953 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4440,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1231 u84 84),Z5630,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7174,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3382⟩,⟨⟨Z611,Z4945,Z611,Z611⟩,⟨Z1461,Z6154,Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z7541,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3608⟩,⟨⟨(R u65 Z840 65),(R Z5120 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z6610,Z1712,Z1712⟩,⟨(R (R Z2713 u100 100) u114 114),Z7729,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4050 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R (R Z5180 u84 84) u114 114),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1777,Z6706,Z1777,Z1777⟩,⟨(R u126 Z2813 126),(R Z7825 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,Z4262,Z289,Z289⟩,⟨(R Z1123 u94 94),Z5401,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z6920,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z461 u12 12),Z4584,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1291 28),(R Z5860 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u107 Z2222 107),Z7264,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3452⟩,⟨⟨Z669,Z5010,Z669,Z669⟩,⟨(R u62 Z1519 62),Z6350,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z7603 u52 52),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z5236,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6770,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,Z2888⟩,⟨⟨(R u71 Z319 71),Z4316,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5437 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,Z7012,Z2038,Z2038⟩,(R u126 Z3205 126)⟩,⟨⟨Z485,Z4704,Z485,Z485⟩,⟨(R u28 Z1350 28),(R Z6022 u52 52),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u107 Z2269 107),Z7347,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3522⟩,⟨⟨(R u7 Z720 7),(R Z5074 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,Z6430,Z1591,Z1591⟩,⟨(R u57 Z2521 57),(R Z7632 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4162 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u53 53),(R Z5321 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1924,Z6823,Z1924,Z1924⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z337 7),Z4362,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1204,(R Z5515 u114 114),Z1204,Z1204⟩,⟨(R Z2081 u100 100),Z7112,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3331⟩,⟨⟨(R u76 Z574 76),Z4922,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1405 28),Z6089,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2325,Z7496,Z2325,Z2325⟩,Z3581⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5099 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u1 Z1674 1),Z6518,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,(R Z7703 u52 52),Z2643,Z2643⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1084,(R Z5346 u114 114),Z1084,Z1084⟩,⟨Z1965,Z6864,Z1965,Z1965⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5645,Z1235,Z1235⟩,⟨Z2136,(R Z7213 u52 52),Z2136,Z2136⟩,Z3388⟩,⟨⟨Z624,Z4950,Z624,Z624⟩,⟨(R Z1471 u61 61),Z6198,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2391 126),Z7554,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R u65 Z849 65),(R Z5138 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,Z6626,Z1720,Z1720⟩,⟨(R (R Z2717 u84 84) u100 100),Z7776,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u114 114),Z5193,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u107 Z1808 107),Z6727,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u63 Z2833 63),(R Z7846 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z293,Z4276,Z293,Z293⟩,⟨(R Z1128 u94 94),Z5410,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),(R Z6957 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u76 Z467 76),Z4643,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1305,Z5966,Z1305,Z1305⟩,⟨(R u107 Z2233 107),Z7272,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3489⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5045 u114 114),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u63 Z1557 63),Z6377,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u80 Z2484 80),Z7608,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4127 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z972 28),Z5270,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1893,Z6795,Z1893,Z1893⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z324 71),Z4328,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5462,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2047 36),Z7024,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4904 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1388 u92 92),Z6050,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7366,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3531⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5080 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1603 u127 127),Z6450,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7654,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4180 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),Z5327,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z6835,Z1937,Z1937⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z344 7),Z4384,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R Z5575 u114 114),Z1212,Z1212⟩,⟨(R u57 Z2091 57),Z7145,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3352⟩,⟨⟨(R u76 Z581 76),Z4927,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6114,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2342 u125 125),(R Z7510 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3586⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5105 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u65 Z1692 65),Z6577,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z7716 u52 52),Z2655,Z2655⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4223,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u54 54),Z5366,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1972,Z6870,Z1972,Z1972⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z418 65),Z4516,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R Z5741 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2157 u46 46),Z7224,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3422⟩,⟨⟨Z631,Z4964,Z631,Z631⟩,⟨(R (R Z1495 u94 94) u125 125),Z6214,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,Z7572,Z2401,Z2401⟩,Z3627⟩,⟨⟨(R u65 Z856 65),(R Z5146 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z6650,Z1729,Z1729⟩,⟨(R u117 Z2757 117),Z7784,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R Z5155 u84 84),Z879,Z879⟩,⟨(R Z1760 u100 100),Z6674,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7799,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z269,(R Z4232 u114 114),Z269,Z269⟩,⟨Z1103,Z5377,Z1103,Z1103⟩,⟨Z1977,(R Z6876 u52 52),Z1977,Z1977⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z431 65),Z4547,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5777 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2183,Z7257,Z2183,Z2183⟩,Z3430⟩,⟨⟨Z647,Z4976,Z647,Z647⟩,⟨(R u62 Z1507 62),Z6257,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2429,Z7584,Z2429,Z2429⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R Z5202 u114 114),Z941,Z941⟩,⟨(R u36 Z1823 36),Z6743,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u7 Z302 7),(R Z4291 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z5424,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z6980 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u76 Z477 76),Z4666,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1339 u94 94),Z5994,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2240 107),Z7314,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3503⟩,⟨⟨(R u80 Z689 80),(R Z5059 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1574,(R Z6394 u52 52),Z1574,Z1574⟩,⟨(R u80 Z2495 80),Z7620,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4136 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z981 28),Z5310,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u117 Z1900 117),Z6807,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2916⟩,⟨⟨(R u71 Z329 71),Z4342,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5494 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,Z7059,Z2070,Z2070⟩,Z3317⟩,⟨⟨(R u76 Z520 76),(R Z4910 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1393,Z6070,Z1393,Z1393⟩,⟨Z2295,Z7383,Z2295,Z2295⟩,Z3547⟩,⟨⟨(R u71 Z746 71),(R Z5088 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6490,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2585 u54 54),Z7673,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4191,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),Z5335,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,Z6852,Z1951,Z1951⟩,(R u121 Z2949 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4428,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1228,Z5612,Z1228,Z1228⟩,⟨(R u121 Z2117 121),Z7158,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨Z1447,Z6142,Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z7535,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R Z5116 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z6598,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,(R Z7725 u52 52),Z2663,Z2663⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,(R Z5173 u84 84),Z888,Z888⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6694 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7813 u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z286,Z4254,Z286,Z286⟩,⟨Z1115,(R Z5397 u114 114),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z6901,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z457,Z4581,Z457,Z457⟩,⟨(R u121 Z1279 121),(R Z5841 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,Z7261,Z2188,Z2188⟩,Z3446⟩,⟨⟨Z652,(R Z4985 u114 114),Z652,Z652⟩,⟨(R u62 Z1515 62),Z6270,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2451 u127 127),Z7599,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3668⟩⟩,⟨⟨⟨Z35,Z4096,Z35,Z35⟩,⟨Z961,Z5220,Z961,Z961⟩,⟨(R u36 Z1831 36),Z6760,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z315 7),Z4307,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5433,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z7003,Z2030,Z2030⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u76 Z481 76),(R Z4686 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1346 28),Z6010,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2254,Z7334,Z2254,Z2254⟩,Z3517⟩,⟨⟨Z705,(R (R Z5067 u84 84) u114 114),Z705,Z705⟩,⟨Z1584,Z6418,Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z7625 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4150 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z993 u52 52),Z5317,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u117 Z1911 117),Z6813,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u71 Z333 71),Z4352,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,Z5510,Z1197,Z1197⟩,⟨(R Z2078 u100 100),Z7101,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3325⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4918 u84 84),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u28 Z1399 28),Z6081,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7394,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3569⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5094 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u1 Z1663 1),Z6509,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z7677,Z2632,Z2632⟩,Z3818⟩⟩,⟨⟨⟨Z194,Z4199,Z194,Z194⟩,⟨Z1078,Z5342,Z1078,Z1078⟩,⟨Z1959,Z6858,Z1959,Z1959⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4446 u114 114),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1232,(R Z5632 u114 114),Z1232,Z1232⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7175,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3384⟩,⟨⟨Z615,(R Z4946 u114 114),Z615,Z615⟩,⟨Z1464,(R Z6162 u52 52),Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z7546,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3609⟩,⟨⟨(R u65 Z843 65),(R (R Z5121 u84 84) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1714 36),Z6614,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R Z2714 u84 84) u114 114),Z7770,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z5181 u84 84) u114 114),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R Z1791 u43 43),(R Z6710 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2818 126),(R Z7828 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,Z4264,Z290,Z290⟩,⟨(R Z1124 u94 94),(R Z5403 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),Z6923,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z462 u12 12),Z4624,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1299 28),Z5954,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u107 Z2223 107),Z7266,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3456⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5016,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u62 Z1520 62),Z6358,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7605,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z5237,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u36 Z1841 36) u52 52),Z6773,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4318,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5438,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2041 36),(R Z7014 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 Z3207 126)⟩,⟨⟨Z491,Z4722,Z491,Z491⟩,⟨Z1358,Z6026,Z1358,Z1358⟩,⟨(R u107 Z2271 107),Z7349,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3524⟩,⟨⟨(R u7 Z722 7),(R Z5075 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,Z6434,Z1600,Z1600⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7637,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4164 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1047 u53 53),Z5322,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1925,Z6831,Z1925,Z1925⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z338 7),Z4363,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,Z5519,Z1205,Z1205⟩,⟨(R Z2082 u100 100),Z7122,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3335⟩,⟨⟨(R u76 Z576 76),Z4923,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1407 28),Z6090,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2330,Z7497,Z2330,Z2330⟩,Z3582⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5100 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u1 Z1675 1),Z6522,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,Z7706,Z2645,Z2645⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4212,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1087,Z5347,Z1087,Z1087⟩,⟨Z1966,Z6865,Z1966,Z1966⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z392 1),Z4462,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5650,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,Z7218,Z2138,Z2138⟩,Z3412⟩,⟨⟨Z625,Z4952,Z625,Z625⟩,⟨(R Z1472 u61 61),Z6202,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2393 126),(R Z7555 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3615⟩,⟨⟨(R u65 Z851 65),(R Z5141 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1723 36),Z6634,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7777,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u114 114),Z5194,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R Z1814 u100 100),Z6735,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z2834 63)⟩,⟨⟨Z294,Z4284,Z294,Z294⟩,⟨Z1129,Z5415,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z6965,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z469 76),Z4644,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1313,Z5974,Z1313,Z1313⟩,⟨(R u107 Z2236 107),Z7278,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3491⟩,⟨⟨(R u80 Z679 80),Z5049,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u63 Z1560 63),Z6378,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2485,(R Z7610 u52 52),Z2485,Z2485⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4128 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z5275,Z973,Z973⟩,⟨(R Z1894 u53 53),Z6800,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2905⟩,⟨⟨(R u71 Z325 71),Z4330,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5466,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2050,(R Z7025 u52 52),Z2050,Z2050⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z516 u12 12) u43 43),(R Z4905 u84 84),(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R Z1389 u92 92),Z6054,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7368 u52 52),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3533⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5081 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1604 u127 127),Z6458,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7656,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4181 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z5329,Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6837 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z361 71),(R Z4400 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,(R Z5602 u114 114),Z1217,Z1217⟩,⟨(R u57 Z2093 57),Z7146,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3353⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4931 u114 114),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z6122,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R Z2344 u125 125),Z7516,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5108 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u65 Z1694 65),Z6578,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z7718,Z2658,Z2658⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4224,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5367 u114 114),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1973,Z6871,Z1973,Z1973⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z422 65),Z4524,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5750,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),(R Z7225 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3424⟩,⟨⟨Z635,Z4966,Z635,Z635⟩,⟨(R (R Z1496 u94 94) u125 125),Z6218,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u63 Z2404 63),(R Z7576 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3644⟩,⟨⟨Z859,(R Z5149 u84 84),Z859,Z859⟩,⟨Z1730,Z6654,Z1730,Z1730⟩,⟨(R u117 Z2758 117),Z7786,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R Z5165 u84 84),Z882,Z882⟩,⟨(R (R Z1761 u100 100) u114 114),Z6678,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7801 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z270,Z4243,Z270,Z270⟩,⟨Z1105,Z5379,Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z6879 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z436,Z4548,Z436,Z436⟩,⟨(R u121 Z1274 121),Z5781,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2185,Z7258,Z2185,Z2185⟩,Z3441⟩,⟨⟨Z649,Z4977,Z649,Z649⟩,⟨(R u62 Z1509 62),Z6258,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2431,(R Z7586 u52 52),Z2431,Z2431⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5206,Z943,Z943⟩,⟨(R u36 Z1825 36),Z6750,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2857⟩,⟨⟨(R u7 Z304 7),(R Z4292 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5425 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6986,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u76 Z478 76),Z4667,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5998,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u107 Z2241 107),Z7326,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3505⟩,⟨⟨(R u80 Z693 80),(R Z5060 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1580,Z6398,Z1580,Z1580⟩,⟨(R u80 Z2498 80),(R Z7621 u52 52),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4138 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,Z5313,Z982,Z982⟩,⟨Z1902,Z6809,Z1902,Z1902⟩,Z2917⟩,⟨⟨(R u71 Z330 71),Z4344,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5497 u114 114),Z1182,Z1182⟩,⟨Z2071,Z7062,Z2071,Z2071⟩,Z3319⟩,⟨⟨(R u76 Z522 76),(R Z4911 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1395 28),Z6074,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2310,Z7384,Z2310,Z2310⟩,Z3550⟩,⟨⟨(R u71 Z748 71),(R Z5089 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1640 80),Z6497,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7674,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3783⟩⟩,⟨⟨⟨Z141,Z4192,Z141,Z141⟩,⟨Z1070,Z5337,Z1070,Z1070⟩,⟨Z1952,(R Z6854 u52 52),Z1952,Z1952⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z366 71),Z4430,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),Z5614,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z7159,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨Z602,Z4941,Z602,Z602⟩,⟨Z1450,Z6146,Z1450,Z1450⟩,⟨(R u126 Z2380 126),(R Z7537 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3596⟩,⟨⟨(R u1 Z817 1),(R Z5117 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6602,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z7727,Z2665,Z2665⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5175 u84 84),Z895,Z895⟩,⟨Z1765,Z6698,Z1765,Z1765⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7814,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z287,Z4256,Z287,Z287⟩,⟨Z1118,Z5398,Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6911,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z458,Z4582,Z458,Z458⟩,⟨(R u121 Z1280 121),Z5850,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2217 107),Z7262,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3447⟩,⟨⟨Z657,Z4986,Z657,Z657⟩,⟨(R u62 Z1516 62),Z6278,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2454,Z7601,Z2454,Z2454⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4100 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z5222,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1833 36),(R Z6762 u52 52),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z317 7),Z4308,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5435,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2031 36),Z7005,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z482 76),(R Z4687 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1347 28),Z6014,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2256 36),Z7337,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z5071 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,Z6422,Z1585,Z1585⟩,⟨(R u57 Z2515 57),(R Z7628 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4152 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6814,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2926 u128 128)⟩,⟨⟨Z334,Z4360,Z334,Z334⟩,⟨Z1200,Z5511,Z1200,Z1200⟩,⟨(R Z2079 u100 100),Z7103,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3326⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4919 u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u28 Z1401 28),Z6082,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7490,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3570⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5095 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u1 Z1666 1),Z6510,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z7699,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5344,Z1079,Z1079⟩,⟨Z1962,Z6859,Z1962,Z1962⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z370 71),(R Z4447 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u84 84),Z5636,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2126 121),Z7182,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨Z620,Z4947,Z620,Z620⟩,⟨(R Z1469 u61 61),Z6182,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2388 126),Z7552,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3610⟩,⟨⟨(R u65 Z845 65),(R Z5124 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1715 36),Z6618,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7772,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5185 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u107 Z1802 107),Z6718,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2825,(R Z7835 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z291,Z4271,Z291,Z291⟩,⟨(R Z1126 u94 94),(R Z5405 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),Z6926,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z464 u12 12),(R Z4628 u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1300 28),Z5958,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u107 Z2224 107),Z7267,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3458⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5019,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7606,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4124 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5245,Z969,Z969⟩,⟨(R (R u36 Z1844 36) u52 52),Z6775,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4319,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5440,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2042 36),Z7016,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z493,Z4723,Z493,Z493⟩,⟨Z1367,Z6038,Z1367,Z1367⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7363,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3527⟩,⟨⟨(R u7 Z723 7),(R Z5077 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u127 127),(R Z6441 u52 52),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2547 121),Z7639,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4166 u84 84) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),Z5324,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,Z6833,Z1928,Z1928⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z340 7),Z4364,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,Z5540,Z1207,Z1207⟩,⟨Z2083,Z7139,Z2083,Z2083⟩,Z3341⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4924,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u28 Z1409 28),(R Z6094 u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2334,(R Z7499 u52 52),Z2334,Z2334⟩,Z3583⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5102 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1680,(R Z6526 u52 52),Z1680,Z1680⟩,⟨Z2646,Z7708,Z2646,Z2646⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4215,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5349,Z1088,Z1088⟩,⟨Z1969,(R Z6867 u52 52),Z1969,Z1969⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),Z4463,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5715,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z7221,Z2145,Z2145⟩,Z3413⟩,⟨⟨Z628,Z4953,Z628,Z628⟩,⟨Z1487,Z6206,Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z7556,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3619⟩,⟨⟨(R u65 Z853 65),(R (R Z5142 u84 84) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1724 36),Z6638,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u117 Z2746 117),Z7778,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z5195,Z926,Z926⟩,⟨(R u36 Z1819 36),Z6740,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2848 u53 53)⟩,⟨⟨Z295,Z4286,Z295,Z295⟩,⟨(R u7 Z1132 7),Z5418,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z6967,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u76 Z470 76),(R Z4651 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1322,Z5978,Z1322,Z1322⟩,⟨(R u107 Z2237 107),Z7279,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3498⟩,⟨⟨(R u80 Z680 80),Z5054,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1564,Z6382,Z1564,Z1564⟩,⟨(R u80 Z2487 80),Z7612,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4130 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z975 28),(R Z5292 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1895 u53 53),Z6801,(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2910⟩,⟨⟨(R u71 Z326 71),Z4332,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5471,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z7026,Z2058,Z2058⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4906 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1390 u92 92),Z6058,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2281 76),Z7371,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3534⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5082 u84 84) u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1605 u127 127),Z6469,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2570,Z7661,Z2570,Z2570⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1056 117),Z5330,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6849,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4414,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1222,Z5606,Z1222,Z1222⟩,⟨(R u57 Z2100 57),Z7147,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4935,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6126,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2345 u125 125),Z7518,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5109 u84 84) u114 114),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u65 Z1695 65),Z6582,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z7719,Z2659,Z2659⟩,Z3831⟩⟩,⟨⟨⟨Z247,Z4227,Z247,Z247⟩,⟨(R Z1100 u54 54),Z5371,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1974,(R Z6872 u52 52),Z1974,Z1974⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z424 65),Z4528,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5766,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2161 u46 46),Z7232,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3425⟩,⟨⟨Z641,Z4968,Z641,Z641⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6226 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u63 Z2409 63),Z7580,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3645⟩,⟨⟨Z864,(R Z5150 u84 84),Z864,Z864⟩,⟨Z1743,Z6658,Z1743,Z1743⟩,⟨(R u117 Z2761 117),Z7787,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z5170 u84 84),Z884,Z884⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6682 u52 52),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7808,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z272,Z4247,Z272,Z272⟩,⟨Z1108,Z5380,Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6880,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z440,Z4560,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5786,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z7259,Z2186,Z2186⟩,Z3443⟩,⟨⟨Z650,Z4980,Z650,Z650⟩,⟨(R u62 Z1510 62),Z6262,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2432 107),Z7597,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z5208,Z956,Z956⟩,⟨(R u36 Z1827 36),Z6755,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2858⟩,⟨⟨(R u7 Z305 7),Z4303,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5429,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z6990 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u76 Z479 76),Z4668,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,Z6002,Z1341,Z1341⟩,⟨Z2242,Z7328,Z2242,Z2242⟩,Z3506⟩,⟨⟨Z696,(R Z5063 u84 84),Z696,Z696⟩,⟨Z1581,Z6406,Z1581,Z1581⟩,⟨(R Z2501 u128 128),Z7622,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4139 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z984 28),Z5314,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u117 Z1903 117),Z6810,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2920⟩,⟨⟨(R u71 Z331 71),(R Z4347 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨Z2072,Z7064,Z2072,Z2072⟩,Z3321⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4914 u84 84),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u28 Z1396 28),Z6077,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2313,(R Z7386 u52 52),Z2313,Z2313⟩,Z3563⟩,⟨⟨(R u71 Z749 71),(R Z5091 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6502,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2613,Z7675,Z2613,Z2613⟩,Z3784⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4195,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨Z1954,Z6856,Z1954,Z1954⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z367 71),Z4432,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1230 u84 84),Z5615,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7165 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3378⟩,⟨⟨Z609,Z4942,Z609,Z609⟩,⟨Z1455,Z6150,Z1455,Z1455⟩,⟨(R u126 Z2382 126),Z7540,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3606⟩,⟨⟨(R u1 Z823 1),(R Z5119 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z6606,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2697,(R Z7728 u52 52),Z2697,Z2697⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R Z5176 u84 84),Z907,Z907⟩,⟨(R u36 Z1771 36),(R Z6702 u52 52),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u126 Z2812 126),Z7823,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,Z4260,Z288,Z288⟩,⟨Z1121,Z5400,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6919,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z459,Z4583,Z459,Z459⟩,⟨Z1288,(R Z5855 u114 114),Z1288,Z1288⟩,⟨(R u107 Z2220 107),(R Z7263 u52 52),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3451⟩,⟨⟨Z658,Z4989,Z658,Z658⟩,⟨(R u62 Z1518 62),(R Z6286 u52 52),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7602,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z5233,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1836 36),Z6766,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2878⟩,⟨⟨(R u71 Z318 71),Z4314,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5436,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2033,Z7010,Z2033,Z2033⟩,(R u126 Z3204 126)⟩,⟨⟨Z483,(R Z4688 u114 114),Z483,Z483⟩,⟨(R u28 Z1349 28),Z6018,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2259 36),Z7339,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3521⟩,⟨⟨(R u7 Z719 7),(R Z5073 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,Z6426,Z1590,Z1590⟩,⟨(R u57 Z2516 57),Z7629,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4158 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z5320,Z1044,Z1044⟩,⟨Z1919,(R Z6816 u52 52),Z1919,Z1919⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z335 7),Z4361,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,Z5514,Z1203,Z1203⟩,⟨Z2080,(R Z7105 u52 52),Z2080,Z2080⟩,Z3327⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4921,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u28 Z1403 28),Z6086,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7495,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5096 u84 84) u114 114),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u1 Z1672 1),Z6514,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z7701,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5345,Z1082,Z1082⟩,⟨Z1963,(R Z6861 u52 52),Z1963,Z1963⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,(R Z4448 u114 114),Z387,Z387⟩,⟨(R Z1234 u84 84),(R Z5641 u114 114),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2128 121),Z7209,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨Z621,Z4949,Z621,Z621⟩,⟨(R Z1470 u61 61),Z6190,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2390 126),Z7553,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3611⟩,⟨⟨(R u65 Z847 65),(R Z5125 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1717,(R Z6622 u52 52),Z1717,Z1717⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z7774 u52 52),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5190 u84 84),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u107 Z1805 107),Z6725,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u63 Z2830 63),(R Z7844 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z292,Z4274,Z292,Z292⟩,⟨(R Z1127 u94 94),(R Z5406 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),Z6928,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z466 u12 12),Z4642,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u28 Z1302 28),Z5962,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u107 Z2230 107),Z7268,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3488⟩,⟨⟨(R Z677 u46 46),Z5040,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1554,Z6374,Z1554,Z1554⟩,⟨Z2482,Z7607,Z2482,Z2482⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4126 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z5266,Z971,Z971⟩,⟨Z1871,Z6793,Z1871,Z1871⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4320,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5441,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z7022,Z2044,Z2044⟩,(R u63 Z3228 63)⟩,⟨⟨(R Z514 u12 12),Z4724,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,Z6046,Z1381,Z1381⟩,⟨(R u107 Z2274 107),Z7364,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3530⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5078 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1602 u127 127),(R Z6442 u52 52),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2548 121),(R Z7641 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4168 u84 84) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5325,Z1051,Z1051⟩,⟨Z1931,Z6834,Z1931,Z1931⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z341 7),Z4370,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5549,Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z7141,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4926,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u28 Z1412 28),Z6098,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2336,Z7506,Z2336,Z2336⟩,Z3585⟩,⟨⟨(R u80 Z800 80),(R Z5104 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1689 65),Z6574,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7712,Z2649,Z2649⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4216,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1090,Z5350,Z1090,Z1090⟩,⟨Z1971,Z6869,Z1971,Z1971⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4464,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),Z5736,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z7223,Z2151,Z2151⟩,Z3415⟩,⟨⟨Z629,Z4955,Z629,Z629⟩,⟨Z1490,Z6210,Z1490,Z1490⟩,⟨Z2396,(R Z7559 u52 52),Z2396,Z2396⟩,Z3620⟩,⟨⟨(R u65 Z854 65),(R Z5145 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1726 36),(R Z6646 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u117 Z2755 117),Z7782,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5198,Z938,Z938⟩,⟨(R u36 Z1820 36),Z6741,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u117 Z2852 117)⟩,⟨⟨Z296,Z4288,Z296,Z296⟩,⟨(R u7 Z1135 7),Z5420,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z6969 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3071⟩,⟨⟨Z472,(R Z4652 u114 114),Z472,Z472⟩,⟨(R (R Z1336 u92 92) u94 94),Z5982,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u107 Z2238 107),(R Z7281 u52 52),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3500⟩,⟨⟨(R u80 Z682 80),(R Z5057 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1565,Z6386,Z1565,Z1565⟩,⟨(R u80 Z2489 80),Z7618,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4131 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,Z5296,Z976,Z976⟩,⟨(R Z1897 u53 53),Z6802,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2911⟩,⟨⟨(R u71 Z327 71),Z4338,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5486,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,(R Z7029 u52 52),Z2059,Z2059⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4907 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1391 u92 92),Z6065,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u76 Z2284 76),Z7377,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3545⟩,⟨⟨(R u71 Z742 71),(R Z5085 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z6470,Z1606,Z1606⟩,⟨(R (R Z2581 u52 52) u54 54),Z7663,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1058 117),Z5333,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6850,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z363 71),Z4415,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,Z5610,Z1223,Z1223⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7152,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3357⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4937,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6133,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2346 u125 125),(R Z7520 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3593⟩,⟨⟨(R u80 Z808 80),(R Z5112 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1698 65),Z6585,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z7720,Z2660,Z2660⟩,Z3833⟩⟩,⟨⟨⟨Z267,Z4228,Z267,Z267⟩,⟨(R Z1101 u54 54),Z5375,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1975,Z6873,Z1975,Z1975⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z427 65),(R Z4531 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5768 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u46 46),Z7242,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3427⟩,⟨⟨Z644,Z4972,Z644,Z644⟩,⟨(R (R Z1498 u94 94) u125 125),Z6245,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z7582,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3651⟩,⟨⟨Z875,(R (R Z5151 u84 84) u114 114),Z875,Z875⟩,⟨Z1756,Z6662,Z1756,Z1756⟩,⟨(R (R u117 Z2766 117) u125 125),Z7793,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27214 ok27214)
