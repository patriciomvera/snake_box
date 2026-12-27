import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s19203 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864790089333997620) (lf 90117) (lf 90117)) (node (lf 10847144912193109417990) (lf 7305586274501646270484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5839151171) (lf 3440993)) (node (node (lf 352267) (lf 963875879145504832) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 108863999754272) (lf 35737416622125) (lf 35737416622125)) (lf 55531981545509) (lf 819754091852234759)) (node (node (lf 12013723795) (lf 6272523563778688778248) (lf 12013723795) (lf 12013723795)) (lf 9076653869361651826838) (lf 8121147495) (lf 819738701776470040)) (node (node (lf 103914386186389) (lf 7305676339897124077576) (lf 103914386186389) (lf 103914386186389)) (lf 47834058006599) (lf 3195163) (lf 85768752693276))) (node (node (node (lf 1335431) (lf 1008905279020564532) (lf 1335431) (lf 1335431)) (node (lf 1351817) (lf 7231916391796985692180) (lf 1351817) (lf 1351817)) (lf 135804653068487) (lf 3482023)) (node (node (lf 385041) (lf 8634085138372831739968) (lf 385041) (lf 385041)) (node (lf 1450129) (lf 7305793448880598712356) (lf 1450129) (lf 1450129)) (lf 1630363545429098538) (lf 117656804573256)) (node (node (lf 10537312389) (lf 7305577260705321746440) (lf 10537312389) (lf 10537312389)) (lf 12685058221) (lf 2105533) (lf 1008889886126374936)) (node (node (lf 12819095707) (lf 999903580008464392) (lf 12819095707) (lf 12819095707)) (lf 44535120437257) (lf 3260715) (lf 6715425585324827770924))) (node (node (node (lf 2483200005) (lf 1053941276905127988) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 855768601662275606) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 794653) (lf 3408255)) (node (node (lf 1695879) (lf 117655797940296) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 891813893100847152) (lf 169328347742228) (lf 169328347742228)) (lf 7449960551) (lf 123152013983755)) (node (node (lf 6715326495144419672198) (lf 8191029983444245594120) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691421873) (lf 3326211) (lf 810733699665920028)) (node (node (lf 2885984291) (lf 666609712812425228) (lf 2885984291) (lf 2885984291)) (lf 1695823) (lf 3359035) (lf 864785691287486508))) (node (node (node (lf 581639) (lf 100063611813942) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 8191237156723686408214) (lf 1433647) (lf 1433647)) (lf 6510338081) (lf 1008889888475185176)) (node (node (lf 11879456909) (lf 1008923972329013334) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 891820491110137924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2105553) (lf 702645112806801432)) (node (node (lf 12416393353) (lf 1071931485487104008) (lf 12416393353) (lf 12416393353)) (lf 13356277955) (lf 3162383) (lf 864776895194464284)) (node (node (lf 55528894275619) (lf 6272586616372495335436) (lf 55528894275619) (lf 55528894275619)) (lf 14966972619) (lf 3293511) (lf 963864884968865836)))) (node (node (node (node (lf 286731) (lf 864790091213045812) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 855768601528057876) (lf 819750800901554310) (lf 819750800901554310)) (lf 1761367) (lf 3424613)) (node (node (lf 1400971) (lf 963875879145537600) (lf 1400971) (lf 1400971)) (node (lf 1369129474381430800) (lf 891820483057057824) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1603336999258325028) (lf 98965106819124)) (node (node (lf 29138736029715) (lf 7305541231908302716936) (lf 29138736029715) (lf 29138736029715)) (lf 12953526455) (lf 974935) (lf 864774698050256920)) (node (node (lf 103364630364308) (lf 7305703361494888349704) (lf 103364630364308) (lf 103364630364308)) (lf 98530627489893313900199942) (lf 3326235) (lf 8634040082585348653084))) (node (node (node (lf 1597579) (lf 98964100186164) (lf 1597579) (lf 1597579)) (node (lf 1515657) (lf 891813891221798932) (lf 1515657) (lf 1515657)) (lf 1843415) (lf 3375481)) (node (node (lf 647215) (lf 105561170149440) (lf 647215) (lf 647215)) (node (lf 434227) (lf 828755801064947750) (lf 434227) (lf 434227)) (lf 131407411962059) (lf 9060532296)) (node (node (lf 30238247673875) (lf 8781316786604770230280) (lf 30238247673875) (lf 30238247673875)) (lf 106115691372719) (lf 25636552814) (lf 1053925882802765848)) (node (node (lf 14966841503) (lf 7674728314962298044424) (lf 14966841503) (lf 14966841503)) (lf 12175202411205714526218) (lf 3211569) (lf 7896017206044386557996))) (node (node (node (lf 11074084997) (lf 864791190724673590) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 891795194289324054) (lf 24741897609229) (lf 24741897609229)) (lf 6510338135) (lf 83571943604235)) (node (node (lf 7600842271574581133446) (lf 8053882952) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101716973625493) (lf 7674737344151785357360) (lf 101716973625493) (lf 101716973625493)) (lf 7449960495) (lf 123153356161035)) (node (node (lf 7896026205551422750854) (lf 7231817306008113594376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 869299194305118384) (lf 3547567) (lf 810733701544968220)) (node (node (lf 11476967587) (lf 6493920523659648335884) (lf 11476967587) (lf 11476967587)) (lf 7449747535) (lf 3522875) (lf 864785693300752428))) (node (node (node (lf 1630343) (lf 963870383869182006) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 101165404782618) (lf 3154468903) (lf 3154468903)) (lf 15101321425) (lf 83571944390680)) (node (node (lf 14027202705) (lf 117655798071382) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1071971073275052112) (lf 105015777091735) (lf 105015777091735)) (lf 974947) (lf 8264916047727113371672)) (node (node (lf 10671595675) (lf 7305649318299359805448) (lf 10671595675) (lf 10671595675)) (lf 15235342531) (lf 3293455) (lf 864776897073512476)) (node (node (lf 55528894275589) (lf 104463000141836) (lf 55528894275589) (lf 55528894275589)) (lf 16040845519) (lf 3490121) (lf 8634085127377715462188)))) (node (node (node (node (lf 548899) (lf 98961147363380) (lf 548899) (lf 548899)) (node (lf 1450151) (lf 882786895388737556) (lf 1450151) (lf 1450151)) (lf 12618104422856248672326) (lf 3359079)) (node (node (lf 81000833945388945089052676) (lf 1053947873035124800) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460911) (lf 936857579513495584) (lf 12953460911) (lf 12953460911)) (lf 61029808136231) (lf 1008906378532012039)) (node (node (lf 99516339626131) (lf 5682263782215928414216) (lf 99516339626131) (lf 99516339626131)) (lf 864792845495992472) (lf 7986667575) (lf 83567984574488)) (node (node (lf 1302559) (lf 882806691161735176) (lf 1302559) (lf 1302559)) (lf 963883583311200390) (lf 3277089) (lf 8634085118581622439964))) (node (node (node (lf 7158066364012550996100) (lf 1008905279289163828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 7305793440084505690132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15034138776) (lf 3473785)) (node (node (lf 1302673) (lf 123151745384520) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 7674728331454972461094) (lf 12148170915) (lf 12148170915)) (lf 1071986469458690250) (lf 128649974611975)) (node (node (lf 47832447000599) (lf 6124994647185017716744) (lf 47832447000599) (lf 47832447000599)) (lf 105565935550622) (lf 2105569) (lf 6641602571436743295004)) (node (node (lf 53330676293661) (lf 8191246156226359771144) (lf 53330676293661) (lf 53330676293661)) (lf 15772246211) (lf 3391797) (lf 810742498980167724))) (node (node (node (lf 13221601413) (lf 1008906378532159542) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 828755799991205910) (lf 95119232770189) (lf 95119232770189)) (lf 12913153249393488019486) (lf 117656804573195)) (node (node (lf 5435957261) (lf 123152013983820) (lf 5435957261) (lf 5435957261)) (node (lf 828761849185206420) (lf 114361961480272) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040943823) (lf 9329115236)) (node (node (lf 18143619768329) (lf 792708304429383688) (lf 18143619768329) (lf 18143619768329)) (lf 1153027620231119024) (lf 3260681) (lf 819740898920677404)) (node (node (lf 12013854883) (lf 7305577262904345001996) (lf 12013854883) (lf 12013854883)) (lf 6375989319) (lf 3440961) (lf 1008900880974020652))) (node (node (node (lf 9739988966106397196292) (lf 1008906380142968886) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 7305703371390492999706) (lf 12819243183) (lf 12819243183)) (lf 1859683) (lf 85770967253020)) (node (node (lf 1812111379) (lf 123153356210272) (lf 1812111379) (lf 1812111379)) (lf 105015642742935) (lf 679987) (lf 810731500642664472)) (node (node (lf 18143888236565) (lf 7231871349203642138632) (lf 18143888236565) (lf 18143888236565)) (lf 55530236715075) (lf 3277077) (lf 85767007830044)) (node (node (lf 11611185285) (lf 828755799320117260) (lf 11611185285) (lf 11611185285)) (lf 53331750363153) (lf 3178833) (lf 94566053888044)))) (node (node (node (node (lf 1204357) (lf 98962892193844) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 7674584206371291693076) (lf 12416589989) (lf 12416589989)) (lf 16577716439) (lf 3441003)) (node (node (lf 6346382602072256233604) (lf 8634040102376557953088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 828755800930730020) (lf 106114751766673) (lf 106114751766673)) (lf 13208400238163494748198) (lf 105562176553024)) (node (node (lf 10537345173) (lf 6493920521460625080328) (lf 10537345173) (lf 10537345173)) (lf 172626681348122) (lf 25233924214) (lf 83569595219992)) (node (node (lf 2080595991) (lf 1071957875511640072) (lf 2080595991) (lf 2080595991)) (lf 963883583311200390) (lf 3309863) (lf 85769960849436))) (node (node (node (lf 4630585349) (lf 1053941275965554740) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 7674737328758622568468) (lf 783720904639398026) (lf 783720904639398026)) (lf 14899822746) (lf 3219847)) (node (node (lf 1433739) (lf 8053686344) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 828759099868315690) (lf 1482805) (lf 1482805)) (lf 1941739) (lf 117656804851798)) (node (node (lf 84023517546408279781031942) (lf 855766401699463176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1581121) (lf 3195139) (lf 774704904660156444)) (node (node (lf 87045020344130017658339344) (lf 8781587002582412951560) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 44535388921869) (lf 3359031) (lf 8264961094718503436332))) (node (node (node (lf 1105927) (lf 1008906378532192310) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 882806692101259286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14967038159) (lf 810731504870522904)) (node (node (lf 3288604689) (lf 6845923404) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 936856486981271620) (lf 30239992635415) (lf 30239992635415)) (lf 2105583) (lf 702645109585575960)) (node (node (lf 10268893321) (lf 891787497707929608) (lf 10268893321) (lf 10268893321)) (lf 5033730115) (lf 3195149) (lf 819740900799725596)) (node (node (lf 8338730055520019054755) (lf 8781316788803793485836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027448519) (lf 3162439) (lf 1008900880974053420))) (node (node (node (lf 9731907717) (lf 1053942375477198902) (lf 9731907717) (lf 9731907717)) (node (lf 16040452267) (lf 891806189405683744) (lf 16040452267) (lf 16040452267)) (lf 7181492323) (lf 94562832187399)) (node (node (lf 5570256915) (lf 5460866824533992112136) (lf 5570256915) (lf 5570256915)) (lf 7010591510958326464662) (lf 1859763) (lf 810731503863889944)) (node (node (lf 1946378261) (lf 8191102041038283653128) (lf 1946378261) (lf 1946378261)) (lf 13222035588) (lf 3293463) (lf 1053928081825792028)) (node (node (lf 56628540137507) (lf 8191246158425383026700) (lf 56628540137507) (lf 56628540137507)) (lf 12396644407632502259728) (lf 3277149) (lf 7896026217641687826484))))) (node (node (node (node (node (lf 155653) (lf 864790089602433076) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 7674521155976508391444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5839151123) (lf 3514795)) (node (node (lf 614411) (lf 1008911876090298432) (lf 614411) (lf 614411)) (node (lf 35737416605713) (lf 111063023042592) (lf 35737416605713) (lf 35737416605713)) (lf 195719848542276) (lf 819754091852234763)) (node (node (lf 12013756563) (lf 6493884492663606050824) (lf 12013756563) (lf 12013756563)) (lf 9076653868811560468630) (lf 8121147479) (lf 819738703118647320)) (node (node (lf 103914386186381) (lf 7674611221371986198536) (lf 103914386186381) (lf 103914386186381)) (lf 56630151028807) (lf 3244315) (lf 1053928081825824796))) (node (node (node (lf 1597575) (lf 98962758008884) (lf 1597575) (lf 1597575)) (node (lf 12416589961) (lf 7305703368091958116372) (lf 12416589961) (lf 12416589961)) (lf 122609976533143) (lf 3359091)) (node (node (lf 647185) (lf 1008911877701107776) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 7674728330355460833316) (lf 12953460881) (lf 12953460881)) (lf 1630361895557480490) (lf 117653516124171)) (node (node (lf 12147990677) (lf 7453151213295266594824) (lf 12147990677) (lf 12147990677)) (lf 12685058205) (lf 1941693) (lf 8634085116382599184408)) (node (node (lf 14966579355) (lf 1071961174046523400) (lf 14966579355) (lf 14966579355)) (lf 1477224663142154308) (lf 3375405) (lf 7084360466799689891884))) (node (node (node (lf 4630814725) (lf 864791188845625398) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 101165136347158) (lf 1417261) (lf 1417261)) (lf 630813) (lf 3441023)) (node (node (lf 1433759) (lf 123152013983816) (lf 1433759) (lf 1433759)) (node (lf 103915996995733) (lf 936849889374634032) (lf 103915996995733) (lf 103915996995733)) (lf 61030076833871) (lf 123154362843232)) (node (node (lf 7895918115861830975622) (lf 8781325793804024987656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115691389105) (lf 3350935) (lf 810733699934355484)) (node (node (lf 2886000675) (lf 6051198665889813790732) (lf 2886000675) (lf 2886000675)) (lf 5436465227) (lf 3391803) (lf 864785691555921964))) (node (node (node (lf 1122439) (lf 8265105215404137693238) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 8781532967083465801750) (lf 3288719403) (lf 3288719403)) (lf 53332689952801) (lf 83571944226840)) (node (node (lf 14026940557) (lf 117654590095446) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 936856487383924804) (lf 105015777091763) (lf 105015777091763)) (lf 2105521) (lf 6641602569237720039448)) (node (node (lf 828746454143238280) (lf 6272631650169745866760) (lf 828746454143238280) (lf 828746454143238280)) (lf 13624713411) (lf 3211535) (lf 864776895462899740)) (node (node (lf 29140078338053) (lf 828747003226963980) (lf 29140078338053) (lf 29140078338053)) (lf 16040714443) (lf 3342663) (lf 8634040091381441675308)))) (node (node (node (node (lf 548875) (lf 864790091347263540) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 7305604288900155785236) (lf 12416508069) (lf 12416508069)) (lf 47834326425623) (lf 3457381)) (node (node (lf 1663115) (lf 1008911876090331200) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 936856480001851424) (lf 11879702701) (lf 11879702701)) (lf 195719848296484) (lf 1008905281637974068)) (node (node (lf 29139004497941) (lf 7674476113383164837896) (lf 29139004497941) (lf 29139004497941)) (lf 12953526453) (lf 974903) (lf 864774698184474648)) (node (node (lf 103364630364300) (lf 7674638242969750470664) (lf 103364630364300) (lf 103364630364300)) (lf 98531217785703672605851654) (lf 3178785) (lf 963856090218020892))) (node (node (node (lf 1335443) (lf 963869283015376948) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 936849887495585812) (lf 828759099600830600) (lf 828759099600830600)) (lf 1761433) (lf 3408249)) (node (node (lf 81605370723245044590002182) (lf 1053947873035337792) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 450611) (lf 7305703377987562766374) (lf 450611) (lf 450611)) (lf 131407411962027) (lf 9060679752)) (node (node (lf 47830433718291) (lf 5682272789415183171592) (lf 47830433718291) (lf 47830433718291)) (lf 106115691372703) (lf 25636552798) (lf 83570937593880)) (node (node (lf 35736342749209) (lf 8191237149027105013768) (lf 35736342749209) (lf 35736342749209)) (lf 12175328513094792527882) (lf 3244337) (lf 8264952087519248678956))) (node (node (node (lf 13221568645) (lf 864791192066850870) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 828752501456273430) (lf 26941055082509) (lf 26941055082509)) (lf 6510338127) (lf 85770966892555)) (node (node (lf 1187857) (lf 128650914381896) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 8191246178216592326704) (lf 103915996881045) (lf 103915996881045)) (lf 7449927759) (lf 8053882887)) (node (node (lf 1253401) (lf 7674539163777948139528) (lf 1253401) (lf 1253401)) (lf 9445602264933595545776) (lf 3383707) (lf 810733701679185948)) (node (node (lf 12013838499) (lf 828743704692031500) (lf 12013838499) (lf 12013838499)) (lf 5302214727) (lf 3350935) (lf 864785694508711980))) (node (node (node (lf 1122313) (lf 1008906378800791606) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 104463939665946) (lf 7449468971) (lf 7449468971)) (lf 17248821471) (lf 83570936971275)) (node (node (lf 936845489248239752) (lf 1053959968602800214) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107859607) (lf 7674737355146901635140) (lf 101717107859607) (lf 101717107859607)) (lf 974899) (lf 774702705502683160)) (node (node (lf 10537361555) (lf 7674584199774221926408) (lf 10537361555) (lf 10537361555)) (lf 15235375299) (lf 3326223) (lf 864776897207730204)) (node (node (lf 11611185315) (lf 891789696731185164) (lf 11611185315) (lf 11611185315)) (lf 1712209) (lf 3195211) (lf 1008900882584829996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869282075738164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 891794094777696276) (lf 12416508041) (lf 12416508041)) (lf 12618104419007622332438) (lf 3424615)) (node (node (lf 81000834017446539126980612) (lf 105561169952832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460909) (lf 999907975236206624) (lf 12953460909) (lf 12953460909)) (lf 65427854647335) (lf 1008906381149601846)) (node (node (lf 10537312403) (lf 666607513789169672) (lf 10537312403) (lf 10537312403)) (lf 21072592938) (lf 16577650871) (lf 83569729404952)) (node (node (lf 2214846491) (lf 891813890416492552) (lf 2214846491) (lf 2214846491)) (lf 113263053914246) (lf 3162407) (lf 1008892086491807772))) (node (node (node (lf 872488965) (lf 1008905279423381556) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 7674728321559367811092) (lf 129204361732267) (lf 129204361732267)) (lf 14966939803) (lf 3506553)) (node (node (lf 1433745) (lf 6711509064) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 8191237165519779430438) (lf 12148170899) (lf 12148170899)) (lf 1071986469458690218) (lf 9060679756)) (node (node (lf 84022336846697872777953286) (lf 6272568599774962565128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105565935485086) (lf 2105537) (lf 774704902646890524)) (node (node (lf 35736342700049) (lf 8781541966586139164680) (lf 35736342700049) (lf 35736342700049)) (lf 1053955576127045770) (lf 3424565) (lf 819749695013699628))) (node (node (node (lf 11074183301) (lf 100062269603894) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 7305676347593705472022) (lf 130304007577741) (lf 130304007577741)) (lf 15101321431) (lf 123154362793995)) (node (node (lf 2214731785) (lf 123152148201548) (lf 2214731785) (lf 2214731785)) (node (lf 846776247694688404) (lf 122058542874718) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040943791) (lf 9060679782)) (node (node (lf 18143619751945) (lf 101164196823048) (lf 18143619751945) (lf 18143619751945)) (lf 1153027620096901296) (lf 3293449) (lf 819740899189112860)) (node (node (lf 15235080355) (lf 7453151215494289850380) (lf 15235080355) (lf 15235080355)) (lf 7449731143) (lf 3522881) (lf 94564711465004))) (node (node (node (lf 79791760533807327459983364) (lf 100062404050998) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 891813891624452122) (lf 16040468655) (lf 16040468655)) (lf 6913040483) (lf 85770967498780)) (node (node (lf 1812127763) (lf 1053965466160939104) (lf 1812127763) (lf 1812127763)) (lf 135802505322663) (lf 1666396739890462770) (lf 810731500911099928)) (node (node (lf 18143888236557) (lf 7305658325498614562824) (lf 18143888236557) (lf 18143888236557)) (lf 55530505183301) (lf 3162391) (lf 1008892084880998428)) (node (node (lf 12148056197) (lf 104465953816588) (lf 12148056197) (lf 12148056197)) (lf 101553310987325458780586000) (lf 3342673) (lf 1053936878858616876)))) (node (node (node (node (lf 1335429) (lf 1053941275965325364) (lf 1335429) (lf 1335429)) (node (lf 1450149) (lf 7231871355800711905300) (lf 1450149) (lf 1450149)) (lf 14967038103) (lf 3457387)) (node (node (lf 702640716170477700) (lf 963875881427320896) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460909) (lf 104465954013220) (lf 12953460909) (lf 12953460909)) (lf 1925227) (lf 105562445021248)) (node (node (lf 10268876933) (lf 828743704423596040) (lf 10268876933) (lf 10268876933)) (lf 12953559221) (lf 25233924214) (lf 83569729437720)) (node (node (lf 6375596059) (lf 882809989696618504) (lf 6375596059) (lf 6375596059)) (lf 44535120453701) (lf 3326247) (lf 1053928081826037788))) (node (node (node (lf 1409392645) (lf 98964100382772) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 8191246162823429537812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1654938) (lf 3416479)) (node (node (lf 1695883) (lf 117654455763016) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 882809991978319914) (lf 169328347856932) (lf 169328347856932)) (lf 15906726061) (lf 117655797940235)) (node (node (lf 118207768879251) (lf 7231799291609604079624) (lf 118207768879251) (lf 118207768879251)) (lf 21475369008) (lf 3219847) (lf 8633850931400998748188)) (node (node (lf 87046200935750735069642768) (lf 8781650052977196253192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 42336231399437) (lf 3408183) (lf 819749696892747820))) (node (node (node (lf 73735) (lf 100062269636662) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 891813891356016662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14967038111) (lf 83571943997464)) (node (node (lf 5436088337) (lf 8053882956) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 999906881764573252) (lf 65424633159703) (lf 65424633159703)) (lf 1958097) (lf 702645111464624152)) (node (node (lf 12416393367) (lf 909801896485847048) (lf 12416393367) (lf 12416393367)) (lf 5033746499) (lf 3244301) (lf 819740900933943324)) (node (node (lf 1351717) (lf 828744804203675660) (lf 1351717) (lf 1351717)) (lf 14966989007) (lf 3211591) (lf 94564845715500))) (node (node (node (lf 684626317392527492) (lf 100063612026934) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226791) (lf 891809487940616224) (lf 12819226791) (lf 12819226791)) (lf 15772442819) (lf 963864887317676076)) (node (node (lf 10134659219) (lf 5534653800828964536328) (lf 10134659219) (lf 10134659219)) (lf 9076653869361651925158) (lf 16510632114) (lf 7084369463003828371480)) (node (node (lf 18143888187405) (lf 8781397851398063046664) (lf 18143888187405) (lf 18143888187405)) (lf 1630279) (lf 3424537) (lf 85769960620060)) (node (node (lf 56628540203047) (lf 828744804740546580) (lf 56628540203047) (lf 56628540203047)) (lf 15101206735) (lf 3211615) (lf 8264961099116549947444))))) (node (node (node (node (node (lf 286725) (lf 7896071253637961613364) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 8191029990041315360788) (lf 12282290339) (lf 12282290339)) (lf 1613973) (lf 3375461)) (node (node (lf 1155211) (lf 105559827742784) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 114361557975072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 195719848542244) (lf 98965106786356)) (node (node (lf 801725406134829203) (lf 828739306377019400) (lf 801725406134829203) (lf 801725406134829203)) (lf 106115288719541) (lf 8121147447) (lf 864774696171208728)) (node (node (lf 103914386137229) (lf 828759097586614280) (lf 103914386137229) (lf 103914386137229)) (lf 56630687899719) (lf 3277083) (lf 85769960652828))) (node (node (node (lf 1204363) (lf 98962892226612) (lf 1204363) (lf 1204363)) (node (lf 1515697) (lf 7674638249566820237332) (lf 1515697) (lf 1515697)) (lf 135804653068439) (lf 3391859)) (node (node (lf 647179) (lf 105559962189888) (lf 647179) (lf 647179)) (node (lf 1466419) (lf 7674737337554715590692) (lf 1466419) (lf 1466419)) (lf 131407546245323) (lf 123154362794056)) (node (node (lf 12147925125) (lf 7674512142180183867400) (lf 12147925125) (lf 12147925125)) (lf 12684992669) (lf 17181802684) (lf 1008889887468552216)) (node (node (lf 12819095703) (lf 7305793433487435923464) (lf 12819095703) (lf 12819095703)) (lf 1477220814650114056) (lf 3457325) (lf 810742495758942252))) (node (node (node (lf 9463472261) (lf 864791189114060854) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 104463671230486) (lf 26941055131685) (lf 26941055131685)) (lf 191321466306588) (lf 3473791)) (node (node (lf 1695903) (lf 123152148201544) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 7674728336952530599984) (lf 99517816152213) (lf 99517816152213)) (lf 61030076833839) (lf 123153356161031)) (node (node (lf 7896026202252887867526) (lf 693629111553441800) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 141300197744825) (lf 3449251) (lf 7896017197248293535772)) (node (node (lf 3422871587) (lf 6124985642184786214924) (lf 3422871587) (lf 3422871587)) (lf 5436465223) (lf 3440955) (lf 8265006130714777223212))) (node (node (node (lf 1237127) (lf 963870382527004726) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 7674737329858134196246) (lf 3288719399) (lf 3288719399)) (lf 6510223393) (lf 83571944243224)) (node (node (lf 11879456905) (lf 1053959967663226966) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 936857586895552582) (lf 101717107957911) (lf 101717107957911)) (lf 1712305) (lf 774702703623634968)) (node (node (lf 1269787) (lf 6493992579054663139336) (lf 1269787) (lf 1269787)) (lf 15235326147) (lf 3244303) (lf 7896071240443822080028)) (node (node (lf 55528894341157) (lf 855768600991186956) (lf 55528894341157) (lf 55528894341157)) (lf 14966972615) (lf 3424585) (lf 963864886311043116)))) (node (node (node (node (lf 286739) (lf 8633941016587685855284) (lf 286739) (lf 286739)) (node (lf 1368229) (lf 101165002129428) (lf 1368229) (lf 1368229)) (lf 52232641372183) (lf 3506533)) (node (node (lf 42334217805837) (lf 105559827775552) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 999906875724562464) (lf 11879702701) (lf 11879702701)) (lf 61029808365607) (lf 98964099989515)) (node (node (lf 10182728842672787832836) (lf 8190984947447971807240) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12416622745) (lf 7986798679) (lf 8633941001194523066392)) (node (node (lf 846763051944411276) (lf 8191147077034557440008) (lf 846763051944411276) (lf 846763051944411276)) (lf 98531217821732469624815622) (lf 3211553) (lf 1008892085149630492))) (node (node (node (lf 1597587) (lf 963869283149594676) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 891817189756682260) (lf 1400875) (lf 1400875)) (lf 15101255833) (lf 3424633)) (node (node (lf 1187979) (lf 105561170165824) (lf 1187979) (lf 1187979)) (node (lf 417811) (lf 882806693175001126) (lf 417811) (lf 417811)) (lf 131407411765419) (lf 117656804573260)) (node (node (lf 30238650343447) (lf 675614713043927048) (lf 30238650343447) (lf 30238650343447)) (lf 864796144030826654) (lf 25636487262) (lf 83570937610264)) (node (node (lf 35736342732825) (lf 8781532959386884407304) (lf 35736342732825) (lf 35736342732825)) (lf 13893198019) (lf 3309873) (lf 810742497637990444))) (node (node (node (lf 10000375941) (lf 100060658991158) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 7231871356900223533078) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6376054863) (lf 9060286475)) (node (node (lf 2214731789) (lf 1053959967663112268) (lf 2214731789) (lf 2214731789)) (node (lf 846777897163571364) (lf 107764891713604) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449927727) (lf 9060679780)) (node (node (lf 18143619768341) (lf 8781343808202534502408) (lf 18143619768341) (lf 18143619768341)) (lf 1153027620231151800) (lf 3178761) (lf 810733702887145500)) (node (node (lf 15235063971) (lf 855765302456254476) (lf 15235063971) (lf 15235063971)) (lf 6375989323) (lf 3375425) (lf 94563100852268))) (node (node (node (lf 40133852209157) (lf 1008906378935009334) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449468967) (lf 828752501724708890) (lf 7449468967) (lf 7449468967)) (lf 17248821457) (lf 810733698323546119)) (node (node (lf 1204243) (lf 123153356193888) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 8191246189211708604484) (lf 105015642841255) (lf 105015642841255)) (lf 811091) (lf 8633850929201975492632)) (node (node (lf 711654513434574986) (lf 6494001586253917896712) (lf 711654513434574986) (lf 711654513434574986)) (lf 1017924579749298371) (lf 3195157) (lf 8633941003393546321948)) (node (node (lf 12148056227) (lf 828753600296828940) (lf 12148056227) (lf 12148056227)) (lf 53331750412361) (lf 3244363) (lf 94566053871660)))) (node (node (node (node (lf 1106053) (lf 1008905279020531764) (lf 1106053) (lf 1106053)) (node (lf 1515687) (lf 936830091722489876) (lf 1515687) (lf 1515687)) (lf 12618104422856248573974) (lf 3457383)) (node (node (lf 95118293082253) (lf 963875880085143616) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 828753601907441700) (lf 11879686289) (lf 11879686289)) (lf 13208400242012121219142) (lf 100062269456395)) (node (node (lf 12147925139) (lf 6051198663690790535176) (lf 12147925139) (lf 12147925139)) (lf 21072592922) (lf 16577642678) (lf 1053925882802536472)) (node (node (lf 2214846487) (lf 936849886690279432) (lf 2214846487) (lf 2214846487)) (lf 117661100425350) (lf 3211559) (lf 85768752889884))) (node (node (node (lf 1409359877) (lf 1008905280631341108) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 8191237155624174780436) (lf 129204227498147) (lf 129204227498147)) (lf 1818826) (lf 3539321)) (node (node (lf 1695889) (lf 6845726792) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 7674737338654227218470) (lf 12282388643) (lf 12282388643)) (lf 1071986469458493610) (lf 8053686283)) (node (node (lf 84023517438318590189256710) (lf 6493929528659879837704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 864796144030826654) (lf 17248821441) (lf 774704902915325980)) (node (node (lf 53328528744465) (lf 7674755336560062316552) (lf 53328528744465) (lf 53328528744465)) (lf 44535388921925) (lf 3473717) (lf 819749695282135084))) (node (node (node (lf 13221666949) (lf 100063611781174) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 7305703369191469744150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15101321423) (lf 9060532235)) (node (node (lf 3288473609) (lf 1053965465221333068) (lf 3288473609) (lf 3288473609)) (node (lf 846777897163456660) (lf 130854635896942) (lf 846777897163456660) (lf 846777897163456660)) (lf 131407344681134) (lf 9329115238)) (node (node (lf 1261025489527685140) (lf 104462731706376) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1597507) (lf 3326217) (lf 7896026204447548293148)) (node (node (lf 12013887651) (lf 7674512144379207122956) (lf 12013887651) (lf 12013887651)) (lf 7449862223) (lf 3547567) (lf 94564845682732))) (node (node (node (lf 9740205138888510980100) (lf 1053942375477182518) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 882796790993436704) (lf 11745452199) (lf 11745452199)) (lf 7181475939) (lf 1053928081825431559)) (node (node (lf 3422740499) (lf 8053899364) (lf 3422740499) (lf 3422740499)) (lf 135802505322647) (lf 2023651) (lf 810731502521712664)) (node (node (lf 2214830107) (lf 7453232278088559411208) (lf 2214830107) (lf 2214830107)) (lf 55530236715013) (lf 3227927) (lf 85768618442780)) (node (node (lf 810742502000967812) (lf 891813890684928012) (lf 810742502000967812) (lf 810742502000967812)) (lf 12396576851988690042896) (lf 3359063) (lf 819754093060210740)))) (node (node (node (node (lf 1597573) (lf 98964100153396) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 7305658332095684329492) (lf 12416491657) (lf 12416491657)) (lf 16577650887) (lf 3285391)) (node (node (lf 774698310208405636) (lf 1008911876358930496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460881) (lf 891813892295540772) (lf 12953460881) (lf 12953460881)) (lf 61030076604459) (lf 9060319304)) (node (node (lf 12147957909) (lf 855765302187819016) (lf 12147957909) (lf 12147957909)) (lf 12953559213) (lf 3080313) (lf 1053925882802569240)) (node (node (lf 6375596055) (lf 891817188951375880) (lf 6375596055) (lf 6375596055)) (lf 40136939708425) (lf 3195179) (lf 85769960865820))) (node (node (node (lf 2483134469) (lf 1053941275965571124) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438154) (lf 8781541973183208931348) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 14899822746) (lf 3359103)) (node (node (lf 1302663) (lf 117654589980744) (lf 1302663) (lf 1302663)) (node (lf 169328347856916) (lf 104465954111536) (lf 169328347856916) (lf 169328347856916)) (lf 1941677) (lf 123152013983751)) (node (node (lf 118209782145171) (lf 7305586267904576503816) (lf 118209782145171) (lf 118209782145171)) (lf 21475368992) (lf 3227907) (lf 774704905868115996)) (node (node (lf 87046201075363972919787536) (lf 5534689831825006821388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 44535388872717) (lf 3424567) (lf 8633895976193365557292))) (node (node (node (lf 188423) (lf 100062403854390) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 7305793441184017317910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1008928926440472734) (lf 83571944030232)) (node (node (lf 5436219409) (lf 8053899340) (lf 5436219409) (lf 5436219409)) (node (lf 1396180759362289702) (lf 936857586492899398) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 1958065) (lf 702645111598841880)) (node (node (lf 10268876937) (lf 936823494652723208) (lf 10268876937) (lf 10268876937)) (lf 5570617411) (lf 3260685) (lf 8633895967397272535068)) (node (node (lf 29140078338083) (lf 7231799293808627335180) (lf 29140078338083) (lf 29140078338083)) (lf 16040730831) (lf 3227975) (lf 1053936877918847020))) (node (node (node (lf 106507) (lf 1053942376416755766) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 12752191520) (lf 16040583343) (lf 16040583343)) (lf 15772442787) (lf 94566053412871)) (node (node (lf 10403094675) (lf 630578716770140168) (lf 10403094675) (lf 10403094675)) (lf 9076653869361651925142) (lf 2023543) (lf 819738699897421848)) (node (node (lf 2214830101) (lf 6494019600652427411464) (lf 2214830101) (lf 2214830101)) (lf 47833655337027) (lf 3490073) (lf 1008892084881031196)) (node (node (lf 10846928735012479320070) (lf 855766402504769556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15101206673) (lf 3277151) (lf 819754094939258932))))) (node (node (node (node (node (lf 548869) (lf 8265006135112823734324) (lf 548869) (lf 548869)) (node (lf 12282355879) (lf 828747003763834900) (lf 12282355879) (lf 12282355879)) (lf 1605780) (lf 3391845)) (node (node (lf 1269899) (lf 105561169920064) (lf 1269899) (lf 1269899)) (node (lf 1369121227842879504) (lf 122058139484192) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1603336999258325028) (lf 98961147199495)) (node (node (lf 1220629) (lf 7231754255613330292744) (lf 1220629) (lf 1220629)) (lf 12416639157) (lf 974951) (lf 864774696439644184)) (node (node (lf 86321998758028) (lf 7231916385199915925512) (lf 86321998758028) (lf 86321998758028)) (lf 56630687883331) (lf 3293467) (lf 963856088875843612))) (node (node (node (lf 1335435) (lf 1053941275965358132) (lf 1335435) (lf 1335435)) (node (lf 1450121) (lf 104465953882132) (lf 1450121) (lf 1450121)) (lf 1108007568553853078) (lf 3252619)) (node (node (lf 647199) (lf 1053947873035321408) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 8191246171619522560036) (lf 3691421747) (lf 3691421747)) (lf 130307900137643) (lf 9060515912)) (node (node (lf 6641530511650192507012) (lf 8191020976244990836744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864795044384964764) (lf 210014640652382) (lf 83569729634328)) (node (node (lf 14966579351) (lf 7453367386077380771848) (lf 14966579351) (lf 14966579351)) (lf 1663051) (lf 3178801) (lf 810742496027377708))) (node (node (node (lf 10000343173) (lf 8265006136212335362102) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 882787994900365334) (lf 26941055131661) (lf 26941055131661)) (lf 1826911) (lf 3539327)) (node (node (lf 1695919) (lf 123153356161096) (lf 1695919) (lf 1695919)) (node (lf 103916265447573) (lf 8191237171017337569328) (lf 103916265447573) (lf 103916265447573)) (lf 7449960527) (lf 123154362990688)) (node (node (lf 7896026205551489900678) (lf 6125012661583527231496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 141300197744817) (lf 3514795) (lf 8264952078723155656732)) (node (node (lf 6644097059) (lf 6272559594774731063308) (lf 6644097059) (lf 6644097059)) (lf 6376005711) (lf 3473723) (lf 864785693166534700))) (node (node (node (lf 1368199) (lf 963870382661222454) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8191246163922941165590) (lf 7449485359) (lf 7449485359)) (lf 1585320401457250336) (lf 83570936971271)) (node (node (lf 14026940553) (lf 117655798054998) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 1071965575716913222) (lf 105015777091751) (lf 105015777091751)) (lf 1153052362329948336) (lf 774702703892070424)) (node (node (lf 10404098780955983101962) (lf 7231862342004387381256) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 13624729795) (lf 3260687) (lf 8265006121918684200988)) (node (node (lf 55528357404677) (lf 101164465258508) (lf 55528357404677) (lf 55528357404677)) (lf 16040714439) (lf 3457353) (lf 1008900881242652716)))) (node (node (node (node (lf 548883) (lf 864790092555223092) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 104463537012756) (lf 12416589991) (lf 12416589991)) (lf 65426780905495) (lf 3539301)) (node (node (lf 80999653353768227677749252) (lf 105559961993280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450159) (lf 1071964470836232224) (lf 1450159) (lf 1450159)) (lf 56631493189671) (lf 100064618414134)) (node (node (lf 10268876947) (lf 5534689829625983565832) (lf 10268876947) (lf 10268876947)) (lf 12953526425) (lf 7986798647) (lf 864774699392434200)) (node (node (lf 103364630315148) (lf 104465953783816) (lf 103364630315148) (lf 103364630315148)) (lf 98531217821735768159698950) (lf 3244321) (lf 1008892085283848220))) (node (node (node (lf 1597603) (lf 963869284357554228) (lf 1597603) (lf 1597603)) (node (lf 7181017131) (lf 936853186030469140) (lf 7181017131) (lf 7181017131)) (lf 1843353) (lf 3449251)) (node (node (lf 1187975) (lf 1053947873974894656) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 891813892429758502) (lf 12282405043) (lf 12282405043)) (lf 129207851638955) (lf 123154362794060)) (node (node (lf 47830836387863) (lf 6051207670890045292552) (lf 47830836387863) (lf 47830836387863)) (lf 105565935550638) (lf 210014640652382) (lf 1053925883742339096)) (node (node (lf 53328528777241) (lf 7674737322161552801800) (lf 53328528777241) (lf 53328528777241)) (lf 15772278987) (lf 3375413) (lf 810742497772208172))) (node (node (node (lf 11074117765) (lf 963870381587365942) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 7305658333195195957270) (lf 97318390292645) (lf 97318390292645)) (lf 6376054815) (lf 9060319243)) (node (node (lf 3288473613) (lf 117655797940300) (lf 3288473613) (lf 3288473613)) (node (lf 846777897163571348) (lf 108864403341382) (lf 846777897163571348) (lf 846777897163571348)) (lf 13503516619794991923246) (lf 8053882891)) (node (node (lf 13745439023113) (lf 747672307484590088) (lf 13745439023113) (lf 13745439023113)) (lf 1153027620231151792) (lf 3227913) (lf 7084369465202851627036)) (node (node (lf 11476983971) (lf 7231790286609372577804) (lf 11476983971) (lf 11476983971)) (lf 7449731147) (lf 3408193) (lf 963864884029227052))) (node (node (node (lf 40133852274697) (lf 8634085132875273601078) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702699) (lf 7305658335394219212826) (lf 11879702699) (lf 11879702699)) (lf 140752589668560) (lf 810733698323546123)) (node (node (lf 1543675923) (lf 1053965465221382240) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 8781587035567761784900) (lf 105015642841239) (lf 105015642841239)) (lf 811059) (lf 774702706844860440)) (node (node (lf 1286173) (lf 828753600028393480) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 3227925) (lf 864776898415689756)) (node (node (lf 12148121765) (lf 7305658327697637818380) (lf 12148121765) (lf 12148121765)) (lf 53331750395977) (lf 3342667) (lf 1053936877919060012)))) (node (node (node (node (lf 1138821) (lf 98962757976116) (lf 1138821) (lf 1138821)) (node (lf 1368201) (lf 7305649324896429572116) (lf 1368201) (lf 1368201)) (lf 14967038151) (lf 3391851)) (node (node (lf 95118293049477) (lf 963875880219361344) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450157) (lf 7305658340891777351716) (lf 1450157) (lf 1450157)) (lf 13208400242012121219110) (lf 100064618807350)) (node (node (lf 99516339658901) (lf 6124985639985762959368) (lf 99516339658901) (lf 99516339658901)) (lf 21072527386) (lf 25233924214) (lf 83570937364504)) (node (node (lf 6375612447) (lf 999900281473581064) (lf 6375612447) (lf 6375612447)) (lf 117661570228358) (lf 3227943) (lf 1053928081826021404))) (node (node (node (lf 2483101701) (lf 98962892423220) (lf 2483101701) (lf 2483101701)) (node (lf 129204361715875) (lf 7453376399873705295892) (lf 129204361715875) (lf 129204361715875)) (lf 1818778) (lf 3187075)) (node (node (lf 1302667) (lf 128649974612040) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 8191246172719034187814) (lf 12282388627) (lf 12282388627)) (lf 1062978719843958954) (lf 117655797940231)) (node (node (lf 84023517546408279848181766) (lf 828744803935240200) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 105015575691422) (lf 3187075) (lf 774704904525938716)) (node (node (lf 53330676293657) (lf 8191291192222633558024) (lf 53330676293657) (lf 53330676293657)) (lf 5436448843) (lf 3522869) (lf 7896026213243641315372))) (node (node (node (lf 13221798021) (lf 963870381587398710) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 104465953898518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101321375) (lf 774702707851493400)) (node (node (lf 5435957257) (lf 123153356161100) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 891820490707484740) (lf 1499191) (lf 1499191)) (lf 1958125) (lf 6715317487938654404632)) (node (node (lf 1261025489527668744) (lf 882780298318970888) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4765294659) (lf 3178765) (lf 8264961085922410414108)) (node (node (lf 15235113123) (lf 8191020978444014092300) (lf 15235113123) (lf 15235113123)) (lf 14027448523) (lf 3178821) (lf 94566053642284))) (node (node (node (lf 9740205143287027277830) (lf 100063612010550) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 891803990382395424) (lf 12819226795) (lf 12819226795)) (lf 6778806339) (lf 85769960259595)) (node (node (lf 5570224147) (lf 128650914381924) (lf 5570224147) (lf 5570224147)) (lf 135801968320663) (lf 2023603) (lf 810731502655930392)) (node (node (lf 15944730714125) (lf 7674593206973476683784) (lf 15944730714125) (lf 15944730714125)) (lf 11953832472922519257092) (lf 3277079) (lf 85768752660508)) (node (node (lf 1368103) (lf 882809989965053964) (lf 1368103) (lf 1368103)) (lf 12396644407632502292496) (lf 3424599) (lf 819754093328646196)))) (node (node (node (node (lf 1204359) (lf 963869282075770932) (lf 1204359) (lf 1204359)) (node (lf 1515685) (lf 7674593213570546450452) (lf 1515685) (lf 1515685)) (lf 14430036119) (lf 3342703)) (node (node (lf 774704907278172292) (lf 1008911876493148224) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1581233) (lf 882809991575666724) (lf 1581233) (lf 1581233)) (lf 1630363545429098570) (lf 117653516124167)) (node (node (lf 99516339626117) (lf 7231790284410349322248) (lf 99516339626117) (lf 99516339626117)) (lf 12953559197) (lf 2105581) (lf 83570937397272)) (node (node (lf 10671579287) (lf 936853185225162760) (lf 10671579287) (lf 10671579287)) (lf 44535120453641) (lf 3244331) (lf 1053928082765594652))) (node (node (node (lf 4630618117) (lf 98964100399156) (lf 4630618117) (lf 4630618117)) (node (lf 1053936882281627786) (lf 8781587009179482718228) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 794701) (lf 3383707)) (node (node (lf 1433735) (lf 1053959967663112264) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 882806693846089776) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1957999) (lf 123154362826848)) (node (node (lf 118209782210711) (lf 7674521149379438624776) (lf 118209782210711) (lf 118209782210711)) (lf 106115691421881) (lf 3318163) (lf 7084360458003596869660)) (node (node (lf 2617548835) (lf 5682263784414951669772) (lf 2617548835) (lf 2617548835)) (lf 5436448781) (lf 3522871) (lf 819749698234925100))) (node (node (node (lf 319495) (lf 1053942375476985910) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 7674728322658879438870) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1843297) (lf 963853892201398296)) (node (node (lf 9731940489) (lf 128650914381900) (lf 9731940489) (lf 9731940489)) (node (lf 1396180759362289686) (lf 999907981276201030) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 1941713) (lf 8633778871607937433624)) (node (node (lf 12416393365) (lf 999873890375434248) (lf 12416393365) (lf 12416393365)) (lf 6644359235) (lf 3293453) (lf 819740902141902876)) (node (node (lf 55528357404707) (lf 7305586270103599759372) (lf 55528357404707) (lf 55528357404707)) (lf 13893198023) (lf 3260743) (lf 94566053675052))) (node (node (node (lf 221195) (lf 105558217130048) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 107764488110112) (lf 1450033) (lf 1450033)) (lf 128658095751330) (lf 94566053412875)) (node (node (lf 10403111059) (lf 6051162634893771505672) (lf 10403111059) (lf 10403111059)) (lf 9076626847213796245654) (lf 991351) (lf 819738700165857304)) (node (node (lf 86322065875085) (lf 7231889363602151653384) (lf 86322065875085) (lf 86322065875085)) (lf 56629748359235) (lf 3162395) (lf 85768618475548)) (node (node (lf 10847144907794593103878) (lf 7231799298206673846292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 123159329751184) (lf 3318163) (lf 819754096281436212))))))
set_option maxRecDepth 524288 in
private def p19203 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c2d4823096bf05bc04d4b5b8a9e01c25abc4bb04b52d562e9833c969f0d9427d4b4983361752590c0710b1a2d5231fc27d066918e62dc85ae8c5f18bc0a1463782a22d52317c51305f50c062cb81fc85f30be427b8300811f01f4047455780fa155a312c05f0c49189e02f8b5a8a6f018429b4623832a2d5a310c0831691187e1e68b668c3b06545c7461b832a2d3a30ac3c51725184e1348b5e80eb016c03a407180b601c2039c05b00e507f602f81fc812701f40494231810208c20b3c07f02cd0e36030838c871701841c5438980c20e221c7c061071d080e02f82028403017c100413980ba04e209ac05d026904de02e81368267017409943a981060ea2048c07d01210eae04183aa8c1318bc30945f78c5e17da2f2c62f0bc916f631785bc8af718bc2bd46038c5e182229ec6270a7915be313856e8bab18dc59045d38baa174a2e4c5d50b9116de2ea85b68bd3180c2f446118c42186a305c6210c29179e31085e68bfb188430544f38c7e13ca2fcc63f0c21172e2e5861e8be7172c2f944458c3a11122c8c61d0bf9150630e85908a7318e429c44f38c4613ca222c5f90889004e2a080128a7b14f400945398a72004a5cbc05f172d2d56079805d16a92e6e1ec8b9a962b022458a409f810a027a1d9c08b076508260338208848302241204239811208e211dc089047508f6044823c96070224581423f811208fa1c9c069072505060328140828f01940a3414980ca052204cc085013105160328144828701940a1416d810e05b21cac06907290e5e034839687230d9c1c84af380ce2bca5bcc27d16f12e9e23d80308b4b18842d24b4381aa2d0a5a3c31d04ad0e6602280df01350d46034839886930d4429083488bdf172c2f7457f8c6e15fa047c265019e2d1c123808e8c77021c0d18ba280f7018c03d40ab8c7602aa0ffc05f03fd159e2b380aa974b011406f8b58974703a45d0c3db0191155e2ab8092973f0a3c06445718c3a15c25cec5d90a992e6e03383968b1f163c0de4b5b96b602aa5cbc269168d177607485dc96c3176c2f5c6390bd51776044826f019115960558b610269158605585610aca18dc313854d0bba2e5c1c44b9985e20cda5cbc00700e92e5616b83369727016c1cf838a8ad715ac0554b918156158431b854d00e92e3e02d815102692d2624e83aa96431584055463b96420a22312cb4903fd166609184068abf18ec31284f2811f023c2af859896cb016c5b2407780b601da5b2c03700e12d3e0a880d304ca15e22ffc05b15f915e602d85790bfe16640fe800d000a2d3a2bcc05b0aa615e45b24b5b96b608022c1c5750b052d4600980ab16a214e25c6c1c904b5178e2e585e28aaf155c05545638ac602aa5c5c27106652e2632085c38c76170a2c7c5750b1d157e2ff855e970f18b42e8453f8a7e17ca591c343065d170659185c08c5b18bc31645698ad202aa5c2c2a905792ca619d8b290b812cde59b82ba97071424224852a97030aa415d4b7f8b6e175431a8af696fb08541814b7b85560c525bcc3dd0191164e06f859296e30aa45b8459d846202ac5a8859c8b2f189c2cb4b778b1e153e313854e9687017c5a14b7582a206e25b9c05d01562d8409c4b718576074c18a4b6f8c7e17025b4cb370a3116a62ce85a9050d2d0e01a80708ab318e42ac463d96860a1a04ec0850139152e2a5863d0a552d7e040805f03862da411885950c7216725adcb5f0b2d0276071809c8aaf158431b85568b27021402280988a871ce43a581e50f2914fe05585430ad514de2c985990a6e14fc2a685e116b52db62b280aa96b72d6c03a4b6b8c4e17725b4c1c303fd2d9e1ad840d071d2d960388003026516a631c85a896c7022c1eb80c896bb2d7405545758c4e15d25b0c57516bf189c2b24b5d8ace073409945ad8a7e16b25adc00707152d66042809c8f5f13043d745738c6e15ca5abc05d006e034c0a88afd80e202ac57e854c8b0b18742c2409b810a026a5aac19902652d4e31b85928b0318e42c045d98c6e17625a8c6390ac5162e2c581ba8a7702ac2b1853b0b02059a5a7c13300e216362b986370a9915b62c686390ad92d3629f85989697190430bc63b0c2d2d262cc80ab0a7e15a25a3c1c303f92d161428b4381562c862d38afd8c6e15822dfc0b101660cda198c4ff15f90cbe19880c3065d15262a485be83a72c842e041d183a2074c27d4b41964e2cd659a863c967f140428b4b3d89fe14aa58ecb1d0b812cee1548b398a360af459bc62b0b6318ec2d845458c5a15142e8833a966b152c314851a966709fc19d4b31855e0b3a597c10705792cb627f851a9657072c0184b298a961732593c50b0a552c960db833c9647152c2e6833c8b7318fc2dc45b38b660cf42a285d0964318fc2d74b1f854e0af22bec13105bd151e2a3857c963b18fc3144b1b8a8a16f416f45f58c7e17d258cc62f0b650a8e15182918522032258bc02b005a11fa58ac27704712c4e28582dc96230c7429245778bbe073630e8576817702ec06080308397072c0e684fa872301a41ef8390961f0fa40644b0d87b22c2e034836107252c2603180e700f52c1e1928524960b0c7c2924b03839e08e2580c519090a2bfe31586078c76181a57ec5190a5218a457dc63f0c792be6281851a95ef141428d4af585560c4a579c1cf04ea0822578c3850745) (ReplayFast.packedGroup 6 0x24ac649494782be250a208c4f109d610424a1c431125711941d0853b00d201944958943080a251652e81511511250e49584650a7601944a1815302a228124a1c06900ca29240a78a12925710ac643446580d214ec031846512b1193e0df8c6a8a770e7c1f683ef07e2030405e806500c6016464f853309b2138c29d845d132e25044c684310296057c493895f01de0654327892b1376099c5ae492b817e02f416b89428a770fc41f783ed073e327c29984d909c614ec495806700ca018c02c8979126225ec4b6843304ce25d4041835b075217bc2b58195129d24ae4a284331255251605f80bd00d20194213851312870cd44d0492b8812018c232896112b60d6c6198b61075114ee1f883ed073e0e6c64f853309b2030405e806700ca018c21b845d081214ec4b8893b135a2524136894c8a771024032806300b210144a3894304da2514496890f125603c40b8807f032614ea4a2c063129a2514488819501de0534647494d817e02f4031805900fe03cc0cc8c310ac62dcc2c082d702ce0cd40d78954928701940318943129a24a42c18960928f019c03280631262251c48b8583129d327e1cd839f07da0fbc0318c951322018c4d580bf017a101c0af84310812327c21d899b1922149419f8332992303040118c90993f018c0338971003e005421989a706b60ea42f68b6b186626b426b8525058e06040934c9d858e0c7c08c8310993716c415d4c9988e6120a624cc490a39325e0f2848a992b008c00a83789927030405e845c8adf02442b7810c992312e41d94c8f8aca19442158648991b09b4132899909ba2612645cc7d132532262d98b8487170044002838a990f0fbc32e4c8580d232141cf83a114613216034806312420e6c48f4c8382ca10da640c405145131fe1bc8406825304b40948b5098fb0e7c1d08ad698f7053449b4c7980c6254a4fdcc7902a2054c4fd4c79941a053c5214c77818231d605783fe9343018c4d04c738ba6191a638c6a50cb606dc34c4c6f82a2054c50145df8cca196c1c2865e80e715442ef839f0712001c0394c6d84ca0022635c2650c4914de29b81fe98d306fc633c26d03fd011602280df00f5319605d839298c70f9c1c94b9984f62e622cfc0b5016613520e0c03d04d60704124853d0b3e08c22e5c17f1815160e0cc80f302e205342c144cf892212740e181ff0b36172c2674c61836e317e5c3851c98bb06046054c5b87c612a41b583b298b318ac303848298af144c27d4b118a6a2c4262ac4750905314e1b98482979f148c0c58bcf03113146159811505a5313e028809e980b11d42428c050c1d27c612589f086970cdc1a54c4d8116021c21c4a6d93c609245364c4b897e14a2503ca0d140e05cc4e54c498c5616c45c24c478bfa16d25bfc2a716fe0afa622c31f181d15f631585b117011446288857c988712f412d4c418c22171a4f4c475090927964f489e49873141462049e99872283c0bb89e896372c6c32149e593ca29aa620c2df0a36152431a4c3f8116021c21d4c3d863e062a61dc63905bd303e04280870315282618e8c0e93cb28240bd89e4987305c40b989cc89db13a4276841083ab07540eb84fa986f0274192809a986b0f2c1ad838f16c20eaa619c3cf06b612441c74c3181e6159247ec083079a1752067c0cf01b223f21c3c1a102d909be2838528849f0f9c1cb41c984de093c0e48238840703cc0cc805d0ac62db45b985390b2e0e1c1014049809201ea617c475160130b62458bd795fe1462210c42117ad30ae23a8488876b0ee41da89ce98532e1c57b4c2788e611e443a4be197c20e22009c5ef0025309604482770191308e07780f3137d159602e85649843015c0184c1f833e03fc0a44c1d882e306e1f28396980f0f7c6034a05940a105c5004c19855e0c8c1674253834209dc19640e184a603845ac4c178a46062260acb190ba1304e1388336982311cc2424c0f85260d4a606c1ef0599302e07e816c981312e42924c0786ce0e4a602c5b70575300e3158b2c98032cb431585c317d92ffe289842697fb144c17e4bfb853e0d225fcc5310a492fde15382de97eb0c6c2924bf3855e0b425f8c5c516322e125f7c447086d2fb603f8081062d2fae299829f06a52fa613b833297cf14cc2924be586de120a5c3cb8706792f8e1548318973b020c04085e188ea128a004c05f0bc22dac5a68b6d001207fa30fc083079e17522edc0e30aef014404d45598ab2176a1c5c38b173a01d209cc05d081a187c2bb813897c32e74039445988b210d25efc19f01fe05b2081c10302d92f76068803f077a024a2d4c245038216a25edc05116b12e9e23e8ba697b311fc27d4bd786d213ea5eac32305992f4e15782cc97a301940d280c8979f01345ac4bcd834e05025e5c34306592f2600a809a971f09a40e1808100be2db42cb8b8e978f11cc2444bc5818e0ffa5e1c27103522e8a587c1a9161d2f061ab8388977f13440644b79834a01945bc4bbd828600b41a84b0f84fa2c3a2b7c56f0ab52eee25c84b696ef2ddc0dd4bb985520c4a5dbc3d906a12ed62d885cf06752ece1ec83fe9763138426f8524975f02cc0588332868b0d142924bad805e0de22c5c5d50b152eae01581f48b0704d42c181669753106c0a34b9386c20d425c7c1fd05ae0cb25b3c4bb04ad096607d814084ab096429182548b53)) (q (ReplayFast.packedGroup 6 0x265420289a906ae10a40af8065127e019c4bb80c1015e016401180150822048c164809b12d6242c02181bf00fa004c4da84330766252c24d84a5094e03cc4dc81c11305004e03e835700b20f2c1dd865d0d5a0ea409580128823018c00f8015024e1044243843302fe26d41dd890a890f0304057802308762f3c25d83b288231acc6248688881713b424a43ef895a0902142c1e300c601a401a89b108a60a1435c835f89fe0d7a142c06303c601a4032893d014a264c0af80351362114c20580bf017a04c41f78697050a103e199899c850b018c03483091325078e01a80a500d201940f183a1073a10a4217828514ca2a440a8840b8cd2197c1f7c50306bf145c2a58628850b01a4032846908da2b7c5338a9302a219a432f85030a2e18ac31485b10bea104426f8525058e0af432c41e3806a10bc01a80a5050a11a403481e3080a31f456c41e3814a00d4142846908d6103c0f18429080a197c334850306be14941638b3b0cb10d7e33485030c92034c034806700ca121c5758a5f15620e141c0840b0a2e18a41af83ef04da135c57744878a060e7c28b862b0c52181c2fa84ed0906198a207c069080a0d76544839f15150a16142840515190a160348285080a2bb2142c0d303c6019c0328429085e101432f86490cd2298456d8ab3070a0e04281840b0a2e18a41af83ef04ca089456341e3880a01a403281e3073e25120f1c1e308d229840a88a8c83c7297c0a88a8a83bb0b1c2924035806a1afc36386c30a0211cc28b862b0c0e314c35740a5814a01a40ee8a39192a32120eec069014a28ec2348035014a0fac36186c70a02145c31885e70746071e1b78406814b029401a81c718ee0e7c0328a03145607743308151142907762b7830f044a14ec51241c7814a0e741cf80650852071c2348a1501a631bc2178067143e0194501865f0c9219a41c2840b081e0e0428b862906be0fbc1368330838f325451a40a5806a029421584090852018c033891700ca243c48d80bd00b2194c33086c718ee24941e28487038e0d7416c8569125216b45a686c306fe089448c821f122a07740df81fd05ae18fc48e41dd8ca6016419c830906160a14349868b03ba078c094435d80c6036c48941c780ca018c4878195122502960318927014a10c40318067122e0194487891b122606542348925078a0e6c06d835d070a102c20781c7090e0fbc041807f124610cc488448780c6019c48b8265044a24620e3c06300ce245c0df81c706be181431484870a2e1b321f7c1950c490d7e0e381c509e50d760318067122e019448780590ca21ae416dc33105b312441368b6d16d60e3c007835f06ba2dcc16d82d90707145c2798628814b10bc0318c93124d00d606080af00c6117c01a83ef014a0ffc49240a588be0fbc01a80a500c601a422f8c77135d055e00f80150a6614945fa831f024d02960ab803507de02940318c77043e25aa0abc383006a0fbc0ab806700ca018c4ca896f126e065421884050812136c2728991133226141ab83d309220364636838e870700d41f7806700c6052c0af899512de136c1c1899888cf10144c840a587de00d4052815788ce18042bd81570c5a018c28e866902be254a247c06700c610144b840a5818202bc1f783ff01490e0e248857e814b018c01a89b7132a10140af89a906ae010c1c180a5044a262a052c06500c624fc0ca806712ee06fc06c80a501e90e0e031807d00fe1924485894b035e05fc32540f584ca01642b1856918d614e45a68493091e03d407b81fd09e604a431485170cd10296033806312ee0994032893f00b202941c183cb03fe26d42ca853901e610cc4a543ef806a019c03283ef0ae210140af861f0ce60e744a180d318ee2ac452f81bf02a22d94324854d044a2d4c56282650c460e0c0ff4943880a31dc545467382be10c4204867300d231dc5484673806e02fc034806700ca007c00a802101a619cc2728bb1058e049c0b78185193a0c940c082d7047224ac5278a6f02a22c82495c06900ca016449589df14aa023c529492b81a6054430d8b2114e119ce069806900ca29940a8866916ca14742a686290ae6198c332861d08e6140407a80f709e5187e1f780350c3e0e7410f806918ee2a9230fc571080a00d430f8c771545187e10f83ee8aff199408c84410ce515c601a80c1015e01a42b883ff147115c601a8023002a0e7463b8379146515be10f8a188a77019c50f826501aa06fc0328a03017a2854637861b16ca0b5c2a68a2f16a618fc0ff8491147d0fbe01a80c1015e0fbc1ff8a2a88cb29641f8c15114fd0fbe2028069006a31dc1f6cadd03730e7456c414f830a026201ac06900c614ec01a899318fa320401a806300ca041c0b1853b00c601a401a899300ca296c0a78c86806b14ec0348065006a24ac533403587e20fbc29d8465128e250c0a583ed00d200d451d8a130ade06e4007800301e6282c2198a3707522d6c2f641b980d2284c0dc8b65043e285a0dcc19500ce01a450e80bd00b215342a885730afe15040998167037228b416b8a0b067218fc2198a3d146e09b430f456f817a01a400f816f0ade27440b9816d141515be0578bc8806b0fc41f7853b08ca250c0a580af00d2005401a80ef12562a4c2b789f916be019c0348ab7006a04342b8855116ca2d0c5538219159515be0bd856e9257) (ReplayFast.packedGroup 6 0x19943698655036a0b62011c0c1017e135425c84d902ae008c292403580d2018c4ab895d07362562010c00d192a004c034806300de008401a895900c6255c031803d044a254201ec06300ca023c496840d1226057c036846d07a2099401e8525043e05cc05280cf025100f622385230079023e1cd806312b900d6010800d18f10086037800d192a004c0348063032e008448d899313220f441cd8357132a00d4047890501ea053c0c28321091d023e031805900fa0334646856a806b018c034899300ca24dc20683d10bc60e3c24884db13310086037800d192a004c05f806900c601640108035134a24840af81c1121200fc10182c708ce123c112816f193a262411c82d7011e2602101c447176208ea0e0c15f00c601a422380bf017a05cc07a846f0a6a103a07ac46d01ea14920b9c467029d03d628f8246806b004c2238c95001a03d428f846f00de00d45d8412b80ca018c49d839b127d03d664a800d002601bc01a8bf88087018c6428924807b147c5d8846e806b02fc032806300b2008401a893b121e057c163848f043e119c0b78185193a24bc112823911f60b5c0218935011e24ca01ac21f081a111c290846f07a2065c0578015186e00f411280bf00c6008448c89651206057c23380f5047200d201ec5210a46018c06c8265014a04a448f890712ce057c0e0803d025504a605e806300b2007c1ab80f5064a0c84247816d122a23e448881bf008601f41018129186103d6214867a80df003464a801300d2019c032806312e625bc498891712e210340af839b12ee2ec4233821f0852053c112867b014a25b2006c06900ce0194006806f074203d45578a1d149e2ad453b81511762057c033806908ce087c0a782250cae2a5c4f7824b155503d60378039001a004c05e806900ca03d41bf83f108be11b421680d3032e0cb45148a5b0a4a112c247832118ba053c1ae8a7302e627d2247c01f002a10bc093444b80ca01a452d80d302de0d72196c46d017e02f4034806508962804292832d067e28b2196c2251446186c16b832d1459112e05f801f002a00840af8525058e119c093814f044a05bc0c08c9d04720b5c495442d817e01a402c801f002a00845098a8102be14941638467024e053c112816f193a27ac53d823905ae023c53c43f1818231d41bf43ed830210da1bfc0f500de0e840068013088e02fc05e806900ca2b7451c815f044a2b241f68431084e144c0ab837e87db01940348a65017e02f4548846f0c3614d416b837f866a2b921aec15116ee01c207ac06f074200341ae80f500d2137c51c435d80de0e8464a806909be0fb216dc54d00e103d60af806f07420034009822509be147c223806900ca01645328ac9152211bc0ce81510862192433084090896121a037c00d192a004c0348ad7146201bc07a8447047714c423740f580d22bac0af806514ba0d7423181510cc101be64a800d00d2019452e8a8902a20fac56b8a3102be0e8c2f386690c621472011c2c70621003607a842d0bbe004c64a839d073e0b6c216837f07a2019c032806f001a297c52684e109b608ec5d8824714c6291c16389dd04da12440cb80230621003603780f506fe0e7c1ce801307a23254033819d081a054432886b9043e08941f88ab115462b140df800c87e3019c02c84db14ea0b64547437f873a32540328a5907e20dfa216c013192a0e741cf82db0296057c1bf42db80ca27fc20682da86ff03d41cf839d192a004c034806700ca0fb452c8aad091e139455f40f5873e0e7464a8013018202bc034840905b603d40af842d07fe0fb216dc3d100ce019402c8a3313fe286c270819d09ca091c5088a21139e054403e848681eb004c204839f073a0f4464a806700ca03d452f8ab1033a10a44a1805901a6054432482db0cd10036006837f18d503d606080af08520ffa036c06500c6065c0ce892c801b099406a8059090e2db40a5806d16d603d41c7800d03f22dca1fbc53f07ed12961178af4892713dc213448f87a201640ce840d0ca2121e06a82650baa15942a6800300e1119e00f801506420c94093441183861892180c1e505820a16623848a848f02bc00a8c37013a078e25e8524829f02bc00a814e814b02fc0318021048608e405288ff048a24020eec50516d22c7a052c2470496258a01ac24912f9004e01a80a500c6078c0098469132e257c03181dd044a26320eec06500c625040ca815f01b2077411dc4df02ad0776031806712f209940af8069136202bc00a8bb109b60b1c61b89bb062224341e9849100470b5c03e86268027078c0528063050a004c4db839b080a26aa009c0a5006a078c142846b00260e6c2178063091e119c1e28023000200140ee840500ca018c02c801f002a24ec4ab8525032a036c16381c1024e09a464e8b6d05ae0c02011c02303bb10141e2806303ba25fc13484d7192226b426789a683bb02fc01084bd097208ea011c5250046070605f8063003e005401082c7024e1014192823912fd008e0e08225004507061e280dd025707740e1826901020194031801f002a049c20285251276060464e894905ae080a011c063080a261a009c03508d602940f180bf00ce018c02c801f002a00844bb899502be10144d480130a4a0b1c093816f064a32740c2823905ae242c4c1803f044a023c4c54013850a078c03180a5006a))) (q (q (ReplayFast.packedGroup 6 0x15d429e84010269281607d814492270c7c4894a0380ae07d2369c447086917ee0918c188a4f140426085268b0310dc21d836b0da5114622881670b0217ea500cb7b06be27fe0b28bee93f708b45dc49f986560d224ddc31b1375277e4ef878c93e30ec421a49ef845a0c4a4efc9df0c56181c3b9878f08e6314c3be49eb8b6e2e024efcb2d0f2527761828b3093770c145e9490588ea17f43088905090926e65b78314936f015c4a746398a1618e24dac50b16362c9a1fac0dd07e926ce02d8b909363039c03181a9174108f61e5835b0711075e11e823903ae12c24d4c9a90b9d26be2818b3a935b0c7c4d5c533181126a62e189a785520c524d2c16516f51a9600686a49343053419e499989f213d417f49978b620aa435c84f293270aac16e4905920a076c1168256931b075412041178646045a490c31b1241262e29a846e80e701745ae400f82a201cc1cf81cd0c3a003c0018be09313011c03d4987864230324c2c3210a49260e15189170a46139a4c0c1db091525fe154810b1671041627b810492fb0c7c5f5420f841e0c0a17ec4f909ea0bf24bdc20503b124ae27f892a92f30c7c0c7497783520cca4bac435087611640d180c892e7167c273428d84ba097c146824092e308bc18b445388a610da4b7c4db0965246e4fd895318f6246a4b6c245067525961228bb88f8b1f0c21f87c492c714840c74961957227c454c494f8116253a4afc3db08b9257611784a292b705ac21b4959845e0c4a47dc0b111f5255e0cf814292ab2af44f9824b153525460cf80ff0281253e1b18030826b03bc09a494d84ee09022d9c5b3057524ae284892a89ab09f426a494b87ca0e4a4a4c50b17ed18be31782f8817705ac05d89478da610ea05dc435086e0ecc0b580ba8c73188c31c8bf6928b05a421b4943845e21024a0c4b709a608e2088c111006124fe15882b3006124f615a82b70061121e02f8486901b14ac5c483168c031804406493b82460b5249bc1690311045e08b82d4926b04fc5ff491f89fe247a499c57d165924c625d8b10850b0a1415d492f88ea314a496c0e317b524ae28388e892530e9c2514927816602c419a49258fe2079441f492386c20e52490c30b17d5247e284850b10d1152e223854a923b10fc4114919887e236a48bc53305460d4a1fbc3f717051a2e3458406920f180c58c82c185820aec08384ef120e101a48ac1ed03e600c2489c30f17d52436486851c92230374487c2670c790e0e2828382921b2bfc4f4490b86e601b22c8c5670b221142484c1650311241e1b7848886bb0d74482c4750941240e0f28c0492032c9460a82bc91ff079460848fb818a0ffa468c50711791d9e14182810acd1b4e1f083b28cb7003432d46cd801a1a7634e843f0d491b1e1f086c28d271a4c203456d887e224a0ddc5030a0a218a086c10d0ada06ea361c36307651afe27f8b388d7313c435c40438892010a35ccb2f080d1ace03687ee8d5f0794356c4ff165a2c0431584ef19351a6634c8441087e1e0a34cc8d508861e42147c28f04551a5e22087d087e3042c0d683f08d270464218468b86de192a344c36300ab01541bc4685914619ee220876e8ce71e6422188da8ce306dc3704669906a1996220874c8cc7198c3c2843f0f25198e221844111ad198657b8c290c52118457d8b268c13182421f84410efd197e30c865d9116110c3b34619887e11043b1460991a2110c3c644978c32182424b46598cb2208422187468cb310fc22087428caf208c22187488cab015c329c053080d1946260849f169609ba2a2c5450a31192e5eb8c548c931304283852687070a9c1c14495870a146c318860b0929191623985011601143e153850f09e50dfe23c84c106fd13b62768af68c7f0a845cf462d83ca188e15382ba893f11e4260849e8137013c04d462187aa18f230fc27f04ad1806260880a8bbf038c04d457f89062bfc596457b86d611fa2b8c3d707c6139a2b7c3d7076514fe1b383df076514ee5aa86468a6f13fc28388f489db0a9c59b44df836206b4390427584ea1da2267c1b10dbd129e0d68c28865b0cb42e240fd81fa049a247c00d0d5511b6006869888cf0684199444b852e097a216c50b0a51103e5968b1d17710fde196864287e316cc58f438b827a2ffa0e9cbe303a62e021bfc38509290d7630886450a510cb63168b2c85b300343424275835e1c22123c00d0ce1080e0e7827504810706015816c836b142c5a0418580ae0de2039c0d700e504e60ce813882e70f3c31041578a6628220a7c1a5173104ae13a8b0282530ecc1b18406819f124406740f583ca0932067c38b0a6d03360d18c0a808713fc02140c186c22eda057c53309cd0296192808f8a62078a037c04b00f501b6280847318b2146202cc49118cd003664a800c80872cd4293403d832a03642b2403583ea08aa011c19d081a04d2006c00d0043041c2034013832a034c1ae400d818202bc01083ff001a325403480630026264c4c8839b1329004e64a800d00860084009844700d2019c032806300b2057c218806d006a109c2898023007a26cc4d28973135e0f5413680db08c6194c35f837307ed00f664a800d0086057c009844700d201940108431084e144c0118035081201b4033806307a204ac01e839b08c625c44d684910d8500f6033806300b225dc4dc84910d86) (ReplayFast.packedGroup 6 0x2ab41ad89d082b30bd419b40d381fe034c4e883e507be10f2069c2e913aa0fcc4e280d30426271c1e0805f01fe26fc03f80a101da05644ec83e907c6275c4e9819b06b6159c2b585850bde059c22183a882b3070c1e080ff137e028400c80590922166c20885e3033605644eb835b07c2274a174c0d30426271c1e080b5139a0fcc4e280ff137e028401283d916f20f6c4e889d913ae12440cd841081a729c447c80d31381084e4e6821313960ba4539421387820fcc4e2805f01fe26fc03f80a1003215a45b6856b169a2dac2f7821313b20d641ef83d713a227542488a7702b302d430a88f902b201ea1acc0ff137e0fcc4e2802b0482274c1e0807f0142017c2b585ef09360f04016801907560d641bc89ce84270f0401583e707c627444e9835b0425109621b80230b1a27441e289d5084a0f2c4e9442587fa316c27d842508b916362118aac88c7007c0128023019607ec06483dd13a90fce17583f287eb085c14c88f887e700ac104429984220fd2109ca930755067e0c989c08143098401580a1033e0822099c133042627020cfcab5014105861cf8ab6818310245c989d08143271413289c90046009413080a1139a007c0648269138e00ac58a829917d1028600f89c50182275413489c704ca27244e6826d13b2028413080ed0056008c1f489d7066e0ccc12082d7056e270419c83430956118c27d82f50b1e26f2060c26d13b2008c1ee83f280472adc0b0802313aa03044e880c507422c2c4e74161804627540b083c313a60f1c4eb80c1146227420b0c58d11f205842c688f9004627540fd819f0c3a08544e28191016201244e1864f1519187603f89bf034227322c6c9c1004627540fd89cd034a068455f89bd137e308c03b855102ea29920fdc0d7156d067e55b80c113a2064406281fb0726301c1b089d3139e020c0cf41fb842a27140fd89cd157e163431b419f807226ca060c0c1033d086e1cd8bc08183030420689d70352273206dc2291429030601189d513820f1406d800f156d008e55b8215138a017c0c889cd034a06840d48abf138226f44df8c2313ae034c03f802313a22b1410d81cd0c3a272c2048225018227244e7826500722bf210dc9cd0352275c55f81a11382034c01189d1158a26fc03f8215138a017c0c8855116ca270c10d8566958b0f541e689d91592274a10dc215138a09945624023939a06844df807f1382034c0d489d7034a26f46118abf042a27140c883d1081a008c24381cd139215445b2821a95930d9c6314ac782a2270210dc21b13852b1610d89c88b1b163403b4abf834a2ae64e081511379035606a8ab794e223e231bc1a50342270431b89bc956b0b9c4e6419f937a067c559c1a7086d2ac61cb89d0955f0f4c1ea83cf13a2275c51889d28427054410988f88c6f18dc4df420b841617fa556c3e706a1082e01b820a8427084c4e54aab939208944e54aa7882e275a54dcb2313992a660a089bc952310242068a90895b12b421d4a979796272a105c9cb0416270a549c49b0481087610e89c28be3018c07280c88bbb0e7c23489d487e7099413489c90bba271a1dac3dd08d2117211ecb4f1841037613283c500c2037405a83e907c6275c4e980831382065c23185d516da17c45b5823d0736273c0b0806e847b0f141f9823d076a1034037815913792a460a489bc8be70f442f989d6951f035c03a4a8d9392088c4e54a8b848a0a1a175c2eb13950b9e17389ca882302042084a89938e094c4df4a7b8322065c0ca89d7137a0f6c234841b08b90b6e100862716a6000416d4a799362155253bc01100b105860b089ca93630374136839f019d17ce1e583c513a6275404589b08aab23e410ec21d13950fd64e4826701ba0e7c06789c507ea0fe610589ca87eb27241cf83c501ba270c01b80750aaa17cc1fa843f07f1085610a89ca94eb2ea40adc15b139529ce4e08193137e056c4a84a718452272a537cbf1134d28de1928095031d281e25e8297146d05de0bb8a06883b107427d4a6781a62dd2232c465132116a606c85a894ab295412e4a65833216140b34a638ff61ee40f2886a94c3039c4c448d18a12234252fc1b719111d4642684430ea1297657b8b1d15e9295600b802714a914ee29d8b2694b302140448b5694ab0a5c0fa4a53810a02246214a4f94fa054452b4a4d817202dc1994a49811602245dd4a478052005c1bc411783de045a51fc31b18a128f6281864a947710ec51cca1b086928de19081ef04ad26a64d4833c838b06fc0e282ba8baf17642eb4a358df2079439540ab81ba02aa519c2a9045e0c6230fcaf5067608b430f4a2f88ea28bc28c4a31882e0e42517c62b0c52278e325817b86de265a066c43b019a10d2086c01b175903be0778195021905de0bd817713c528b61838bd282f705ec4f140cf87a6033a515c279048128a61ec8396944b2ca457a44f189e2104a4f1c9e702e2278a0bbc17714d10b2618d82c906a5288e01581268067075411c40138066004a510c36506f11b0e1eb86c2943f0e9c21a408d897a1f5c04688b8943b05b450bc019142d286e0d1816c9433069c0a349e1810201fc4f040ab84ce02aa50bc02d06f1163e0ca8a150b1e04ca50ac14d1395255e07f89569427051c0a280b1003201ea508c00b00221892170c05d00be0b82505c045045514f625e8b468803)) (q (ReplayFast.packedGroup 6 0x2041e28a7111f20e7c555826501aa016c00780230baa2db42b0854d0b2e102403b81fd029604c40a189bc8147098c54540a1873e2a3a03ac533130500de4e889c500ea270c01b89d913622ada03ac26500c207ec1e0800f004629e44ec83e307d2274c4eb808306b6058403985690baa2db45a6854d16d60e2454882d700ea155201bc26507c6274c1f489d702c2020c0fd83c101ba23e401b89b300e7065c4e040598976097a01ec9c111f2054405180a701520164033803d138a27244e589cd16460b5c2bc405980e6008c02c8273174501ce0078027002e00a404589d3079631944e8403d833e008c033803d138901664e489cd138223e402c89c50046067c173833680b3067c011803d8c360b5c19b89cc801f03fc4e88059137e003c1e883cb0432275a007c059137e034c4de80a101da007c01280230272275c0398133020227641a883e90192003c4ea863b01ce27044e488f902a200f2007c1330272275c08089d906a2084c03980ff13a2034c4de80a101da27040ca800f0aca036c47c410181fe274408089c5092204e44eb8133042601cc06989bd01420f740044133843a01644df813913ae10cc4e980730202271407f89d1092230d44e6849d04ee271a039c13913ae01cc0fd80d513aa0ba44e4407381a626f41ee83ab01a626f4039813105ae273407f89d100ba02845b6854f026604044e28059137e034c4de805d014200ac2088625138e06fc58a8253138607241218339168a2722099c38500ee2ada039c9cd01a626f4204813913ae0284076801f004a008c099818513b20d441da8b0f00e6270426e8a15045203aa0c2c101138a03fc4e880a109220eac31341338272275c02c89bf044604044e280d3137a01740508b6d0b2e04cc4ec8279172e271a099c0ff13a2028424882008203040409c89d701a626f405080ed0056084c099818513b20d4410482d707ba2dca0c2c185042e23e407f829913a104ce0c280ff13a204cc1fa89d88267034c4de8359025e04c409c89d70426017405080ed06a2159c0e6813286b3034c4de813913ae084c05080ed00560eac1ac83dd832a27021d5c13913ae016411189be86b301cc16b8208830b04e44eb821300b226fc06989bd014200b400f8025004627541ed89c10192065407388f902a210cc4e980830bfe00e401b89cf030a270a111c083043310cc4e94213803e009401180cb03f603241ed89d4827304e409dc215138904e610c89c901fe274411189d9092204ec011835902720b5c109435981fe274411189d90922034c4de819d081a02840044223843227241398351044627021a8c02b0102020c4e383ef13a5088e10c89c904e6118c06989bd033a03fc4e8840d014203b42b28151142a088c47c421984322ada138c4910011086606a80d3137a067407f89d1081a028401580090922276410c80810106271c4e9827907dd086606989bd0142067407f89d1081a03b4563856480130024508838e80b3086402c89d901a626f40cc807f01fe274405080ed003e0094011827308c609c406485f101d223e44e089d502a20f144e5807305ae2a6a138c05913b2034c4de819900fe03fc4e8805d01420f041f183e907ba15ac4e989d713aa178c1ad840d02c20e2210cc271139a0b5c10c835084e3272410c8215138a03fc4e880d3137a273413885f311f2186c4e042719392273406a805913b2034c4de819900fe03fc4e880a101da007c012802316e6102420689d7161e0ed453880ea8433087402cc215138a034c4de819901fe2744050849107a6016413889cc80b3008c1ac805901aa2724109ca971399016607f89d107a608544e2849101a626f40cc807f00ba02842b4856b169a178c1d582191392084c02c88f9002200141c7813115f9086606989bd042a27144e580ff13a20f4c0cc80a100fe01742b48b4d0922086463489c2875703fc4e883d301a626f40cc80a100fe08544e284910c4d0d6607f89d107a608544e2849101a626f40cc807f01420b5c313813981fe274406989bd01da007c0128023019607ec06489d507b60f5c4eb813913a50d46011833684e309c413b89c9138e035420842e9803e00945e189cc81ff00b41c980d3137a02840768019016a0f041f283df07b2275c4e989d5033a020c0fd80ff0aca052c03d8ac711f103fe0168409072901d603a800503f9034e06980ff043b27640cfc27d139903fe06980ff139204ee13889cc81ff03fc4e280d3020309ec4e640ff81aa067c06980c701fe26fc03f802d0202275c1ea813b11f2084c1c989d084270354248864f043904ee0cf805f01fe26fc03f80a116da2dac2b48b4d004604ec4e8849100b2189c008800505ae0e3c57e84090296051a09dc0d3018e008c09d841f177904ee016813b06a10406016821307920f4c4ea810113a1084e06a819f01fe26fc03f80a101a6031c016802304262744248862705ae29d2109c42306a1067e07f8159833e26fa080c423176d034e069810113a200b41c9410182022764012801f0046034c06480cb139a0fcc4e280ff137e01fc050849107a627040c982e88203009400f802301a603244e683f3138a03fc080802d06b20eac4e98159084a13ec2558337138e0b5c09e8b970b2a17ac1094159804605644e643ab8952056427d435981a613544e642e9972a189a109c49b0756) (q (ReplayFast.packedGroup 6 0x262208bc30d022d0a6e14d853c86a301f44f0434d897225021a3c4bd05190d0e1e489108683140c24a40bb803202ea175c361080d0ba60298b2a85cf01441b1837885b70d041a3852485a7322c56e42c1858206bc0db876c8583133c38642bf8a7e10d2151c4bd160d02a609880a885330aac28842858a120cec639852a84fb041c484427b835a0cf213bc4bd162109ce2398c5284e3264c3098af484cb06b45c38af884472104596862b0c0e20e440d883d08e6314c413421d8a0201b41b78b3f043318ac4cb8628842b293c4c74213832e0d7a105c975075e0324104c45b1289080629a8bf483ff02042ce41fb85520afa0f1c22b039f09ec10441cd83420cd20e4c6970e6506fe5d28162837b0aac2af419f83ca181c2d882c0830b11c42748c4b096505ce596835f0c6a11845aa415b936a190432385b10b86174c0ad8b8482c3111c230843702ca26a20adc33d0b060c520acc4ef125105561518533001105465d38bba8277106c4ab41398836286209bc0a108fe2c5c00d812682670aa414241018a1a17d42fc840a81ff062c026818881db1284620831281d30c740f140dd809a177a06dc5311811035622b894481a712f40f8844a819f134c5df40c1835a317a055c325031102a628e81550a8e18ca053c32103de28b2050c02d003a049a04cc725087e1c7a048c49f08f2125a041c535063e0d3203bc4b9144212c2039c269082101c627f868a80d3059421d83a70ca1016e596862b0b86280201ec0d90c7900e61558131187100de5f7835e80230c8c27b801080470dbc4c0401182460b4c0ed840706de122a007c0e30131002e18f8be680130c7c1a74007878e03441dc81670b1216142f7855d0752001c048400586362772001c051129d000609d89cb0002099411289c880030004538800b006e03ac00189d3000a033a001c009137a29c41e783cd0005002e0058a9b1395002e00082d7001e27140058009137a00dc53888f913aa03a44e0861b1391003e16b800513a2029c00489bd006e032c53888f907f2270c00589d5138205445b2854d0ae604dc2048b9a801700144e883c7183a275a002c009137a29c41e283d307a22754001c9d9007a275a000c009137a29c447c8ac7001226f41ee89cd000227140018037019629c410588f8800700dc007808100fe271c4df81cf070e28dc58a400194e223e400489bd158e00244de8037019629c447c800b067200042a885411382065453384410379000601b80cb14e223e403880050002000a002c00907ba26f2001c003139200244de8037019602d453888f900b617545b68afd090e15342cb8005081201dc0ff83851561000e4e68009137a00dc0658a7111f227040ca857913960b5c1a18003010201fc5444003801226f401b89c1032a03a44ea80cb016a29c447c805b0baa2bf42a68003007201dc2b289cf073e0302004c03700120a74005c037175e2732004c0690156272401189c504ca01a420480090a9a17645a9800b00e6034c0ff8011071901ce53880eb006d002e004854d1392008c4e2826500d2102453888f9073e2754069841b0016275a004c9c90046271403484090012106c4eb400984ca0f440398037019629c447c805b0012034c4ea839f0105008e007802302b60bac0a040838ac20004050400b87a2176401b80cb14e223e402d838f001601cc2ea4069801e008c0764037806e2744054806907ca0372034c03713a22aac10a89c5139a008c0348c25138e099406a80830aa616b454589cb043e270a041c0ff0106275401b89d114e223e406d8b93139d03fe054803713a203fc4de819d154d03fe01b80ab883e2742054c0a9138e00dc4e88069004602ac61289cc815729c447c805b1556035410a89c504ca00dc4e883df13a60f944eb88fd0b4e0a2419c80a9138e008c5f489cc8153020c4ea80a9006e27445558215138a099453888f901aa016c011808116da153c06d89cf06c2318c1c989d9018e02ac19c8b8f1399036e01c83a1151d020e26d803713a20f640348a7111f22aac10a89c501aa008c04189cd184a271c58689cf007203fc2f6854f0b2e01c406d8b9681ff00dc4e883d907260d5407f89d313b2008c03489cd184a05cc4e34083955608544e2826501aa03fc4e9808314e223e402d80a9006e27445868a29139e00e420f8ab915f903fe01b80cf980e2742054c03713a201a40118aaf13b202a44eb83c7079a27544e9819f16c502a601b8c1d13a100de0078023006e029c05480cf081203b60ad814281bb01cc4eb40db85ae003c011814b025a2a6201bc03713aa036c53d89c081b708544e2803713aa034c555826514e223e406a800f004602a406784090292050c16b814b05b5034e24880d2819f036c1e880cf13ad036e01b89d5155608544e2826501aa09c406940cf806e27541ed8a7111f2033c2ee83fe819f00dc4ea8aab042a27141328a7111f2035406780d2815300dc4ea80a901a7136c4ec40a9955608544e289bd006e275413280d500460f4c1388409081a275c234895e806f0dec5558215138a099453888f901aa008c4d88037073e0f144ec80a9138e022413c80c900ca26f41ee864d00b617545b689b30ac215342cb800500ee04c40fe40a9842a271453888f9155626c44ec837b006e273413e80a907ba26f45e8808702b102a610a89c50386) (ReplayFast.packedGroup 6 0x115421a898b075a0ebc2b7431b887e1c62126c43f1119080619580c882bf22dc221877881df1ccc22187cc811b053407740838342215417480830ef61434155850b119210bc07484290e2e1f5c4608131011a207461d862c811b1dec07487d70636080406d808d119608bc57a85c70b4a18442ae824c8107068424382e90342232404183c9103a0c7c42a80a50fae128431681650b5e114c0c485b911820a640af871685d3068424381a1091e0684464885506ae2074298842f0e2e0a8c21482e907b623021abc1a106ae123e2a7877a86af0684443832f085e15820d0c35700b61d4204ec5c302ea2dea041c31f07be020c0ab8c13035206844c58c3d01fe02721abc35700b6123a1abc3570acf0c7c1af84471762262a2b2c3b109610d5e02d83568a7b14ec314435790a6210c1ab885118c20fdc37e842b109d0d5e1ab80a5085214f21abc53102460d5c203835f088e10d4361823a8ab308bc1ae438d82620aac1c685108a9f21544438441118e0eac0d6854e8a772bec5b7853b164d0e362dd838d136914ee2238558875714ec4ff83aa8ac31c5c091832310aa10a406a829d1182051c14c81310b7a27f449c85d102a60cf2055c165015515760ed85e1147e0e9c51d438d888e0e322accc8316f5155e28b862b0b8615564848b7a8aa706342a8c40705ce10ea16ec535001106d6116818480e70aac27f833115ee30a431586290c6a06d40cb85c30b72174c1ea8af505ba0cec06c8072847f075411f4489834210da1ddc4750b8a171c30185a50c22122407a83bb0945153e21787168a9b110440a421d88e608722a3c6d908861c422a0c14b086114fe14c8af50f9e08bc45f453d8fea1ecc29e81e50af914f642a8af9109d143622088c689e71dd422088c2852b0a54221844111610a563b9843f0ee10a2e14582950191137645c84430ef5134e3b0844310fd133e5ed84068957276c525824914a112a6154890289430ba45b8449d86de125e35c838289230794099448f90a210fc42640fb81f62312243c8b9087e231a236c815087e2042232c90d04450ba6174881c88c725440c443cb82460f2a21ec64510310ba60f287d6853b01140c74291853a0a42002c00505d105f6002817c821f0014087420b800a082a212c0050c7d0546002815082ab00140aa40cf800a033a211c00516c5000e0028002847b001411e4411800a26da148c005052101d60028074881700144ba43f9800a253a1fac005127d0fce002893c87e3001448b43ef800a24521f4c005161d032600280c880630014018437793d6183a1abc32318110d2e0d6810b19110c2e29f842685b3076c5b8409f813e313c0268406859300144f88030822302fc27d40fb887e22d205fc005174d02f6187834880cf12ec2924065881a0f3a031c005023e044200ac0fb02850016002829f00c900361ab8376800b1b3400a848f085210bc002806500ce018c006865b05b21a8405e868f061208ac0ed8932817b2be4314801f8b720a9c288400580ca14d405f80bd06360014185834a802b123c36683e903b6019429a801f002a0fbc21782c9024d0fbe006810700ca048c1ef82d906122dfc34743e9820e0194033806304560c24185800d0d1e077416c43df8a6a091e18f835280cb0f7c032800d08da196c1f483070d1e1aac1f784a7048d0fbe1f48123192a101a1f4c00d0d520b6400686ab0a02146c314862b0b62181c1548501001a1a9c23984f317ca1ae21f3c96d15e90f8e192825687bf00341f143dd8a620f72032c46d091e01941b783df07ce166408e82470182196a1f3c46d05b2123c00683e70d4a0fa46388c5e87d30f7c08c8441048d0f9e1ef8107001a10a44d786a080cb11b41ef8065085e101408c86a514fe06c4123406587be196c202806500c611921f1c42f0d390f7e032806302c6246c32d43dd897a261213cc4b1096e09e401941bf8312063c60f81be87b704c431c43d9887e110c4ef423187fa139a0e1c1c304d208c21e9c4bb08fa08d425943d187a206640ca8a6a87a329040c98a44879f086c2ac8bdc80ff01fc5a443cd9166110c3ba43cb860e30621e4c30b12f90f0e19083250e9a056c3c583c3064a1e143bd86050f3209cc3ce43c7846a11f44bd43c396de2bec4d38165078310dc22385090a5501a632085c300d2269a1dac47d03b10eae2e08b7a83ff03640ff416181a205821d4c43f0f0107c61558af7185230e431585c30b062dea0bec1eb03e200c20b0c3b90786155a0adc429063a0c9419083a90a26056c0b08173076a058618e8321064a0ea4289815b02fa058432e417d863a0c8419283a90a26056c02d87fa82c30eac1548161170a32242d78175137105860be81791351056e0ad88350f26228c43883f108561c920adc6650cf61024220816102b50eae02d875687530eac1d4415b8e9a056c3af43b5863a0c9430c43ab806e0eac223835f064a059418e832108561a1433489a71352171458c8b8502fa19c43c943ab886a0c945ef8c07084d0ea61928662871f0d7c28d84470c560e3621b85c31349056e155815b164d0e265bd8b89164d0e1e5138a7d029a295a1bdca17080d0d6e50b8a3a85830b044508791035a1c8a0b8c17106790d665ef8436823711d44f1410f821e046c01843558336059a05dc02b017503a629980e884370f1410d415d82ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4c405585e3003e10a4055812f0b320dbc28e862b0c0e01aa097c01f085204ba098c429003d04be05585dd0a3a18ac2d8860718aa0dbc203810703422e140e340ab803e10a4097819101560b0461440ab8a0a145c31585c30aaa02ac0c8812f0a0a145c31a85d30c56170c2d8801f044604c431140ab8a0a145c31585c3038a048c0558b7a838b007c0ad812f0a0a145c31585b104462c7c08385050aad0646097801f0852228421f8890826310a41f387e9164a1bb2097c12f026217ac03941318a0a007c0988429049904c628b862b0c0e007c62a836f0b3204c2097c12f003e064428285170c6a174c31585c3038a10a40fe84a50dd507f62e88b250fcd071628285170c56170c24e84290cc212943d541918a0a145c31585c30bc2141428b862b0c0e31541b785c30b62101c0838b1f094a1e8a0a3c4290c1104be00f812f028e0c440ad80d703b613b4411843f085220c20a3c5050a2e18ac2d8860718aa100421481a1125e1bcc6308820826310a432f412f803e056c28285170c56181c188812f111a27a40ed80d6825f056c18880d703b6141461784290c31035e14b84bd0c9902a621f885e80d731542ee401f8342007c1c7806b026202a4188858f0a2e19941ba84790b1e145c318860b076e0e1424c805f0bce18ac2d886290682130c26281c503fa165c31d86950e0208641b7892315e20e9406b8b6d032204bc0a38a5a8433086428b43b790ca1abc3db437588f218c4305862b0c0e1fe434186810ffa1e841c2834113d211dc0ef81e7093213140fe85950a72100c156855e838f181c30e40a98262007c2c780a90a2d04c600f858f0a2e18ac303887910e624bc42e406b871e163c28b86310bce18ac30b86070246101c1b7806b184e02a462a886515e211443dd885b076e2572054c62b0c0e189c43a406b90e6315443c401f8ce2007c2c7851700d618a42dc862b0b86174429f86e480d7163c28b86290b7218ac2e1853f0e29007e338838f0b1e145c314801f09e201ac33480a909e211e42c78495070a0c4430084790b1e145c24e850f0e12248c0988a5b086203540a340a98c56170c2fc889480d7145c31586070246101c1b78c55114a137c44a401f892e0c44319801f08f219c42c785170c6a174c31485b90c62182c2f3862b0b6219441c283410932130c262805f03ee07e405484810c46143c0ed836f074a01ac599822a8153145c31485f50c56185c2e1860718aa2e7423b849d038e18dc1ba80a9026206ac0d984128ca318ac2e186510bf312742fc44978c66007c23c8671071e163c28b862b0b86181c091840706de315424b8651894a1f8200fc6330ce20e3c2c785170ca2145c31485b90c56170c32d801f093a0a6431b401f8e4e007c41b46518c5216e431586070246101c1b78c550ca118ce338838f0b1e145c31585c30aaa088c31986290b721ca414c88e48aab048c19185548ce30e3c332c3250cc919a6405870b003e225a278c58f0a2e18a42fa85b90e1a226427888aa8ccb12f432ecbf90861196e416849d11c51946393829911c5193612b825f15e6282a287c62b0b6218a435c850e8c7f110c42244df88f2137a278c38509e1189e139885e89bf130424a449789820d02240c2990de911461ee8430880313b41b78481092d09d631384df04ea2272118c531046102ee01680ba81ef03dc2004091898202420cdc19b08a1001e0cd80068c77181c357847518aa1edc1b78503132d18e642b843f10c518ce28e86290b721abc3194637894a1b8a0e3c107038d18ce37687bd05321f8a23bc37108ee120a313c7690db606dc3c6461d8ffa24bc3fb449d8a3a18ac2d8860708ea127462a41c78c56181c0e38c5487c31c7422186de871f0e3c04143b3819a0ecc0628c0b07c10e3e27f838f0c39189606285688c3b175431284430c3a2112312c7550eba1d4c1b98a3c8c3b110c37f826510ad008e01185988c370c8c49d441396a2100c2094619887e227230ac4410e7513c609884f10a21184e14c87208c2316e4288456f816215ba301c51f0a42095a032cad1159e295c56689f300ca2b4a2ffc325012e034a2fcc2230f5212943fc458f8a02163a2f9cb850cad17c660582ce823f111c2374063823e07cc0f68062823f0c8c5ea82d5023e0fd2031c32300c60fd416745ef816602c405a833702a9178e2f18753087e1d5a2f6c88d08861da22f5c4c10661163e281850510cd0c3e2c78256837f0c3c18f842b023206fa04dc0e30135178e22085e288b710d421d84fb08b6040a2f1c44310b117863e384a5114d177e424886b18c21c022ecc5d90db51776435843f10b5176622187188bab1d64221885a8ba308bc52e45c7829a30a22e0c0d90b211696403843f1005013e0278053031d1676221871a8b3710bc34943458a6a2c12149c30905260f7a19fc33f068915e61918bf887530ea42bc458f8136096a2c6c74b088620922c4cb2d0c6a174c31585c31266259419d45838f2a110c46c457d88821d222bcc78f0886234a1d4c441075115ce213843087c310dc1f080cc8adf0c7c0b4856b81fe2d6461e41d783ae12d22b4c407143a10da023c047080d1586026825e8abb056c12e43db824a0f6a2a7c45d034610ea286c447143d0936126889c894322742208768891f24744184305860a17ea1edc11500610f265da8b8086af) (ReplayFast.packedGroup 6 0xcb401c8b7b02ca04b42298764825b24840078011003e0cb45bd832f02ea05e406d82c7141d01fe37d870b007b14f459f4013858e101a008c03d1242003c008801f061a004c47988710d8a23b439286c90a160aac02c87eb140e08b457a8a2506ba17142e485c30992131c2de86470b9e144416f8b27067a04b42e040598556142c252822f0b8a1724512835d0b7a191c1418281098e144416f8b27025a1642009c921001e0c34008801f002500f64908011003e15b445140118022281c1168243001e2484186805900fe21c436288a30e4a1b242858af5055628942e285c90b8616f432385cf13260b7c593842d067a09b409683d5007901fe4908011140e08b402c81b104860d7c1988b2d07aa18ac31a85c30ba60cf419d80d904ce0a1c2d38a5d062e1a4403f41b194ba211a02cc00f047e0044503822d052e07bc02c82330642294c490830d0ada198c04a81b1036e0cf42e785cd0b862bec57a8b83041621a20d8c1b10e0508fe0088a07046a0c84490829714a605cc1af84470cbe17fc4ad82c88023003c0088921061a004c43888d711da23c417482730a761812009c56d002606c621f871f036e0eaa009c43f10c100460078921036212e41868013047e003c27f851b0c56181c191830d06be111c091801108c615ca11fc4ff0a3618d42e986290b72177c1af833107aa093419e833b032e036413386610c261af436085908363003c490830d0cc613fc17481b10a3218ac3038629075209cc29d82c4836309d42ef8c29094106be0d781b1036e1e4a11ec59f046108e660384351296108460d41b18e1e06bc3b741919126110c3b741498e5621dc14c88e6828b007c457884b094a1f2a02cc32100b104ae0a9893882531e7c22188de80cb1d7c221886080c70644370402382520d6a009cc07092e00bc159400f801e0474011842b06420c8c4908013148e043450b842f093a145408184f906ea012c0b18bdf15660522009c11d080d003e031800f1242008c19783210646148c523810d142e019421485150206004c025825506f1040e11e82d0802710a40a28c4f09f2117c00989e50206286c51c80c304761b0c11c896e80cb008c0078063148e10c44908321142e04341918523093a06c4223806505a207cc05f837480cb13dc27c8279180e09242134063880e003e202811500ca10a40a280230a2a2484291832305960ba4092832f0642148412c801f025610a418583e7047e003c10a806284b301942148023024a04541618515187e0442095ca61044e25cc03d40659242008c1a1802312420b2c1918125022a0b0c19783210256164c530822700f602b405880bf04b210c420e84fb08320192127c4bf066104ae490802305960ba4092811505860cbc1908523187e02fc127838f096204ac603822b09ca0f9a127c4db07ce107412740638dde1cac38f837300c50d0e191849c86173074514846e859f0b3c1ad8406859f04a4203413992a204e421b42cd89fe145c29e85d4858b1d4c43086ff01822112158cbdf147210cc18541298d8e18940944249885612520cac953098629fa08bc1950b15018e55d8a9f049227da024c72f0e5615643774013931e29f452b801313e5008e024802300c5035e478843f11b9008e02480d712420ac408b801f05d20cbc2cc83610246186c5d882cf031208841528165058a008c47a84c111ed008e01189b90c090b165738ae9073e268a08bc02f07620aca06bc1ef022e035a031cc0f00c50ace23d834c85630124607806308060074016802f0092048c2cc836506ea167c5ed818e8093012421782b084ab120451d83ad025106be0d781ad114506c61af866283231c940d8870e81cb23c422488e880930acc0248045016603940c8898703de13dc12a41918566064411082cc83230acc02480b103220ac42148a1301ce248449380450166039427b803306a214c45fc8c09003e07f420382c507a22b4426b8955157a2b5433e834280cb255403242d588861b82159c4d305aa0b3c20381ed03e60acc24c44d3856210a449082b101b6007c1978a05042a11da262c48107dd130e1ce8a80856330fc1588921093b007c331449987f228ea24bc39318c6301c06381d685830b044a9434d89720d34258437587f20d3403b42b1856207b40f98375090300b4240449592a22f3421b42b1859a0b5415883db07620332240c3b1147511de37084430e3d0dae27d836b0199114646e84430f39095612a825f09762632209c5bf0691100e0f7861a8803073c1a443f5873a2a9215fc417057d001e078800687cf0fd41f3839d07422b921facae313360e7c57040af87d202ba1f3c99d0736267a1dbc3b106d90dd61fa8374871f12cc25a808b017d0b061608a8486832a544f6824915510b4e4b4896b0736259a024c04900f6049416a41b985a60d040dc899486eb0f6c167434198fa0e6c4c842c1874229fa10cc4d30432110c3b2837f0ed50866444887f06fe223a0fec06b06c610ea0b8c49f0a1a1922054c9a702e22e1200fc0a9003e016c42f805b003e10fc437401f8152007a0e3c1db0d59007e02d801f0bc610ac08c86390a06101c1b7864b0bb90716044808504b9064608185f0826312f4044808514aa096a055c54d0e8102a6217801e80d7251c21b40238046186a00fc01f015601ac054842910dd04be31f874e80d7)) (q (ReplayFast.packedGroup 6 0x18d432c865f0b62170c2e980a902e61df207bc071018603dc59686350ba618ac2e185b10c5213fc08d810b015210bc08a411b8f06046c3a140f7885e030c03880f702162cb431a85d30c56170c2d880a90229042e4018c49021610bc38340f7965a18a457d862b0c0e13fc3a180f7097606c40bd848281ef03dc3a1411581821bca038c00f00e206140bc86af0d5a110c0f081ad022a13fc32541158d3219d421484ff081e317c3c4835f066215140cb844d04d607fa038c18504461964038842f022906160cd8185035a12ec28e862b0c52181c57d8483036306d420741ad86de0084624419b830a05e412184430cde19b45968c5f0c6a0d7c19885d307aa065c19d80d9121d06160c286ad043a110c2a1418581860c9c06d865882f3030c221873f043a1daa0a2c4ef13de0612096c1ad0de503be00786588187030c30480ef01860f640748b2d0c56181c061812d08821cd447f8780825b1f6447f88d281ef1abc39a40ef801e1964061c42f004626ec0618309053e10a4077865709fe027c59686310c1617642c183cd12fe1cdc3c3838506fe1e5c0a88397025a2a72077c0f70046030c35780ef028a08743ed4145965a18ac30386af088609cc39c40f7804626ec184829f0852030c04f8b2d0c56181c0bc81450b1a01b4322836f080e02841ca80f710220e14096c9f504962b0207bc44304e61d02061c30902ad01be03d806f008d008e0748022817b10ac2cd40a780ba03da048c1e5077500ce62682c88047093c0d3842f0046066c0d4848880470a7c299800f025a02f401181b1069d008e06184ff0852115c21b834f0a2a059429181a10066008c28b84b30c5618a423886070b62170c04881070be6120c1b98485014e079450087f68123101c1b78483012106c629188fb09cd04b6096819b034f13fc0078609034e11cc1d441a78a2e18ac303848306de101c0838b3b0cb1066e007819b01b6008a0cdc29f0a66148c2738469086e31742b4412d853e02f2011c115004604b20c8cc47192d05e639884430f4d05d61ea858a82bf0fe421a415188aa0ebc21a414993fe2cf20a2c81f08861d12097c31f0ad504b608a8406824b1fdc21f87fa823b10fc3d341178b7e2f6a08ac0a10765040e5678ad1073e263a053cb7b0f69024629d85d480e702540c5403d980e318c25a401583962f62008c01506f5003e01e80110796003a02cc0ad00f5012646d843f11d90046008803d001e144c1578c3f0856016408a81170091016601e800f014e0162008c011023a04b2008c921007a003c1578011047204b408a8125086201cc1068405020602cc061807b181610dc23481b909b901ce066803d022a049408b800f055e012427e83a7002224845168523025e07dc17b82f300e601ec0488443042a1c7a048c79d01221e7a097c103016601ec1474117987e003c2628116825b029c1674059855e2fcc0f68058814f00f400780a717e607b40f9812c813b0edc018407f88f631fa024c36b0765004602480a7002101ce150823c809301fc008803d009210a428985fb055e182434c84ff185e076c5f981150562160427d404989fe027403f8921002200f42fd804903e604bc1d380cd00e50126490803d002201fc27f809d0bf62fcc09783a7009104be27f85170c62182c31586170c0e04bc2ec85ed0b06127c0608796825f13fc09784750432128c24f8145125e08bc3ed4145917a1ddc1328712825f0f840af8145025e22420a2c44304e61e6a097c8cd04ca1e0a04ec011007a04745f981db00fe17ec2178609185e1a6203fc07f03da07cc008803d028a052409784b9013a101c165865c82930abc490851318ae0bfc17d847b027a29341f74145841a01fa097c07f03e607b408e812d880e02761bc8a1707f20aca03fc011007a2fcc157807f024a045462b8c3f017d01fe04e8011007a2fcc490811500fe045e5f98115024a02fc1578bd5124212041ed820503b208dc081c1030c5e0be40d38358813b00f404e80108207119c4bb843681f300c41d88150816f0e3c04480bf0aca00c204ec11d17e501fe05b8a4d1492050c17e4073880e0de450b825480cb0dbc64c4059880e13ec58b81028093048c066403d860e0042009c2ab1871004600883dd00260044024832301b615e401e87bf10fa08bc21481230b32247c60b818f02ca0b9c369880c807b003c008804900260c8c06d803d00fe117c186806500e610a41c686b70d760164475407388520e343f2406591ee1fb425285c50b7a10a40a440498026019401e807f002600440248429071a1e2a024c1ad075500f603f80130022117c007830d0dde19ac38186670556142c01e816f0646036c3978049094a08bc26484c70b8a170c51285bd0b9e0a0c16f8117067900f6007830d08ee004e0088921003e12e42bc807f001e0c3401e8073013a317c0d6875b00da0dbc00980da813b03043ac40738dae110c37f403d9242003c186801100fe007c25c857909fe117c01e832d00722dec253809d00e62cfc239862b06620d7c0de83d501f2066a04ec16508a61e1a01ec09d007a1b7204ec59d167e18ac04e8c2880ff00441ee801100fe12e42bc812c80ff2484007807f10960c343878011028a17142de82990852226a096c07f1242064203fc0111242007c25c8579025e24840078011061a007c25c857900fe) (ReplayFast.packedGroup 6 0x7140168030804f001427c800f004e001415a82b7006213e401e802d0976056c203818d07f2094425b403d800a0adc15a8087006200f40d182eb126900f600282b5056e13e425d815b02da00cc21984b704a2063a002c03d000a315c203805700fd00f60028c5708f631fc002840702b612ec028844a800b315c23d847d001e144c01e829702b6296408781110242001201ecc5702b6040409380a118ae11ec25d838b019a00f2093c13d0a262df45fe410182b626aa066cc57095e044c06640b985b60402050c1a908f611f425d833317d207ac5d78b8b017201340188113061d001625d8a59014200142b0812680c706bc0314191832218b210dc2bd044508664f48222842f0c9403341fb801e0c420fbcc030636181c0fb847509060dbc2cc81fa83ef0c6c601860703fe27a20f7c20f03ee1b940f78705124206d4357871683ef07bc3828921036a086438b41ef8e2e085c0fb8b2d0c6a174c0f78c5f067616a42074217801e1ab40da41ef83ee151c38b820f165a1abc31886e5064a12f414b890509821c4a006c39b001902be25d80ae80e70c94039402d805a0952056c0ad0bdd05661af822f12e2111c4ac816502b210e204dc09b01c607bc211420f842e083c44288c909fe1464499840f0a8a042c0ed822d04fe09143ba81ed0fa5086627f8519126618ac0ed85c313f60a6a107c083004a083c2794217801e205a10ac8351066140428c862b0c0e20c440a82731041083e299820e8423208410a883509fe084409542158a6612e42218b050e8d08461b98814841f0c2414f8246840b0c7403341ff83b601c20fdc1b5087e087438d41f7801e06d20fac43f0e4903f621b84070caa03f20dac6f50dee1bcc37c890b0de10616007881c82d71304111413b827610d20a1c1a9066d04ae3258222804f009c0448017011607d425d84b681db00bc00e81f481af11e4260803f845e0aac076400d843600fc1de800c80d31304034826e815312ec192825f16ce025c0c2408d88ea0d7427580ec802307dc0088b8116e216bc2db85b102ca2bec2e781fb01ca23c2008c2b90152004449288f48023004445681ff177217242e185cf03f623c406b833d01b2171458c8b850082041c0ed816f064a062404681b5085205a40b5842f17d2050c396829d025507fe0ed80d7045a09140da87f081af0044456833b0ba6035a0dac2b901520c940da81ff0b9204920ffc0a901ae09fc0f640a9857202a206bc647002222b419d85cf0b86035a0fdc011115a191c5c188e9164a10ac39641b5907e16bc57d8b6f01af269c0b280d701cb114c5f781b481530044456883f0f3a0d2c054872d0c8e10ac0da842f01c9004607481f703f623a447a801110f60a9c06b87f1085e1cb431686110b5d07ee21480d68023035c21780d708a20c1436a801083ef003c41f41f3801e088a0f7c0c5014a0ffa0f6c4bd07c50766414843f106900a600d8a22804b003c2178025002310a40084025885e003c00b8025005231140938c7e837b0a9c4804105820a22ec34f86a311a206f446081c198be103c357833106be151406c819704d618820dec2a911a22204460851912661abc31581db0f9e170c4f7829a833307945c085b50bfa3042082c00f1025016600b80588153174c2db85c90151040627a84f9041e0bf207cc6ad08c903ae07b801e819707945e340af8466097204fc0b3178901e651a86ee80bf01c4331401183da10c404f8227013e011407583090a6a28241958329037a0f7c05780b5019608f403c823101ce0e5c11d82210022017c58a81c10959017e18483df09020fcc17f899906720b5c0ec8bbb01f210cc038810506a2041c080834112c212ac02f8b9704d229b42cb81990b562db41448ac3078a2b02080c3090fda04043d840118022050a04fc32b06520c2414f85351412027a075c21704220c2429a8a0906560ca404fc1bd07be02bc1fe809f01d507b61848bfa83d72fa45c5825a815f03241fd80af0475075e40481b70de9071e0fa8a030ca5059e220816682030a7c29a89f917f60ca40e383fd08de111c25c8231097e10a408081fb0b5e24ac57d852e820310a414f853513f22fec19481c707fa11bc22384b9046212fc00781e5124a1f5c3f28473070a04043ef860518a5071e25c80c9019e15c40eb41bd8a3e148c1a941b5925614aa0cdc2b5033506c615a8205039607541da409d880e048408980bf013906b65508aa3073e0b4a0cdc1eb078d014e02981f4812308bc0488a32801b175c0064185846a00ca0bdc119146d05e612b82030455051e2d885c3024903de00780f68067256c019412d8a660a8a092cb8504fa269a07bc0e901860c7c4d580f7024a0cc4596862b0b8613fc09686af145e08743f7412d844612943d74125965a18ac2d8812517020494531843f0d5e1ed207bc5670187003c07b86590186051c40187f70e8610bc0968c28828f196406187f70a0a01c40ed8c2d16020dbc23a822300e224c432a8407085e051a0a4c40700a6051e5d581268237043450140c38886030a07bc1c700e1030e03881db165a18ac303848b06e61ab43a04071801e01c407b80c3111a208c3bf810b165903de007807101ee110c3c385030a3218a457d862b0b861d2408ac149134d042e31586350b62170c2e980a881ef051c038c00f018601c407b8b2d0c56))) (q (q (ReplayFast.packedGroup 6 0x23a015c02b0ced00a601486c8805f003c346402b88861ad2014c43f0d69004e009843f01ee03ac01480c3000e0c94349836f00da12ec0dd85190c5618d430385c30ba6122c0ed889f0c3e21b2014c013003203ac24d80290f721f4428283730a3201b431586290b8616e41384029887e004e00c80f701d6126c01487b50fb2141428c862b0c52170c2dc85050f8629744c98b7b1852004c0e1819301e616842c281668053030c0758325042e12ec01480970caa138c12f4029818603dc00380eb064a303c349836f0052043450b84bb07f202fc25884b7097e08b40218a5d10ad00a6036801901ee03ac00381bb0a3218a42dc862b0b86216424d8270804f0f4c19280a9009e00ca010c28b0151006601080f70d5e0064182802700da0dbc18480bd002a06d2013c02101ee00643578305042210fc4124021801e008435785a48043003c357801d82e6085200cc6af01dd005614f800d0032009400e81570029007661f84b90a66139c1a4846f0b7e0fa200ac01902960ff4037829f001a12e400c814b09b6007400a822b023611a407e401d804a2bcc259847d0801006600c80150cc5006600a800d003214cc10285410a2606c40e380708033052c0068015053e00642998205003a101c0a58349123606940a78141045600ac501401d853e00a41a4805303c50066209806e802b26b4006c00d053e14cc0a58beb14120d2418f8015005204dc029822b039e0bcc17684fa802b052c48d801905e20bbc17a822b01da005200cc1a5028200ac00c814f006900360a5829f001a012c023401b86520802006c059161201ec05880b50692135403a4007800a009c0038017000a10a42158020800f001c00d8017001a10a414a86890852279c0028243003a0f5c1ff80e7180e065200ec409003a2a12006c01b13ce001c00b80050812090c5418031150a0ee4006801d805e2a041e7801c805f00ec160802f02b900ee1b080548063056c5d8401d880a29fa006c20f018622e2003c01b002e00142048429085607ec01089e7000e2a0400e8a3b004207ec50b8a7f001a2a1447d809f066a29f200ec005002e10a421581fb0272101c1bd810d07f2104402580710039001e21480050812090c20f8417180e001c5d9802f924e29f2003ca8314862a1c0ce8a0d00ba279c01d8007150a03440b083b904c2024c2ad8575026a07341c3400782ee28345428a8713ce29a40038a828037005c1cc800500360374017842b080a10a401082c1010500be00280268037001400d8027885607ea00dc429002e001421583990036008404182c1032a038c5d9401b8732021450b810d0bb601442bb80310162249c1b081411236040c0f740178036056c00b81888037001400d812d065d006e09684050852056c215801701fe006c0918107000a07ec013806701062b344c783a109c22b42013c1fb003e2b344c7802707420e745688acf00e62eca013c1ef110e231c42a81bd1039006e03d80df0315005e14b8017022603a425e812302fe04840b2842b000a056c00d825b04be094c0ed81fb005e009c0438088805f005c25e817f02b6097c0908113010e006c12d80e9000a2c1c01780bf09b212c2017c42b03f6076c129812302ca009e00f822d1456022c56a401781d200140ad8017003e10ac0fd842912a2063c022801d9236026200bc40702b6019c00b801d06c6136403b4017880e005c1bc402180c6030c13a401b971a097a002c01b043e144c00280210036315c0e5857b041a0bfc20d84348037056c010801b000a12f414b82570a26315c0ea847f169e101a00dc4bd000a056c017801b004d00be01080050a26315c017803d03a211fa01ec02f007a056c0e28031022610a402f403d809a00f428980210606315c017815b03aa0e4c12b80c7018a02e4199404d807a144c010830318ae2664017815b000a109c0d48525067e11fc0ea8056805f008462b803d02b60014289802f06d2109c292804d13320c0c19f81a9129a015e5c58602809b00140ad852504060a5c301403d827e00840028513083613ec21a84370af6172c0ea855c805b06b416983a107e9009e026828c8043001415f802706120894114821f097a0b9424984470a260b8c215802d08520abc002815b04ae263404f80210079009e215802d08520adc15a82af09f20a94002851302b612f414b815700ae01140bc804502b604c40ed817d06da009c04f809a80af0a5c25e834704b6076c110898d013e009e0dc8026805b101415782b700ae021414b84bd085200b415a842b008a0fe41b784f9054a144c0ad845b0412154422c8525012a04ec0b280c9040e01fc10f8603045a02840088049193218145b783188143147431585c30631022e00881d302d501fe48d822b05b206d202bc15b005a10140c782b5056e0fe427c851308b500b615a800502b6015c0288346804f083c0f780f900fd001600282b5056e00b4013808b01130ec4018407f910e207446381b70b6500f61f381ef06be221c40e8a5f118d009e0138405005a001415a82b7097613e425b808900620db420b8434805b009c026815b01a5009e00282b7056a13e4289815b004e005c22d84070006034a00bc01702b6025c32a8a37015e082a013c005056e0ad427c84bb02b6009c0e2840707f212dc119802d146e102a016c005056a0adc0ad84bb004e) (ReplayFast.packedGroup 6 0xec3ee80690fb500f66018019033e00f2027cc550d65012e025804909361474601804f001e0072025c4b90af2126c28e8c030076012c027c5b1055200c45c0404b807a1abc10e87c8809300643e2403d801e00ee21781b50076200c405805d00d900ee01d84ff005e0dcc28e812b0afe18ac31484b90b862bec0a2403b8f4e1a1c4128b3f0c8a01b462f835f0662079c0ef81ab03660f5426084cd005e00c401d8371055a00f2014c00f0a3a18ac303807103b600a401bc05d091500a603881db0a3a18ac2d88607090a304427782bb1049008e1338034803707f420340098ce6002400d80170045006e4738509001e20ec154801b0a5619042e180370629006e223800f107627fc5378107080e10dc21a82e70051002600780490672006c0258008803709dc02440099152006c41d8877054e14d4015856f009e0af4083840712f20d5c08b8008809f21dc15385af0b7210a428888e680970ce400d8277037d006e454829311520c7c4d5801a804724643f688a911da10a44738509001e20ec0238107080e285c086802302ca2dc401c824500522034028844702bd011e5378b8502ca16bc2a58436803715bc47b831f0da210a447380470fda1b44025898b08aa055400d887701ae0042025c31f0da20fec0aa801b124221dc41d8147055616ec48985110e55011e05a80ad06120fc201ccb29134d00a60c7832512f20c8c4b187ed1076148c454840706de059436589a7135217142e485c30bca191c2e7833b04fe0a0414180110a6e09bc265852b097e11840cb802909ce0fac578802e806f16c45c28027820e0594011c551030d007e1c8843507ca153a009c00f004e004c2178027165a18d42e9862915f618ac023801308be030c0b7801f004600dc1af842d07aa00e43d38687067a0cec1098445009500e659686290b7218ac2d8819f12922c7c373814d18bd00de3fb819f0f69008e00f8027165a18a42dc8afb0c56170c2d88635008e030c00b8325004604943fb40238046252458f85c7006d008e0da8039103d007e0178027165a18ac3038023008e007c24d837318a6122c27780311659011e0078027002610bc596862b0b86008c0fd832f06be111c2148139086a10dc52b839102ca2b3c20689a71009009e011802700b62122013c0470046003c013804f054e2cb461481dd187218a431a814d15f616e401b404f842a0fdc614882b0856075a013c047001e009c217804f0b1206d401c8062809f1eb437582a7007207c435f4047801e009c3dd85890ff9009e166800f064a2cb431585b10b86009c09287fc804f13fc011801f0a3218a431a8afb0ba60cec13f8b270662111c25f8026806f07742768041054e141417085d318520cc41af8c39008e0cec58983d504ce065c24681f901b200dc02783828047008c596862901ee14ec2ee402380be019c0118535124201ac18f835701aa00242df812f02ca29bc08384cf031d01ae038811b0291008e03381bf0045019e0118b2d0c560c740a3805e80c710a4415405f924203dc07487ad0ffa017c03184b9068a195a031c92100c5017e3d6821500be018e2e8822280bf26b42be405d86e600ba018c6350ba618ac2e1833d067616a4189402f80ba00c402f820f005e03aa02fc20f00ba003c236821d01f5008625d8151160e03542358020806301740d0805d00be00c4033805d0a3a18a457d800f00c602ac0e48005020a01ac5c1877280d71104085888280c7018c02e40678a66081402e805f004a0724018c06700ba018c02f802d001e083c018805c80cf0174107805f001e019c018c0310f49019e08c800f09720c940bd8131080e043450b8937019e17fc05b4063841e00be017842f03dd017e28e862b001e083c00c819f005e10bc0da405d830a121c02e87d7041e07945c085af15f62dc40b280e480bb12f426e8325117210fc5fc88c680b30364026405783fe2e02004c009187e0a4202ac00f091d014e5c08214808f10b459383d5054e174c2db854906760cf43118b1301b2065c023402980521642027c029014d01360148b50809700a43b340478052193a01ec0290a7100ee0148562806f00a45b64035805218f2019c91b02c600aa017c033005e00dc0f28025006a14c4038802909fe085c33c81c10f8100de01984b9006a003c40c8bf900da0dbc2038071030200da019cb2d0c522bec3158617001e00cc1118171103100ce01780350a62079403882a3006308743ea402f8d5a003c596862b005e036c0188032806b003c0ed80f903b6003c25c8bf900621ab4019c00f0f4a0c94498874101822002018c6af087900be30385b117020862016c005086100ae04c871f05aa00ac083800f036a00b40b28a6e805b00bc387831f006600c4007818b00d607f421d843706ce11a40f78045005a03a403c402b805600bc387831f03120594018872f0e561c7c00781b501221bba019c1db001e06d41bb872b00621cbc0ed8c2b0e3e0dcc38b40318e561c7c00781b5006212ec377802f0e1e07d401287030a7616bc3164031805e1c3c221843f0dc20d14392402f8052003c0da8667055200ac377847702de01e41e48b71170216cc14082830b5e064c57d80110e3e141c137843f02ea14aa015c477014a0262014cc01005600a42d18b6f17d900a6014867f00fa020436780f5005d00a6014816f0786)) (q (ReplayFast.packedGroup 6 0x2e003803d0006003c018805d000e124401040098012001400e80108013004c0048003001607945c085b50bfa3044008400b800e002400180050042006c0068023085e00ac00f850900c201a403680190a5614a4223844f04ce10dc0b28b71135229bc0f081e901b2002a00fc28513fe00e200cc6410c8e16c42e185d317022e145dc89a7067a0784020810904c6064c02c400d85520ae45c186410b6210fc0224009801e001402b80670021001e01980e9008e000c007800701d200440048479002e00342548018800f12e4003401d80ce007a005c1090099001e0058016800b003c2148007000600140148107080e0dbc016843f042a00740114029800e000c002802900b610fc016c053009606440274029800e000c02e805500210066004802d003205ac01f4005801e001200ac009003201940b5808c800b00140018029020e10ac0158015085200ec02e843f00b7008c18082148077012c01d8a5f007901460288022802b10ac0158309002901460018491042900a621480050006101c007836f00a200640118133087e00a2028c429001e01ac00181e50006101c1b78132808b012c01482ba8067005c019898b063e2ec2019c00f053e111c0228309002e00cc16e85bf00b6059453783890059011614f83df002d00ce0838051002e10a44bc831f085e01140c4895700650146083840700a214d423780750a6a041c2378205125a01ca03ac6c3086901460838051080d01ce4bc801680a3041c00b897900a2029429a8b0501c22d6416e80b30612050a003c0e9000d01c6025805d000500be1d2802e80df0e8c017406d86fa00ba034c381005d019e1c2802e80b702940974015801e005201bc01300d500361848913001a00aa013c0a5004d005e02d80110006019c2218037001e005c0f2805d06ee032a033c00f00b6018e027801100060664025405b80c6004e1ee80e90086110c0258013007901560258199009d00760c8801c808f008c21f804e8087019c047402980960794027402780d600240348010804b00f421f8054803f012421f805a80270d2c217802a8013010c004844300ce12f421f8bf900510026009801f0086000c21f80290852009428481f303ca011c0138b708007000c0044033800600ca015c003005501ae00181d88023000c008406780060f0a032c0031285018e001866280bf000c33e405b8006238202bc003105d015600188a280a7000c430404f80061f7a025c0031051012600188ce8087000c46f403d8006224a01dc00311ad00de001873c8063000c407402d80061ffa014c00311e5009600188ea8047000c3f5402180061f2a00fc0030fe5007600188708037000c3f2401980061ec200bc0030e99004e09480038026000c28e862915f618ac2e1800f022a195a009c51d002610a40114013802e006406d8019002e00bc19285210a46147431885e7003e004c1c28c3f01aa054400e842506de006c1f583a2803b14842918c3f01aa0544212801d0035004e009800f000622940108836803f004c00780031056007c3f0401d880e11a41f6401b8a3a18a457d84e7097e047c29640198046147200bc0bb0a3a18ac2d88013001e006400b82970bfe0294349810d03fa057c0b4845d018e09040f681db003a014a00cc51d0c56185c2e1800f0006006411181590f59006628e86350ba618a457d862b0b8616c462481070036059400c80130006229c51987c6804718a457d862b0b8604540018054802700a418f89ab002600940148309001e000c00a8913004500a60d38025804a004a011c72103ee1ca2010c51d0c5616c431a85d30c522bec2e18018803f000c2c48894803b000c21f8173111900660148b808007004c61f802300e2003c00f8019003a000c21f80210429000e017801d0a3a18ac303801f18a613bc27484710032066c01180710976170c1928b39020e101c50b855302ca2f8c116825d000612da00ec01d080e041c017851d0c5616c4303800f003e314c49784ef0435007628e862b0c0e007c1b78c5500da0074217843f11dd007600c802d00320074011c01f03b614743158607006d007e011801900620c9400b84bd025a1a6c444888f165a18ac314860715f62fe444584490086149c25f889107a6007c032809c8063006401180e9097a01c40ed87631266200c1908bf90882222a011c3390032001c59686290c6a2bec2e98023093600c401d800f042a2e0c40f403b801e02943a1842f04f606d2018cb2d055200c4499402386722cb43148afb0c56181c00c8007004600ec23a8c5513d20dbc0ed80710b3213fc0b98997042900ee4668b8311a9008e19c8b2d0c6a174c3148afb0032001c121803b0d62233459e833d06760cc4227844d01b2008a01dcb2d0c56181c00c89e903b6007605280708033007407b800f0032009401d811d042900ee00e80f70a3a18ac01d8019004a00f425c85330b622c1402b403d801e0c2400a86ed0fd2244c30a4019803a03dc01280188077007407b851d0c56181c4f481db13760c2400a803b003201c448981f70dd100ee00e829f01ee0c2428e862b0c0e27a40ed83df00e100a60b78c5f1892103c4d38b3d0676036407883550b0e16b4051401d8052012c60185b10c0e00f4027836f080e041c091803b00922e1400e403b9806181c025803d009e0dbc203812300ba) (q (ReplayFast.packedGroup 3 0x1400180170d260dbc031843f00a1000e00b8001000a1a4c50b810d001e009c2ff83f9086a01dc268854e8003003c001800b006e000400a80108003036c00b842f00560014007800b00ae01c402580070012000c0088c990c0a18343078afb0bd2174c1e0802f00de0cf40c0818302a60efc000400b802e05bc00180050016012402e80430922006a005c017085e001c00f802b0012000c052800d03ca017c0098165134e170c00540138a1210dc1e084470c82190c32385b10bee174c5c289a1082900365b8890702ca190c1e0400b8a12173c320833d0a5214ac06c81ab04ce113401a4007802e002c05280070049) (ReplayFast.packedGroup 0 0xf0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19203 : (runProg 6 (evenMask 217) (s19203,get4 s19203 0) p19203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h46 h63 h64 h80 h84 h93 h100 h102 h106 h108 h109 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s19203 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5340 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),Z7046,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u57 Z2097 57),Z3760⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5589 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,(R (R Z7446 u28 28) u80 80),Z1184,Z1184⟩,Z2570,Z4253⟩,⟨⟨(R u65 Z427 65),Z6719,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1392,(R u57 Z3020 57),(R Z4807 u114 114)⟩,⟨⟨Z684,Z6822,Z684,Z684⟩,Z1770,Z3443,(R (R Z5007 u102 102) u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5366 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z7120,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2232,Z3830⟩,⟨⟨(R u7 Z305 7),Z5634,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z7539,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R (R Z2741 u54 54) u61 61),(R Z4478 u100 100)⟩,⟨⟨(R u106 Z484 106),Z6741,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u126 Z1544 126),(R u126 Z3203 126),(R Z4883 u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z6853 u31 31),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1831,Z3522,Z5193⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5413 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u93 93),(R Z7179 u31 31),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u62 (R u46 Z2364 46) 62),Z3882⟩,⟨⟨(R u71 Z329 71),(R (R Z5678 u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7690 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u63 Z2836 63),(R Z4651 u114 114)⟩,⟨⟨Z540,Z6761,Z540,Z540⟩,Z1634,Z3327,(R Z4940 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z6886 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1977,Z3589,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5462 u102 102) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z7269,Z1129,Z1129⟩,(R u46 Z2458 46),Z4022⟩,⟨⟨(R u71 Z363 71),(R Z5800 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R Z7769 u31 31),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u120 (R u116 Z2921 116) 120),(R Z4749 u124 124)⟩,⟨⟨(R u108 Z592 108),(R Z6792 u80 80),(R u108 Z592 108),(R u108 Z592 108)⟩,(R u65 Z1689 65),Z3382,(R Z4979 u100 100)⟩,⟨⟨Z873,Z6920,Z873,Z873⟩,(R u71 Z2018 71),Z3649,(R Z5279 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5346 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u115 115),(R Z7059 u31 31),(R Z969 u115 115),(R Z969 u115 115)⟩,Z2189,Z3778⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5599 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z7461 u80 80),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R (R Z2585 u54 54) u58 58),(R Z4270 u102 102)⟩,⟨⟨Z443,Z6724,Z443,Z443⟩,(R u84 Z1425 84),(R u63 (R u57 Z3030 57) 63),(R Z4832 u114 114)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z6832,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,Z1787,Z3449,Z5025⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5371 u102 102) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z7130 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u108 (R u106 Z2269 106) 108),Z3858⟩,⟨⟨(R u7 Z316 7),(R (R Z5641 u114 114) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z7568 u28 28),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2757,(R (R Z4494 u100 100) u115 115)⟩,⟨⟨Z496,Z6747,Z496,Z496⟩,Z1584,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4890 u114 114)⟩,⟨⟨(R u71 Z751 71),Z6858,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1893 u45 45),Z3546,Z5199⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5437 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z7195 u80 80),Z1082,Z1082⟩,(R u63 Z2407 63),Z3895⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1328,Z7713,Z1328,Z1328⟩,(R u63 Z2840 63),(R Z4667 u124 124)⟩,⟨⟨Z545,Z6771,Z545,Z545⟩,(R Z1653 u80 80),Z3339,(R Z4946 u114 114)⟩,⟨⟨(R u65 Z843 65),Z6890,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1987 7),Z3596,(R Z5242 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5479 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z7297 u28 28) u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 Z2485 108),(R Z4042 u124 124)⟩,⟨⟨(R u71 Z370 71),(R (R Z5809 u115 115) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z7790 u31 31),Z1373,Z1373⟩,(R u57 Z2939 57),Z4777⟩,⟨⟨(R u109 Z629 109),Z6799,(R u109 Z629 109),(R u109 Z629 109)⟩,(R u65 Z1701 65),Z3388,(R Z4985 u114 114)⟩,⟨⟨Z884,(R (R Z6937 u31 31) u80 80),Z884,Z884⟩,(R u71 Z2023 71),Z3658,Z5294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5352 u100 100) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z7074 u80 80),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R Z2210 u44 44),Z3784⟩,⟨⟨Z269,(R Z5604 u102 102),Z269,Z269⟩,⟨(R u120 Z1217 120),(R Z7469 u80 80),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2632,Z4341⟩,⟨⟨Z472,Z6732,Z472,Z472⟩,(R Z1443 u124 124),(R u57 Z3034 57),(R (R Z4838 u100 100) u102 102)⟩,⟨⟨Z705,(R Z6840 u28 28),Z705,Z705⟩,(R Z1813 u100 100),Z3472,Z5038⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5397 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z7145,Z1046,Z1046⟩,(R (R u108 (R Z2293 u100 100) 108) u124 124),Z3862⟩,⟨⟨(R u71 Z320 71),(R (R Z5656 u100 100) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),Z7607,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2766 u125 125),(R Z4537 u102 102)⟩,⟨⟨Z503,Z6751,Z503,Z503⟩,(R (R Z1602 u93 93) u127 127),(R u126 (R u120 Z3304 120) 126),Z4921⟩,⟨⟨Z774,Z6866,Z774,Z774⟩,(R u109 Z1914 109),Z3564,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5447 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z7228 u28 28),Z1108,Z1108⟩,(R Z2423 u45 45),Z3939⟩,⟨⟨(R u7 Z338 7),(R (R Z5732 u102 102) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1338 u122 122),(R (R Z7736 u28 28) u31 31),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u120 Z2854 120),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z551,(R Z6782 u80 80),Z551,Z551⟩,(R Z1657 u80 80),Z3355,(R Z4954 u100 100)⟩,⟨⟨(R u65 Z851 65),Z6894,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1995 7),Z3616,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5492 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),Z7346,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2507,(R Z4074 u100 100)⟩,⟨⟨(R u1 Z392 1),(R (R Z5845 u115 115) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1384,(R u57 Z2947 57),(R Z4787 u100 100)⟩,⟨⟨Z653,Z6810,Z653,Z653⟩,Z1715,Z3417,(R (R Z4991 u100 100) u102 102)⟩,⟨⟨(R u84 Z902 84),(R Z6972 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2048,Z3689,(R (R Z5305 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5358 u100 100) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),Z7090,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u108 Z2221 108),Z3805⟩,⟨⟨Z294,Z5621,Z294,Z294⟩,⟨Z1222,(R Z7502 u28 28),Z1222,Z1222⟩,(R Z2637 u52 52),(R Z4422 u100 100)⟩,⟨⟨(R u106 Z479 106),Z6737,(R u106 Z479 106),(R u106 Z479 106)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4853 u102 102) u114 114)⟩,⟨⟨(R u7 Z716 7),(R Z6847 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1817 u115 115),Z3505,(R (R Z5045 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5404 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),Z7153,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3868⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R Z7633 u28 28),Z1288,Z1288⟩,(R u126 (R u120 Z2800 120) 126),(R Z4614 u124 124)⟩,⟨⟨Z519,(R Z6755 u31 31),Z519,Z519⟩,Z1606,Z3319,(R Z4932 u115 115)⟩,⟨⟨Z779,Z6877,Z779,Z779⟩,Z1928,Z3572,Z5215⟩⟩,⟨⟨⟨Z88,(R Z5457 u102 102),Z88,Z88⟩,⟨Z1125,(R Z7249 u28 28),Z1125,Z1125⟩,(R u109 Z2438 109),Z3986⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5738 u102 102) u114 114) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,(R Z7743 u28 28),Z1355,Z1355⟩,(R u120 (R u116 Z2909 116) 120),(R Z4739 u100 100)⟩,⟨⟨(R u108 Z581 108),(R Z6786 u80 80),(R u108 Z581 108),(R u108 Z581 108)⟩,(R u1 Z1666 1),Z3373,(R Z4960 u114 114)⟩,⟨⟨Z859,Z6900,Z859,Z859⟩,(R u71 Z2010 71),Z3642,(R Z5261 u102 102)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5499 u115 115),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1171 71),(R Z7427 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2518 57),(R Z4205 u100 100)⟩,⟨⟨(R u1 Z405 1),Z6713,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1388,(R u121 Z2962 121),(R Z4797 u124 124)⟩,⟨⟨(R u46 Z659 46),Z6815,(R u46 Z659 46),(R u46 Z659 46)⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),Z3428,(R Z4998 u100 100)⟩,⟨⟨Z932,Z7019,Z932,Z932⟩,(R Z2055 u56 56),Z3746,Z5318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5341 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z7048,Z943,Z943⟩,(R u57 Z2099 57),Z3763⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5591 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1196,(R (R Z7447 u28 28) u80 80),Z1196,Z1196⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4255⟩,⟨⟨(R u65 Z430 65),Z6720,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1393,(R u57 Z3021 57),(R Z4811 u124 124)⟩,⟨⟨Z686,Z6824,Z686,Z686⟩,Z1771,Z3445,(R Z5008 u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5367 u102 102) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),Z7121,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2233,Z3833⟩,⟨⟨(R u7 Z306 7),(R Z5636 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1228 120),Z7541,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R Z2744 u54 54) u61 61),(R Z4479 u100 100)⟩,⟨⟨(R u106 Z485 106),Z6742,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u126 Z1545 126),(R u126 Z3208 126),Z4885⟩,⟨⟨(R u71 Z746 71),(R Z6855 u31 31),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1839 u44 44) u52 52),Z3527,Z5195⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5431 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z7192 u28 28) u80 80),Z1076,Z1076⟩,(R u62 (R u46 Z2368 46) 62),Z3883⟩,⟨⟨(R u71 Z330 71),(R (R Z5687 u100 100) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1320,(R Z7692 u28 28),Z1320,Z1320⟩,Z2837,(R Z4654 u115 115)⟩,⟨⟨Z541,Z6763,Z541,Z541⟩,Z1637,Z3328,(R Z4941 u102 102)⟩,⟨⟨(R u1 Z823 1),Z6887,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1981 7),Z3591,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5474,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z7271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2463,(R Z4026 u114 114)⟩,⟨⟨(R u71 Z364 71),(R (R Z5802 u114 114) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R Z7771 u31 31),Z1368,Z1368⟩,(R u120 (R u116 Z2922 116) 120),Z4768⟩,⟨⟨(R Z593 u80 80),Z6794,(R Z593 u80 80),(R Z593 u80 80)⟩,(R u65 Z1692 65),Z3384,(R Z4980 u102 102)⟩,⟨⟨Z881,(R Z6922 u28 28),Z881,Z881⟩,(R u71 Z2019 71),Z3651,Z5281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5347 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),Z7061,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2204,Z3780⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5601 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1209 84),(R Z7463 u80 80),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4286⟩,⟨⟨Z452,Z6726,Z452,Z452⟩,(R u84 Z1431 84),(R u63 (R u57 Z3031 57) 63),(R Z4833 u115 115)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6834,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,Z1788,Z3469,(R Z5027 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5384 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R Z7132 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u108 (R u106 Z2272 106) 108),Z3859⟩,⟨⟨(R u7 Z317 7),(R Z5643 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z7581,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2758,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z497,Z6748,Z497,Z497⟩,Z1585,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z4892 u114 114) u124 124)⟩,⟨⟨Z764,Z6860,Z764,Z764⟩,(R Z1897 u45 45),Z3547,Z5201⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5441 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z7205 u28 28),Z1088,Z1088⟩,(R u63 Z2409 63),Z3899⟩,⟨⟨Z334,(R (R Z5703 u100 100) u124 124),Z334,Z334⟩,⟨Z1331,Z7715,Z1331,Z1331⟩,(R u63 Z2842 63),(R (R Z4685 u114 114) u124 124)⟩,⟨⟨Z546,Z6774,Z546,Z546⟩,Z1654,Z3341,(R Z4947 u115 115)⟩,⟨⟨(R u65 Z845 65),(R Z6891 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1990 7),Z3613,(R Z5245 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5488 u114 114),Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R Z7298 u31 31) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 Z2486 108),(R Z4043 u124 124)⟩,⟨⟨(R Z386 u80 80),(R Z5812 u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1375,Z7798,Z1375,Z1375⟩,(R u57 Z2941 57),(R Z4778 u114 114)⟩,⟨⟨(R u109 Z632 109),Z6801,(R u109 Z632 109),(R u109 Z632 109)⟩,(R u65 Z1704 65),Z3390,(R Z4986 u115 115)⟩,⟨⟨(R u84 Z891 84),(R Z6939 u80 80),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2030,Z3663,(R Z5296 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5354 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R Z7075 u80 80),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z2213 u44 44),Z3787⟩,⟨⟨Z270,(R (R Z5606 u102 102) u124 124),Z270,Z270⟩,⟨(R u84 Z1219 84),(R Z7471 u80 80),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2633,Z4342⟩,⟨⟨(R u106 Z473 106),(R Z6733 u80 80),(R u106 Z473 106),(R u106 Z473 106)⟩,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R u121 Z3060 121),(R (R Z4844 u100 100) u115 115)⟩,⟨⟨(R u7 Z707 7),(R Z6841 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1814 u100 100) u115 115),Z3498,(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5398 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z7147,Z1053,Z1053⟩,(R u109 Z2336 109),Z3863⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z7609,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2767 u125 125),(R (R Z4546 u102 102) u124 124)⟩,⟨⟨Z514,Z6752,Z514,Z514⟩,(R (R Z1603 u93 93) u127 127),(R u126 (R u120 Z3305 120) 126),(R Z4925 u100 100)⟩,⟨⟨Z775,Z6868,Z775,Z775⟩,(R Z1920 u102 102),Z3566,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5448 u100 100) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z7231,Z1118,Z1118⟩,(R u109 Z2428 109),Z3947⟩,⟨⟨(R u7 Z339 7),(R (R Z5733 u102 102) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1339 u122 122),(R (R Z7738 u28 28) u31 31),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u120 Z2855 120),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z557,(R (R Z6783 u28 28) u80 80),Z557,Z557⟩,(R Z1658 u80 80),Z3357,(R Z4955 u102 102)⟩,⟨⟨(R u65 Z853 65),Z6895,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1996 7),Z3619,(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨Z163,(R (R Z5494 u114 114) u115 115),Z163,Z163⟩,⟨(R u71 Z1165 71),(R Z7355 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2509 57),(R Z4102 u115 115)⟩,⟨⟨(R u1 Z398 1),(R Z5848 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1385,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4788 u102 102)⟩,⟨⟨Z654,Z6811,Z654,Z654⟩,Z1724,Z3422,(R Z4995 u100 100)⟩,⟨⟨(R u84 Z904 84),(R (R Z6992 u28 28) u31 31),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2052,Z3696,(R Z5308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5359 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7099,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u108 Z2222 108),Z3806⟩,⟨⟨(R Z295 u102 102),(R Z5623 u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 Z1223 120),(R (R Z7522 u28 28) u31 31),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2719,(R Z4428 u102 102)⟩,⟨⟨(R u106 Z481 106),(R Z6738 u28 28),(R u106 Z481 106),(R u106 Z481 106)⟩,(R u126 Z1539 126),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4854 u102 102) u115 115)⟩,⟨⟨(R u7 Z720 7),(R Z6848 u31 31),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1819,Z3506,(R Z5047 u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5406 u114 114) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,Z7155,Z1072,Z1072⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3875⟩,⟨⟨(R u71 Z326 71),(R (R Z5674 u100 100) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7652 u31 31),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2807 126),(R Z4615 u124 124)⟩,⟨⟨Z523,Z6756,Z523,Z523⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3320,Z4933⟩,⟨⟨Z780,Z6882,Z780,Z780⟩,Z1931,Z3574,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5458 u102 102) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R Z7250 u28 28),Z1126,Z1126⟩,(R u109 Z2440 109),(R Z4002 u100 100)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5741 u102 102) u114 114) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,(R Z7745 u28 28),Z1361,Z1361⟩,(R u120 (R u116 Z2910 116) 120),(R Z4745 u114 114)⟩,⟨⟨(R u108 Z582 108),(R Z6787 u80 80),(R u108 Z582 108),(R u108 Z582 108)⟩,(R u1 Z1672 1),Z3375,(R Z4961 u115 115)⟩,⟨⟨Z864,(R Z6907 u28 28),Z864,Z864⟩,(R u71 Z2012 71),Z3644,(R (R Z5263 u102 102) u115 115)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5501 u115 115) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1172 71),(R Z7437 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2550 121),Z4218⟩,⟨⟨(R u65 Z415 65),Z6714,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1389,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z4800⟩,⟨⟨Z663,Z6817,Z663,Z663⟩,Z1765,Z3434,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z935,(R Z7043 u28 28),Z935,Z935⟩,(R u120 Z2064 120),Z3752,Z5320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5343,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z7050,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u108 (R u106 Z2177 106) 108),Z3775⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5592 u100 100) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z7448 u28 28) u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4266 u100 100)⟩,⟨⟨(R Z436 u105 105),(R Z6721 u28 28),(R Z436 u105 105),(R Z436 u105 105)⟩,Z1421,(R u57 Z3022 57),(R Z4826 u100 100)⟩,⟨⟨Z695,(R Z6829 u28 28),Z695,Z695⟩,Z1773,Z3446,(R (R Z5010 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5368 u102 102) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z7123,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2234,Z3835⟩,⟨⟨(R u7 Z310 7),(R (R Z5638 u114 114) u115 115),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1235,Z7547,Z1235,Z1235⟩,Z2748,(R Z4486 u100 100)⟩,⟨⟨(R u106 Z486 106),Z6743,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u126 Z1546 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4887 u124 124)⟩,⟨⟨(R u71 Z748 71),Z6856,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1842 u44 44) u52 52),Z3531,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5432 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z7193 u31 31) u80 80),Z1077,Z1077⟩,(R u46 (R (R Z2370 u42 42) u45 45) 46),Z3884⟩,⟨⟨(R u71 Z331 71),(R (R Z5688 u100 100) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,Z7707,Z1322,Z1322⟩,Z2838,(R Z4665 u124 124)⟩,⟨⟨Z543,(R Z6764 u80 80),Z543,Z543⟩,Z1639,Z3333,Z4943⟩,⟨⟨(R u1 Z825 1),Z6888,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u7 Z1984 7),Z3593,Z5240⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5475 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z7273,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u46 Z2469 46),(R Z4030 u115 115)⟩,⟨⟨(R u71 Z366 71),(R Z5803 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R Z7777 u31 31),Z1370,Z1370⟩,(R u120 (R u116 Z2923 116) 120),(R Z4772 u100 100)⟩,⟨⟨Z599,Z6795,Z599,Z599⟩,(R u65 Z1695 65),Z3385,Z4982⟩,⟨⟨Z882,(R Z6923 u31 31),Z882,Z882⟩,(R u71 Z2021 71),Z3654,(R Z5283 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5348,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z7072 u28 28) u80 80),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2207,Z3782⟩,⟨⟨Z267,(R (R Z5602 u102 102) u114 114),Z267,Z267⟩,⟨(R u120 Z1212 120),(R Z7465 u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2626,(R Z4307 u124 124)⟩,⟨⟨(R Z462 u42 42),Z6728,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u84 Z1434 84),(R u57 Z3032 57),Z4834⟩,⟨⟨(R Z703 u110 110),Z6836,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1789,Z3470,(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5385 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z7138 u31 31),Z1023,Z1023⟩,(R u108 Z2275 108),Z3860⟩,⟨⟨(R u71 Z318 71),(R (R Z5645 u115 115) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z7589 u28 28),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,Z2761,(R Z4518 u102 102)⟩,⟨⟨Z499,(R Z6749 u80 80),Z499,Z499⟩,(R Z1600 u93 93),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z4896 u115 115) u124 124)⟩,⟨⟨Z770,Z6862,Z770,Z770⟩,(R u109 Z1908 109),Z3550,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5443 u100 100) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7219,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u63 Z2418 63),(R Z3927 u100 100)⟩,⟨⟨(R u7 Z336 7),(R Z5721 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1336 u122 122),(R (R Z7733 u28 28) u31 31),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u63 Z2843 63),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z547,Z6778,Z547,Z547⟩,(R Z1655 u80 80),Z3351,(R Z4950 u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z6892 u31 31),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1992 7),Z3614,(R (R Z5247 u100 100) u102 102)⟩⟩,⟨⟨⟨Z156,(R Z5489 u115 115),Z156,Z156⟩,⟨(R u7 Z1148 7),(R Z7310 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 Z2497 108),Z4057⟩,⟨⟨Z387,(R (R Z5841 u114 114) u124 124),Z387,Z387⟩,⟨Z1378,Z7800,Z1378,Z1378⟩,(R u57 Z2945 57),Z4780⟩,⟨⟨(R Z646 u93 93),Z6807,(R Z646 u93 93),(R Z646 u93 93)⟩,(R Z1706 u105 105),Z3413,Z4987⟩,⟨⟨(R u84 Z892 84),(R Z6961 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2035,Z3665,(R (R Z5301 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5356 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z7077 u80 80),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R Z2214 u44 44),Z3789⟩,⟨⟨Z287,(R Z5619 u114 114),Z287,Z287⟩,⟨(R u84 Z1220 84),(R Z7491 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2634 u52 52),(R Z4347 u114 114)⟩,⟨⟨(R u106 Z476 106),Z6734,(R u106 Z476 106),(R u106 Z476 106)⟩,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z4845 u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z6843 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1815 u100 100) u115 115),Z3500,(R (R Z5042 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5401 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,Z7149,Z1056,Z1056⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3864⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5658 u100 100) u102 102) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z7613,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2769 u125 125),(R (R Z4547 u102 102) u124 124)⟩,⟨⟨Z515,Z6753,Z515,Z515⟩,(R Z1604 u127 127),(R u126 Z3306 126),(R Z4926 u102 102)⟩,⟨⟨Z776,Z6869,Z776,Z776⟩,Z1925,Z3568,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5452 u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,Z7241,Z1123,Z1123⟩,(R u109 Z2429 109),(R Z3955 u115 115)⟩,⟨⟨(R u7 Z340 7),(R Z5734 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1340 u122 122),(R (R Z7740 u28 28) u31 31),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R Z2877 u115 115) u127 127),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z6784 u31 31) u80 80),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1659,Z3359,Z4957⟩,⟨⟨(R u65 Z854 65),Z6896,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1997 7),Z3620,(R (R Z5253 u100 100) u115 115)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5495 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),(R Z7415 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2512 57),Z4105⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1386,(R u121 Z2955 121),(R Z4793 u114 114)⟩,⟨⟨(R u46 Z656 46),Z6812,(R u46 Z656 46),(R u46 Z656 46)⟩,Z1728,Z3425,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R Z915 u114 114),(R Z6994 u28 28),(R Z915 u114 114),(R Z915 u114 114)⟩,(R Z2053 u56 56),Z3716,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5361 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),Z7100,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u108 Z2223 108),Z3823⟩,⟨⟨(R Z296 u102 102),(R Z5632 u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1225 84),(R Z7524 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2735,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u106 Z482 106),(R Z6739 u31 31),(R u106 Z482 106),(R u106 Z482 106)⟩,(R u126 Z1541 126),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4855 u102 102)⟩,⟨⟨(R u7 Z723 7),(R Z6849 u31 31),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1822,Z3519,(R (R Z5049 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5408 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u93 93),Z7157,(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3880⟩,⟨⟨(R u71 Z327 71),(R (R Z5675 u100 100) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z7688 u28 28) u31 31),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 (R u120 Z2813 120) 126),(R Z4649 u114 114)⟩,⟨⟨Z535,Z6757,Z535,Z535⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3321,(R Z4935 u124 124)⟩,⟨⟨Z783,Z6884,Z783,Z783⟩,Z1937,Z3575,Z5218⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5459 u102 102) u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,Z7265,Z1127,Z1127⟩,(R Z2452 u127 127),(R Z4006 u102 102)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5745 u102 102) u115 115) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z7749 u28 28),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4746 u115 115)⟩,⟨⟨(R u108 Z587 108),(R Z6788 u80 80),(R u108 Z587 108),(R u108 Z587 108)⟩,(R u1 Z1674 1),Z3376,Z4962⟩,⟨⟨Z869,Z6909,Z869,Z869⟩,(R u71 Z2013 71),Z3645,(R Z5264 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5504 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2551 121),(R Z4245 u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z6716 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1390,Z3018,(R Z4801 u100 100)⟩,⟨⟨(R u46 Z665 46),Z6818,(R u46 Z665 46),(R u46 Z665 46)⟩,Z1767,Z3437,(R Z5005 u102 102)⟩,⟨⟨(R Z938 u20 20),(R Z7044 u31 31),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u120 Z2076 120),Z3754,(R Z5321 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5345,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z948 84),(R Z7058 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3776⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5596 u100 100) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z7450 u28 28) u80 80),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R Z2584 u52 52) u58 58),(R Z4269 u102 102)⟩,⟨⟨Z440,Z6723,Z440,Z440⟩,(R u84 Z1422 84),(R u63 (R u57 Z3029 57) 63),(R Z4827 u102 102)⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6831,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,Z1779,Z3447,(R Z5023 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5369 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z7128 u28 28) u31 31),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R Z2241 u105 105),Z3854⟩,⟨⟨(R u7 Z315 7),(R Z5639 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z7549,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2755,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z487,Z6745,Z487,Z487⟩,(R Z1547 u93 93),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4889 u114 114) u115 115)⟩,⟨⟨(R u71 Z749 71),Z6857,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1871,Z3545,(R Z5197 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5436,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z7194 u80 80),Z1079,Z1079⟩,Z2401,Z3886⟩,⟨⟨(R u71 Z332 71),(R (R Z5691 u100 100) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1326,Z7709,Z1326,Z1326⟩,(R u63 Z2839 63),(R Z4666 u124 124)⟩,⟨⟨Z544,Z6766,Z544,Z544⟩,Z1641,Z3337,Z4945⟩,⟨⟨(R u1 Z827 1),Z6889,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u7 Z1986 7),Z3594,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5476 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z7275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2479 u44 44) u64 64),(R Z4041 u124 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z5805 u114 114) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R Z7781 u31 31),Z1372,Z1372⟩,(R u120 Z2928 120),(R Z4773 u102 102)⟩,⟨⟨(R Z621 u45 45),Z6798,(R Z621 u45 45),(R Z621 u45 45)⟩,(R u65 Z1698 65),Z3386,Z4984⟩,⟨⟨Z883,(R (R Z6936 u28 28) u80 80),Z883,Z883⟩,(R u71 Z2022 71),Z3656,(R Z5292 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5350 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),(R (R Z7073 u31 31) u80 80),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2209,Z3783⟩,⟨⟨Z268,(R (R Z5603 u102 102) u115 115),Z268,Z268⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z7467 u80 80),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z2629,(R Z4322 u100 100)⟩,⟨⟨(R u106 Z470 106),Z6731,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u84 Z1437 84),(R u57 Z3033 57),(R Z4836 u124 124)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z6839 u28 28) u31 31),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,Z1791,Z3471,(R Z5037 u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5388 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u29 Z1032 29),(R Z7140 u31 31),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u108 (R u106 Z2281 106) 108),Z3861⟩,⟨⟨(R u71 Z319 71),(R Z5648 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),(R Z7590 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2764,(R Z4526 u102 102)⟩,⟨⟨Z500,Z6750,Z500,Z500⟩,(R (R Z1601 u93 93) u127 127),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z4899 u124 124)⟩,⟨⟨Z771,Z6864,Z771,Z771⟩,(R u109 Z1911 109),Z3563,(R Z5203 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5445 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z7220,Z1103,Z1103⟩,(R u63 Z2420 63),(R Z3931 u102 102)⟩,⟨⟨(R u7 Z337 7),(R (R Z5723 u102 102) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1337 u122 122),(R (R Z7734 u28 28) u31 31),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z2848 u56 56),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z548,(R Z6780 u80 80),Z548,Z548⟩,(R Z1656 u80 80),Z3353,Z4953⟩,⟨⟨(R u65 Z849 65),Z6893,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1993 7),Z3615,(R Z5249 u100 100)⟩⟩,⟨⟨⟨Z159,Z5490,Z159,Z159⟩,⟨(R u71 Z1158 71),Z7325,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2504 u80 80) u110 110),Z4059⟩,⟨⟨(R u1 Z389 1),(R Z5843 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z7811,Z1379,Z1379⟩,(R u57 Z2946 57),(R Z4782 u124 124)⟩,⟨⟨Z652,(R Z6808 u28 28),Z652,Z652⟩,Z1712,Z3415,(R Z4989 u124 124)⟩,⟨⟨(R u84 Z901 84),Z6964,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2041,Z3670,(R Z5303 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5357 u100 100) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z7088,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u108 Z2220 108),Z3803⟩,⟨⟨Z290,(R Z5620 u115 115),Z290,Z290⟩,⟨(R u120 (R u84 Z1221 84) 120),Z7494,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,(R Z2635 u52 52),(R Z4362 u124 124)⟩,⟨⟨Z478,Z6735,Z478,Z478⟩,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u7 Z714 7),(R Z6845 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1816 u100 100) u115 115),Z3501,(R Z5043 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5403 u114 114) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1062,Z7152,Z1062,Z1062⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3866⟩,⟨⟨(R u71 Z324 71),(R (R Z5659 u100 100) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z7615,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2770 u125 125),(R Z4613 u124 124)⟩,⟨⟨Z518,(R Z6754 u28 28),Z518,Z518⟩,(R (R Z1605 u93 93) u127 127),Z3318,(R Z4931 u114 114)⟩,⟨⟨Z777,Z6875,Z777,Z777⟩,(R u46 Z1926 46),Z3570,Z5213⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5455 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,(R (R Z7248 u28 28) u31 31),Z1124,Z1124⟩,(R u109 Z2431 109),Z3982⟩,⟨⟨(R u7 Z341 7),(R (R Z5736 u102 102) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z7741 u28 28),Z1341,Z1341⟩,(R u120 (R u116 Z2905 116) 120),Z4736⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z6785 u80 80),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u1 Z1663 1),Z3372,Z4959⟩,⟨⟨(R u65 Z856 65),Z6898,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2007 71),Z3632,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5497 u114 114) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),(R Z7416 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2515 57),(R Z4115 u124 124)⟩,⟨⟨(R u1 Z402 1),(R (R Z5858 u114 114) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1387,(R u121 Z2957 121),(R Z4794 u115 115)⟩,⟨⟨Z657,Z6813,Z657,Z657⟩,(R Z1734 u42 42),Z3427,(R (R Z4997 u100 100) u115 115)⟩,⟨⟨Z917,(R Z7001 u31 31),Z917,Z917⟩,(R Z2054 u56 56),Z3719,(R Z5316 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5364 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7102,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u108 Z2224 108),Z3825⟩,⟨⟨(R Z298 u102 102),(R Z5633 u115 115),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z7531 u31 31),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R (R Z2740 u54 54) u61 61),(R Z4477 u100 100)⟩,⟨⟨Z483,Z6740,Z483,Z483⟩,(R u126 Z1542 126),(R u126 Z3201 126),(R (R Z4857 u102 102) u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z6851 u31 31),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1825,Z3521,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5410 u115 115) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u93 93),Z7166,(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u62 (R u46 Z2362 46) 62),Z3881⟩,⟨⟨(R u71 Z328 71),(R Z5676 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7689 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2825,(R Z4650 u114 114)⟩,⟨⟨Z538,Z6759,Z538,Z538⟩,Z1633,Z3326,Z4939⟩,⟨⟨(R u1 Z814 1),Z6885,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u46 Z1939 46),Z3579,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5460 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,Z7267,Z1128,Z1128⟩,Z2454,Z4014⟩,⟨⟨(R u71 Z361 71),(R (R Z5748 u102 102) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z7751 u28 28),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u120 (R u116 Z2916 116) 120),Z4747⟩,⟨⟨(R u108 Z588 108),(R Z6790 u80 80),(R u108 Z588 108),(R u108 Z588 108)⟩,(R u1 Z1675 1),Z3378,(R Z4964 u124 124)⟩,⟨⟨Z871,Z6910,Z871,Z871⟩,(R u71 Z2016 71),Z3647,(R (R Z5266 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5587 u100 100) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z7445 u28 28) u80 80),Z1182,Z1182⟩,(R (R Z2556 u114 114) u115 115),(R Z4247 u124 124)⟩,⟨⟨(R u65 Z424 65),Z6717,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1391,(R u63 (R u57 Z3019 57) 63),(R Z4802 u102 102)⟩,⟨⟨Z683,Z6821,Z683,Z683⟩,Z1768,Z3441,(R (R Z5006 u102 102) u114 114)⟩,⟨⟨(R Z940 u20 20),Z7045,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2078 u100 100) u102 102),Z3756,(R Z5325 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19203 ok19203)
