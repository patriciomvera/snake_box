import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s23904 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503889449974857772) (lf 155653) (lf 155653)) (node (lf 34638307680295) (lf 1103472077786349576) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913153249393756454942) (lf 747678908983590932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244331)) (node (node (lf 647185) (lf 126458065109076) (lf 647185) (lf 647185)) (node (lf 5033746499) (lf 1103503964563554326) (lf 5033746499) (lf 5033746499)) (node (lf 57731139051561) (lf 882796793409601574) (lf 57731139051561) (lf 57731139051561)) (lf 3162479)) (node (node (lf 221205) (lf 9371846811632964010042) (lf 221205) (lf 221205)) (node (lf 58829979639883) (lf 1130512369932877872) (lf 58829979639883) (lf 58829979639883)) (lf 2056371) (lf 123155503644696)) (node (node (lf 57727112224777) (lf 8265123239698251857992) (lf 57727112224777) (lf 57727112224777)) (node (lf 2023623) (lf 828752500516749320) (lf 2023623) (lf 2023623)) (lf 69826975227999) (lf 1144016568389681192))) (node (node (node (lf 106663500726404) (lf 1144008871808679980) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076626847213796245654) (lf 1103503963624030216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 8781397859094644441110) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 137999044902938) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 8781541988576371720240) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 794649) (lf 9372062984415078187066) (lf 794649) (lf 794649)) (node (lf 12249124504285601153092) (lf 134706147819630) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8523800679) (lf 1116976278525181976)) (node (node (lf 59926672416811) (lf 9150539935839179931724) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646745) (lf 891787499989942280) (lf 1646745) (lf 1646745)) (lf 2105593) (lf 954875276826345512))) (node (node (node (lf 13221666949) (lf 12483117114) (lf 13221666949) (lf 13221666949)) (node (lf 11585104751532957843482) (lf 1130500272888872972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1099008066820014244) (lf 8781559988681230073878) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440973)) (node (node (lf 1237015) (lf 900819985864589366) (lf 1237015) (lf 1237015)) (node (lf 125908377182341) (lf 1103478676869480486) (lf 125908377182341) (lf 125908377182341)) (node (lf 1648378493627318350) (lf 909834883848290372) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3539327)) (node (node (lf 12013854883) (lf 1026937269984591936) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 1130525565414785092) (lf 7449862223) (lf 7449862223)) (lf 206716307161204) (lf 9150593950447406153752)) (node (node (lf 8707655931444491223180) (lf 9371972926716181774420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608357357895706) (lf 8781316788803793485836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449) (lf 100067101294636))) (node (node (node (lf 106507) (lf 125357748158536) (lf 106507) (lf 106507)) (node (lf 69823350956087) (lf 134702523645972) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 101166076461092) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 12416393367) (lf 1144014369366818870) (lf 12416393367) (lf 12416393367)) (node (lf 1646665) (lf 134702523826218) (lf 1646665) (lf 1646665)) (lf 1007715) (lf 10200875032)) (node (node (lf 56628540153895) (lf 136347495776320) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569875) (lf 134705073422430) (lf 14698569875) (lf 14698569875)) (lf 2105595) (lf 524328)) (node (node (lf 26941055115281) (lf 9372063007504822370404) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510321741) (lf 855785093665898508) (lf 6510321741) (lf 6510321741)) (lf 3244315) (lf 954857684640202796)))) (node (node (node (node (lf 286731) (lf 8486484153190006341676) (lf 286731) (lf 286731)) (node (lf 101717107957927) (lf 1130496974085505032) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862875) (lf 101165002719252) (lf 140202833862875) (lf 140202833862875)) (lf 3522861)) (node (node (lf 139273) (lf 123159932829786) (lf 139273) (lf 139273)) (node (lf 13624713411) (lf 1130534358420930582) (lf 13624713411) (lf 13624713411)) (node (lf 59930565173323) (lf 891813892698193962) (lf 59930565173323) (lf 59930565173323)) (lf 3342703)) (node (node (lf 1279072873453092876) (lf 8486484160886587736122) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 99740291233317385855918090) (lf 134701986414640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 9224480056518695862450) (lf 136349643374616)) (node (node (lf 58827831861283) (lf 8486511190180933402696) (lf 58827831861283) (lf 58827831861283)) (node (lf 14161600663) (lf 7305658325498614562824) (lf 14161600663) (lf 14161600663)) (lf 14093884496544902529118) (lf 125351036977192))) (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (node (lf 12416630936) (lf 1130534357481406472) (lf 12416630936) (lf 12416630936)) (node (lf 15504007363) (lf 7453250300183650320406) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (node (lf 125907571876035) (lf 1130496975964553252) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693645) (lf 999906881764573252) (lf 7315693645) (lf 7315693645)) (lf 3375485)) (node (node (lf 6510092313) (lf 1008916274136809536) (lf 6510092313) (lf 6510092313)) (node (lf 13758980293) (lf 1103490773108179006) (lf 13758980293) (lf 13758980293)) (lf 16712130791) (lf 8265042148516679974936)) (node (node (lf 11068532859376786292772) (lf 981896876067078220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16711950489) (lf 5682263784414951669772) (lf 16711950489) (lf 16711950489)) (lf 3219847) (lf 1035947767908483112))) (node (node (node (lf 319495) (lf 14227767360) (lf 319495) (lf 319495)) (node (lf 105015911276715) (lf 1103490769752735756) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029942616103) (lf 909828290133966874) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 10256632915856606773254) (lf 1116992771199598646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670170696942895236) (lf 1103489671985922086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958119) (lf 8781560015069509140550) (lf 1958119) (lf 1958119)) (lf 524299)) (node (node (lf 1351717) (lf 1144034160575987776) (lf 1351717) (lf 1351717)) (node (lf 1843401) (lf 1103492972668338246) (lf 1843401) (lf 1843401)) (lf 1153058410315284664) (lf 1116976278525526040)) (node (node (lf 1450155) (lf 1035947768177016922) (lf 1450155) (lf 1450155)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (lf 3162383) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 139651399532616) (lf 1155085) (lf 1155085)) (node (lf 11732696719620923932702) (lf 134700107366420) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1071983720075411622) (lf 8781541981979301953572) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3514795)) (node (node (lf 12416393353) (lf 981886979388473402) (lf 12416393353) (lf 12416393353)) (node (lf 57729259970569) (lf 1103490771766001706) (lf 57729259970569) (lf 57729259970569)) (lf 111830139851395718072385586) (lf 1035911484024356888)) (node (node (lf 10847144912192639614982) (lf 8043699260418551283784) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102762974726246480931749908) (lf 5460866824533992112136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2105589) (lf 14630469672)) (node (node (lf 1369129474381381648) (lf 137999045009434) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 761933) (lf 7453376395475658784780) (lf 761933) (lf 761933)) (lf 3490077) (lf 7527172396562072010796)))) (node (node (node (node (lf 548899) (lf 1008900881645305900) (lf 548899) (lf 548899)) (node (lf 101717107859607) (lf 138001058430984) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 6272631657866327261206) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 1543675923) (lf 139652607492186) (lf 1543675923) (lf 1543675923)) (node (lf 15235342531) (lf 1103478676064174106) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801067) (lf 891806191687614506) (lf 61030076801067) (lf 61030076801067)) (lf 3424627)) (node (node (lf 778271) (lf 1008908578226700346) (lf 778271) (lf 778271)) (node (lf 13691871426) (lf 138001461477438) (lf 13691871426) (lf 13691871426)) (lf 958549) (lf 9371765728147973521432)) (node (node (lf 10994736881380117200906) (lf 9371981927318366765128) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843413) (lf 7305703361494888349704) (lf 1843413) (lf 1843413)) (lf 140203773386943) (lf 918844280247222312))) (node (node (node (lf 9463472261) (lf 136351656640566) (lf 9463472261) (lf 9463472261)) (node (lf 136351858475160) (lf 1130485979237498892) (lf 136351858475160) (lf 136351858475160)) (node (lf 107598678076773038304280644) (lf 792716004769005590) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 5704458261) (lf 7379535399074901999670) (lf 5704458261) (lf 5704458261)) (node (lf 117111747322053) (lf 1103489671851704356) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941709) (lf 1071965575314260038) (lf 1941709) (lf 1941709)) (lf 3473789)) (node (node (lf 2885984291) (lf 1117002666804314176) (lf 2885984291) (lf 2885984291)) (node (lf 14832738445) (lf 1130525565012131902) (lf 14832738445) (lf 14832738445)) (lf 2089207) (lf 918817893981454360)) (node (node (lf 103915460059301) (lf 9371954907919625748556) (lf 103915460059301) (lf 103915460059301)) (node (lf 52233044189211) (lf 6493920523659648335884) (lf 52233044189211) (lf 52233044189211)) (lf 3350935) (lf 1035951066443415592))) (node (node (node (lf 79791760533807327459983364) (lf 15435874368) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9224227824150620029082) (lf 1130525561656688652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 65428391780391) (lf 747687705076613156) (lf 65428391780391) (lf 65428391780391)) (lf 3539285)) (node (node (lf 1253401) (lf 9371846809433940754486) (lf 1253401) (lf 1253401)) (node (lf 12027628456416746422278) (lf 1103492970520854566) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1958065) (lf 15435874315)) (node (node (lf 125905692565637) (lf 1117015860944044096) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704933395) (lf 134703462809670) (lf 5704933395) (lf 5704933395)) (lf 1007707) (lf 981879282806915112)) (node (node (lf 1400999) (lf 9150612004428334268512) (lf 1400999) (lf 1400999)) (node (lf 9224362949183415074970) (lf 8781325796003048243212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293455) (lf 11543593004))) (node (node (node (lf 81000834017446539126980612) (lf 125358016593996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 17114325179) (lf 1130494776001740822) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 792724800862027814) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 50031738740763) (lf 1116994970222854202) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490512009) (lf 138000118644778) (lf 13490512009) (lf 13490512009)) (lf 2007251) (lf 8264916047727113371672)) (node (node (lf 26940786663461) (lf 918844282260521032) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832803989) (lf 6124985639985762959368) (lf 14832803989) (lf 14832803989)) (lf 2007277) (lf 868392)) (node (node (lf 3959840803) (lf 16443179131) (lf 3959840803) (lf 3959840803)) (node (lf 15101305045) (lf 5682272796012252938260) (lf 15101305045) (lf 15101305045)) (lf 3162407) (lf 900814490588217388)))) (node (node (node (node (lf 1597573) (lf 9371972904725949218860) (lf 1597573) (lf 1597573)) (node (lf 105015642742935) (lf 1130511267736879112) (lf 105015642742935) (lf 105015642742935)) (node (lf 2105569) (lf 8781388851895389683734) (lf 2105569) (lf 2105569)) (lf 3359035)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 1130511268944838682) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609002) (lf 101166881767472) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408249)) (node (node (lf 4228112407) (lf 9150620990736868098106) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 134703731900490) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 900803493190172696)) (node (node (lf 102266125508770) (lf 8265096220299510841420) (lf 102266125508770) (lf 102266125508770)) (node (lf 1843401) (lf 101164197412872) (lf 1843401) (lf 1843401)) (lf 9408965512754617893054) (lf 1026930672914726952))) (node (node (node (lf 10000375941) (lf 112162668904506) (lf 10000375941) (lf 10000375941)) (node (lf 34638576050203) (lf 1130494775330652172) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 8191246163922941165590) (lf 125909316706469) (lf 125909316706469)) (lf 3260743)) (node (node (lf 116558434312338) (lf 8486340043499488362550) (lf 116558434312338) (lf 116558434312338)) (node (lf 125907571875973) (lf 134701181108260) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 7305793463174249873470) (lf 15906480301) (lf 15906480301)) (lf 3383707)) (node (node (lf 11208532131) (lf 112157300195392) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 1103490773510832196) (lf 6375989323) (lf 6375989323)) (lf 2023607) (lf 9371927857734559154200)) (node (node (lf 103915460010125) (lf 1117004865827848268) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232909840411) (lf 7305577262904345001996) (lf 52232909840411) (lf 52232909840411)) (lf 3178761) (lf 1144039658134208552))) (node (node (node (lf 13422895236) (lf 112163608428616) (lf 13422895236) (lf 13422895236)) (node (lf 12685099180) (lf 1130488178797658132) (lf 12685099180) (lf 12685099180)) (node (lf 131407143526567) (lf 792723701350400036) (lf 131407143526567) (lf 131407143526567)) (lf 3473755)) (node (node (lf 1677893641) (lf 9371972910223507357750) (lf 1677893641) (lf 1677893641)) (node (lf 12027736546106338197510) (lf 137999850209318) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007735) (lf 102261695397895)) (node (node (lf 125355399856260) (lf 1117018059967332416) (lf 125355399856260) (lf 125355399856260)) (node (lf 1794259) (lf 1130525565817438282) (lf 1794259) (lf 1794259)) (lf 2056379) (lf 1116987273641295912)) (node (node (lf 1958055) (lf 9372063005305799114848) (lf 1958055) (lf 1958055)) (node (lf 6241869909) (lf 7305658327697637818380) (lf 6241869909) (lf 6241869909)) (lf 3227927) (lf 837764092986343468))) (node (node (node (lf 112161729912964) (lf 139651667968076) (lf 112161729912964) (lf 112161729912964)) (node (lf 175926223028272) (lf 1130507970141470742) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500754985) (lf 909828290939273254) (lf 66527500754985) (lf 66527500754985)) (lf 3359083)) (node (node (lf 14631002258) (lf 8043681238323460374586) (lf 14631002258) (lf 14631002258)) (node (lf 13490495625) (lf 1130507971886301232) (lf 13490495625) (lf 13490495625)) (lf 2023635) (lf 109961363914776)) (node (node (lf 57727649128487) (lf 8412670170690432434248) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728663) (lf 666607518621007880) (lf 1728663) (lf 1728663)) (lf 1941693) (lf 981886979388424232)) (node (node (lf 12550824099) (lf 138004682154094) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 7453160227091591118868) (lf 1826911) (lf 1826911)) (lf 3309863) (lf 8265060173910305767468))))) (node (node (node (node (node (lf 286725) (lf 9371864818334892130348) (lf 286725) (lf 286725)) (node (lf 34638307581975) (lf 1130493675550572552) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424664121374) (lf 7305676346494193844244) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260715)) (node (node (lf 9961593097067841011718) (lf 14227947604) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 5570650179) (lf 1130525562327777302) (lf 5570650179) (lf 5570650179)) (node (lf 66527500509225) (lf 891803992664358950) (lf 66527500509225) (lf 66527500509225)) (lf 3244399)) (node (node (lf 221197) (lf 8265060181606887161914) (lf 221197) (lf 221197)) (node (lf 58829979607107) (lf 1130514568956166192) (lf 58829979607107) (lf 58829979607107)) (lf 1859795) (lf 125354526933016)) (node (node (lf 57727649128457) (lf 8412697192288196706376) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630359) (lf 738665112659066888) (lf 1630359) (lf 1630359)) (lf 69826975227967) (lf 109955995140136))) (node (node (node (lf 1089541) (lf 12214337590) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651826838) (lf 1130525561388253192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 6494019608349008805910) (lf 15504023779) (lf 15504023779)) (lf 3309887)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (node (lf 97926090784102505085681668) (lf 1130534358689366042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742821) (lf 882809992917844030) (lf 7315742821) (lf 7315742821)) (lf 3539321)) (node (node (lf 532497) (lf 918844280247222336) (lf 532497) (lf 532497)) (node (lf 12249124504285601153036) (lf 138004682702958) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 8523800631) (lf 1143997876692058136)) (node (node (lf 24741897609229) (lf 9371900864724097204300) (lf 24741897609229) (lf 24741897609229)) (node (lf 2039961) (lf 909801898499457032) (lf 2039961) (lf 2039961)) (lf 2105569) (lf 1026932871938015272))) (node (node (node (lf 13221798021) (lf 136351925076026) (lf 13221798021) (lf 13221798021)) (node (lf 11585104749883086422042) (lf 134702523580428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 1071939182069088278) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 84022336846697872777953286) (lf 981884780365217846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172896167502018) (lf 1130500274633703462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1648386740300103758) (lf 1071964470836527172) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 10200743943)) (node (node (lf 15235080355) (lf 116555346772032) (lf 15235080355) (lf 15235080355)) (node (lf 15101173961) (lf 134703328591940) (lf 15101173961) (lf 15101173961)) (lf 206716307144808) (lf 9371954879332323426328)) (node (node (lf 8707709976289488486540) (lf 9372062998708729348180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584816600607743361050) (lf 6051207673089068548108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178765) (lf 11543248940))) (node (node (node (lf 221195) (lf 126457259802696) (lf 221195) (lf 221195)) (node (lf 69823350956063) (lf 138001058529300) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805189808295) (lf 1071957877390688292) (lf 135805189808295) (lf 135805189808295)) (lf 3375457)) (node (node (lf 101715094446217) (lf 9372062982216054931510) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259987013) (lf 138001058709546) (lf 57729259987013) (lf 57729259987013)) (lf 811091) (lf 83567179005976)) (node (node (lf 10846928731713944436742) (lf 139646433312832) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1744981) (lf 138003608305758) (lf 1744981) (lf 1744981)) (lf 2056429) (lf 13422362664)) (node (node (lf 11215908654132547092496) (lf 1144040757645885542) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 794717) (lf 891813890684928012) (lf 794717) (lf 794717)) (lf 3277083) (lf 1008900880973955116)))) (node (node (node (node (lf 548875) (lf 9150566939844758159404) (lf 548875) (lf 548875)) (node (lf 101717107957911) (lf 1103478674856214536) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114603743) (lf 7453376399873705295892) (lf 17114603743) (lf 17114603743)) (lf 3178801)) (node (node (lf 3288473609) (lf 125358956118106) (lf 3288473609) (lf 3288473609)) (node (lf 14161584323) (lf 1130493676758532122) (lf 14161584323) (lf 14161584323)) (node (lf 59930565173291) (lf 101166479114282) (lf 59930565173291) (lf 59930565173291)) (lf 3482023)) (node (node (lf 253979) (lf 981886980462428218) (lf 253979) (lf 253979)) (node (lf 99740291233317385788735498) (lf 138000521297968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007157) (lf 139648178307096)) (node (node (lf 10994520700901422022666) (lf 8486529204579442917448) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16577716423) (lf 747672311913824264) (lf 16577716423) (lf 16577716423)) (lf 14093884496544902529086) (lf 126450682822696))) (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (node (lf 16644513974) (lf 1103463281961631756) (lf 16644513974) (lf 16644513974)) (node (lf 15504007331) (lf 8781415873493153955862) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 14161240211) (lf 16643981418) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289283) (lf 1103478676735262756) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315693613) (lf 107764488405060) (lf 7315693613) (lf 7315693613)) (lf 3391869)) (node (node (lf 10625756967207314849808) (lf 1026930672914726976) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 13758980237) (lf 1130512370872401982) (lf 13758980237) (lf 13758980237)) (lf 2040055) (lf 8412616101106624823320)) (node (node (lf 11068532859376786243596) (lf 8486511192379956658252) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1117015867118911640) (lf 6051198665889813790732) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3252619) (lf 119853881704488))) (node (node (node (lf 581639) (lf 14630469696) (lf 581639) (lf 581639)) (node (lf 105015911276699) (lf 1130512367516958732) (lf 105015911276699) (lf 105015911276699)) (node (lf 65427989127207) (lf 101165405372442) (lf 65427989127207) (lf 65427989127207)) (lf 3424597)) (node (node (lf 12282175639) (lf 7527172402059630149686) (lf 12282175639) (lf 12282175639)) (node (lf 8412670172895966150788) (lf 1130511269750145062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2089199) (lf 8781650087062056714310) (lf 2089199) (lf 2089199)) (lf 15033171975)) (node (node (lf 55528357437477) (lf 1026943867054456896) (lf 55528357437477) (lf 55528357437477)) (node (lf 15034056904) (lf 1130514570432561222) (lf 15034056904) (lf 15034056904)) (lf 2056315) (lf 1143997876692402200)) (node (node (lf 1450151) (lf 9371981937213971415130) (lf 1450151) (lf 1450151)) (node (lf 9224371956933029675210) (lf 828744804203675660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211535) (lf 123156845821996))) (node (node (node (lf 24740152582149) (lf 116561923440716) (lf 24740152582149) (lf 24740152582149)) (node (lf 11732696719070832541726) (lf 137998642249748) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1108012517094375590) (lf 7305676356389798494246) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375461)) (node (node (lf 828746454143238280) (lf 1008908577555349562) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13490512069) (lf 1130512369530224682) (lf 13490512069) (lf 13490512069)) (lf 2023669) (lf 94568200896536)) (node (node (lf 127005875298467) (lf 8265060189303468556360) (lf 127005875298467) (lf 127005875298467)) (node (lf 12544308438262509764628) (lf 6124949611188743929864) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2105581) (lf 15033172008)) (node (node (lf 1450157) (lf 137999716098084) (lf 1450157) (lf 1450157)) (node (lf 15101305051) (lf 891789699013197836) (lf 15101305051) (lf 15101305051)) (lf 3522845) (lf 7822320301741961707564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954890327439704108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015642841255) (lf 1103486371437723656) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556818524) (lf 6493992586751244533782) (lf 193520556818524) (lf 193520556818524)) (lf 3359031)) (node (node (lf 1812111379) (lf 125359358771296) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 1130500273828397082) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 8781541985277836836906) (lf 61030076604459) (lf 61030076604459)) (lf 3539315)) (node (node (lf 2080595991) (lf 9371954898024021098554) (lf 2080595991) (lf 2080595991)) (node (lf 14631403723) (lf 134703329247300) (lf 14631403723) (lf 14631403723)) (lf 2040053) (lf 837753097870065688)) (node (node (lf 12550774955) (lf 1117002666804592712) (lf 12550774955) (lf 12550774955)) (node (lf 1745097) (lf 792708308187611144) (lf 1745097) (lf 1745097)) (lf 9445881521099734106334) (lf 954873077803057192))) (node (node (node (lf 10000343173) (lf 139650191573046) (lf 10000343173) (lf 10000343173)) (node (lf 16644513944) (lf 1130488178260787212) (lf 16644513944) (lf 16644513944)) (node (lf 107598678076773038304280612) (lf 855785094336987158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439)) (node (node (lf 117108257235091) (lf 8043618185729653817398) (lf 117108257235091) (lf 117108257235091)) (node (lf 125907840344261) (lf 1103490771363348516) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941677) (lf 111063023288394) (lf 1941677) (lf 1941677)) (lf 3506557)) (node (node (lf 2886000675) (lf 1144024264971190336) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 134702925938750) (lf 121509793800333) (lf 121509793800333)) (lf 17114783927) (lf 9150503878454858579992)) (node (node (lf 95119232770189) (lf 1026932872340865100) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133398212635) (lf 828743704692031500) (lf 51133398212635) (lf 51133398212635)) (lf 3449251) (lf 1117015860944044072))) (node (node (node (lf 79791760605864921497911300) (lf 868416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9224218816401005428890) (lf 134699570495500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 61029808136231) (lf 828755800930730020) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 1677910037) (lf 8486484158687564480566) (lf 1677910037) (lf 1677910037)) (node (lf 98531217785703672605851654) (lf 1130514568285077542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941681) (lf 16643981323)) (node (node (lf 94569074278532) (lf 1144037459110920256) (lf 94569074278532) (lf 94569074278532)) (node (lf 1745107) (lf 138001997692998) (lf 1745107) (lf 1745107)) (lf 1007675) (lf 1008900880973791272)) (node (node (lf 1564843) (lf 9150621011627589025888) (lf 1564843) (lf 1564843)) (node (lf 9224371956382669815962) (lf 828747003226963980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326223) (lf 136350985551916))) (node (node (node (lf 112711552835717) (lf 126457528238156) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114325175) (lf 1130496975025029142) (lf 17114325175) (lf 17114325175)) (node (lf 57731273498697) (lf 855785095410728998) (lf 57731273498697) (lf 57731273498697)) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 1144016568389730362) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490512009) (lf 1130534359763107882) (lf 13490512009) (lf 13490512009)) (lf 2007219) (lf 100065759117336)) (node (node (lf 22542605918217) (lf 9150503904843137646664) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295802005) (lf 6493920521460625080328) (lf 14295802005) (lf 14295802005)) (lf 2007261) (lf 16643981352)) (node (node (lf 12550856883) (lf 138001460928574) (lf 12550856883) (lf 12550856883)) (node (lf 15101305037) (lf 6272568606372032331796) (lf 15101305037) (lf 15101305037)) (lf 3211559) (lf 9150485875051465343020)))) (node (node (node (node (lf 1335443) (lf 1035922479409578028) (lf 1335443) (lf 1335443)) (node (lf 7010591510958326464662) (lf 1103490769484300296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 6494001593950499291158) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (node (lf 46734412161093) (lf 1130512368456482842) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261412394) (lf 7305793455477668479024) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424633)) (node (node (lf 6375596055) (lf 9371981919621785370682) (lf 6375596055) (lf 6375596055)) (node (lf 59928551710789) (lf 134705074077790) (lf 59928551710789) (lf 59928551710789)) (lf 8523817079) (lf 1026904284635594776)) (node (node (lf 1417261) (lf 8412670172889455689804) (lf 1417261) (lf 1417261)) (node (lf 2040033) (lf 7231979435594699227144) (lf 2040033) (lf 2040033)) (lf 17249067257) (lf 1035937872303685672))) (node (node (node (lf 11074117765) (lf 119859250413626) (lf 11074117765) (lf 11074117765)) (node (lf 32439015923739) (lf 1103475376589717516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260036) (lf 8781541974282720559126) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293511)) (node (node (lf 954846693886673028) (lf 837769593363054646) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377247941) (lf 1130534359360454692) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 882809987549134910) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 11476967587) (lf 1117004865827602496) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 1130512371275055172) (lf 7449731147) (lf 7449731147)) (lf 2039929) (lf 8412724187497681911832)) (node (node (lf 130303739076749) (lf 1144026463994724428) (lf 130303739076749) (lf 130303739076749)) (node (lf 50033349713947) (lf 7453151215494289850380) (lf 50033349713947) (lf 50033349713947)) (lf 3211529) (lf 1144040757645852712))) (node (node (node (lf 109961364447364) (lf 116561655005256) (lf 109961364447364) (lf 109961364447364)) (node (lf 1564735) (lf 1130494775867523092) (lf 1564735) (lf 1564735)) (node (lf 127008828350631) (lf 855785095276511268) (lf 127008828350631) (lf 127008828350631)) (lf 3490139)) (node (node (lf 10268893333) (lf 1035927976967716918) (lf 10268893333) (lf 10268893333)) (node (lf 15503794375) (lf 1130534359494672422) (lf 15503794375) (lf 15503794375)) (lf 974947) (lf 119852807749639)) (node (node (lf 1026915284114751620) (lf 1144039658134208576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 134703731245130) (lf 1728707) (lf 1728707)) (lf 1007725) (lf 1144008871808172072)) (node (node (lf 1958079) (lf 9371981942711529554020) (lf 1958079) (lf 1958079)) (node (lf 6241869901) (lf 747674510937079820) (lf 6241869901) (lf 6241869901)) (lf 3277079) (lf 8043618180232095678508))) (node (node (node (lf 13691617421) (lf 119860995244116) (lf 13691617421) (lf 13691617421)) (node (lf 1597507) (lf 1103489670912180246) (lf 1597507) (lf 1597507)) (node (lf 57731273269289) (lf 999900283486847014) (lf 57731273269289) (lf 57731273269289)) (lf 3391851)) (node (node (lf 14631256219) (lf 8265042167208377647162) (lf 14631256219) (lf 14631256219)) (node (lf 1646729) (lf 1103489672657010736) (lf 1646729) (lf 1646729)) (lf 2023603) (lf 112160387203096)) (node (node (lf 57727112241161) (lf 8486457146985404858440) (lf 57727112241161) (lf 57727112241161)) (node (lf 1827015) (lf 828744803935240200) (lf 1827015) (lf 1827015)) (lf 1810621) (lf 1035930175722176552)) (node (node (lf 12550824083) (lf 1130480481410842632) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 828747003763834900) (lf 69825498701915) (lf 69825498701915)) (lf 3326247) (lf 8412634126500250615852))))) (node (node (node (node (node (lf 548869) (lf 8265096202707324796972) (lf 548869) (lf 548869)) (node (lf 65425170161703) (lf 1103473177297993736) (lf 65425170161703) (lf 65425170161703)) (node (lf 12913288357382577569822) (lf 792714905257377812) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309867)) (node (node (lf 1140957193) (lf 136353669906516) (lf 1140957193) (lf 1140957193)) (node (lf 6644392003) (lf 134700241584150) (lf 6644392003) (lf 6644392003)) (node (lf 61030211084363) (lf 8781541983078813581350) (lf 61030211084363) (lf 61030211084363)) (lf 3285391)) (node (node (lf 761883) (lf 8265096210403906191418) (lf 761883) (lf 761883)) (node (lf 99739700883462732043010058) (lf 1103503966308384816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763) (lf 126454038577176)) (node (node (lf 1400875) (lf 9150566955237920948296) (lf 1400875) (lf 1400875)) (node (lf 2023575) (lf 6494001586253917896712) (lf 2023575) (lf 2023575)) (lf 69826975096895) (lf 119852807749672))) (node (node (node (lf 872488965) (lf 112162400469046) (lf 872488965) (lf 872488965)) (node (lf 9076653868811560468630) (lf 134699302060040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 828755799991205910) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 12013723795) (lf 15435907174) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 1130494776941264932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742797) (lf 891817192172601406) (lf 7315742797) (lf 7315742797)) (lf 3187075)) (node (node (lf 794689) (lf 954873077803057216) (lf 794689) (lf 794689)) (node (lf 100344827939107644646129676) (lf 1103489673596534846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986798647) (lf 7527172385566955733016)) (node (node (lf 26941055082509) (lf 8265123241897275113548) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101239497) (lf 1071931485487693832) (lf 15101239497) (lf 15101239497)) (lf 3187075) (lf 112157300195368))) (node (node (node (lf 73735) (lf 13422362688) (lf 73735) (lf 73735)) (node (lf 105016045559963) (lf 1130507969470382092) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731273482279) (lf 828753601236353050) (lf 57731273482279) (lf 57731273482279)) (lf 3490125)) (node (node (lf 10256524826167014998022) (lf 1026920777310011446) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7822338331541218279556) (lf 138001058676774) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1648386740300070990) (lf 8191264204709729747014) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 94560953106439)) (node (node (lf 12013887651) (lf 1008926169741606976) (lf 12013887651) (lf 12013887651)) (node (lf 1679561) (lf 138001863475268) (lf 1679561) (lf 1679561)) (lf 16712130745) (lf 8486529178191163850776)) (node (node (lf 8707709974640019669132) (lf 1008926170412744794) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510733439179) (lf 6124994649384040972300) (lf 121510733439179) (lf 121510733439179)) (lf 3195149) (lf 109962706092076))) (node (node (node (lf 352267) (lf 13422641224) (lf 352267) (lf 352267)) (node (lf 69823216705591) (lf 1103489670777962516) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720846534) (lf 7453376408669798318116) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440993)) (node (node (lf 10268876937) (lf 900822184887844922) (lf 10268876937) (lf 10268876937)) (node (lf 40136939708425) (lf 1130507971483648042) (lf 40136939708425) (lf 40136939708425)) (lf 811059) (lf 1008889885857480728)) (node (node (lf 10847144904496058220550) (lf 1144050653250650176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12544308438262509879364) (lf 1130534363252768862) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056413) (lf 13690830888)) (node (node (lf 1369121227708629008) (lf 1144050653250650218) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6241820749) (lf 101164465848332) (lf 6241820749) (lf 6241820749)) (lf 3293467) (lf 1026915279751872556)))) (node (node (node (node (lf 286739) (lf 8412724198492798189612) (lf 286739) (lf 286739)) (node (lf 105015777091751) (lf 1130500272620437512) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587355) (lf 891794097059708948) (lf 17114587355) (lf 17114587355)) (lf 3211569)) (node (node (lf 401425) (lf 14630600794) (lf 401425) (lf 401425)) (node (lf 15235326147) (lf 1130494776270176282) (lf 15235326147) (lf 15235326147)) (node (lf 59930564976683) (lf 882798992432857130) (lf 59930564976683) (lf 59930564976683)) (lf 3359091)) (node (node (lf 253975) (lf 9371927876426256826426) (lf 253975) (lf 253975)) (node (lf 120410282221763) (lf 1130534360165761072) (lf 120410282221763) (lf 120410282221763)) (lf 991349) (lf 6863008534118911098904)) (node (node (lf 10994736873683535806474) (lf 1026930673317609544) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14966907031) (lf 765686710423339016) (lf 14966907031) (lf 14966907031)) (lf 14093884496544902398014) (lf 136347495432232))) (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (node (lf 136351858475160) (lf 1130484879725854732) (lf 136351858475160) (lf 136351858475160)) (node (lf 1035953273856082082) (lf 7305703369191469744150) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 17046683754) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840311491) (lf 134702523777060) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 1071964475802632260) (lf 7315497005) (lf 7315497005)) (lf 3416479)) (node (node (lf 1335331) (lf 1035937872303685696) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 1130514569895690302) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743) (lf 7822338305145354944536)) (node (node (lf 97318390292645) (lf 1008918473831350348) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (lf 3260675) (lf 1144034160575987752))) (node (node (node (lf 1122313) (lf 15033172032) (lf 1122313) (lf 1122313)) (node (lf 102816351084699) (lf 1130514566540247052) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273252903) (lf 6494001601647080685604) (lf 57731273252903) (lf 57731273252903)) (lf 3473749)) (node (node (lf 12282159251) (lf 7822320307239519846454) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172896167501956) (lf 1103490771497566246) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17114718439) (lf 1071965570348154950) (lf 17114718439) (lf 17114718439)) (lf 15033171979)) (node (node (lf 10773096719422698307588) (lf 1035951066443415616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1728595) (lf 1103503967784779846) (lf 1728595) (lf 1728595)) (lf 1040507) (lf 837764092583575592)) (node (node (lf 1564849) (lf 1144034160576118874) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675162) (lf 7305586270103599759372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244303) (lf 125355869110316))) (node (node (node (lf 5167489029) (lf 119860458373196) (lf 5167489029) (lf 5167489029)) (node (lf 12819325111) (lf 1130534358286712852) (lf 12819325111) (lf 12819325111)) (node (lf 1108016365720617126) (lf 828759099599880230) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391845)) (node (node (lf 1269787) (lf 1026922976333267002) (lf 1269787) (lf 1269787)) (node (lf 13490512069) (lf 1130514568553513002) (lf 13490512069) (lf 13490512069)) (lf 2056437) (lf 774702703086764056)) (node (node (lf 15503646887) (lf 8412634141893413404744) (lf 15503646887) (lf 15503646887)) (node (lf 117112149942421) (lf 6493884492663606050824) (lf 117112149942421) (lf 117112149942421)) (lf 2105565) (lf 15301640232)) (node (node (lf 1466419) (lf 138000118751274) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 8781541968785162420236) (lf 14832853205) (lf 14832853205)) (lf 3178785) (lf 8043681230626878980140)))) (node (node (node (node (lf 1204357) (lf 1026915280154820652) (lf 1204357) (lf 1204357)) (node (lf 105015642841239) (lf 1130507969201946632) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843423) (lf 828752501456273430) (lf 1843423) (lf 1843423)) (lf 3424567)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 138001058578458) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 855785096081817648) (lf 58830516477995) (lf 58830516477995)) (lf 3252619)) (node (node (lf 4228112411) (lf 9371972912422530613306) (lf 4228112411) (lf 4228112411)) (node (lf 119860459299010) (lf 138001864130628) (lf 119860459299010) (lf 119860459299010)) (lf 2007269) (lf 837753100688637976)) (node (node (lf 102815948431523) (lf 9372062992111659581512) (lf 102815948431523) (lf 102815948431523)) (node (lf 2040021) (lf 855785093397463048) (lf 2040021) (lf 2040021)) (lf 9445881521099734106302) (lf 981894675969933352))) (node (node (node (lf 11074084997) (lf 12482773050) (lf 11074084997) (lf 11074084997)) (node (lf 1531963) (lf 1103472078054785036) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 7453367393773962166294) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211591)) (node (node (lf 117108257235077) (lf 8264979114614571089974) (lf 117108257235077) (lf 117108257235077)) (node (lf 112713432342661) (lf 1103503965503078436) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676941) (lf 122058139566174) (lf 15906676941) (lf 15906676941)) (lf 3539325)) (node (node (lf 3422904355) (lf 954875276826345536) (lf 3422904355) (lf 3422904355)) (node (lf 8707854107422429315212) (lf 138001460822078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023655) (lf 9371864807339775852568)) (node (node (lf 103915728511141) (lf 9150611993433217990732) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232909905995) (lf 7010429357724455305228) (lf 52232909905995) (lf 52232909905995)) (lf 3547567) (lf 1144037459110920232))) (node (node (node (lf 10201669764) (lf 16643981376) (lf 10201669764) (lf 10201669764)) (node (lf 9224227823600260169882) (lf 1130534357749841932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 7305676355290286866468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)) (node (node (lf 13745439023113) (lf 9371927874227233570870) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736542807803314182) (lf 1130525563401519142) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2105521) (lf 837769590141796359)) (node (node (lf 125355869642914) (lf 1035953265466703936) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698586323) (lf 1103512763877933126) (lf 14698586323) (lf 14698586323)) (lf 2089211) (lf 1035922479140667432)) (node (node (lf 1958059) (lf 9371981940512506298464) (lf 1958059) (lf 1958059)) (node (lf 1810525) (lf 6494001588452941152268) (lf 1810525) (lf 1810525)) (lf 3162391) (lf 139649520484396))) (node (node (node (lf 11543879812) (lf 13691076684) (lf 11543879812) (lf 11543879812)) (node (lf 139650796044470) (lf 1130500273559961622) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731273498665) (lf 882806693175001126) (lf 57731273498665) (lf 57731273498665)) (lf 3539301)) (node (node (lf 120409073868947) (lf 7527172404258653405242) (lf 120409073868947) (lf 120409073868947)) (node (lf 1646789) (lf 134702523875376) (lf 1646789) (lf 1646789)) (lf 2056439) (lf 102264782405656)) (node (node (lf 57727112241189) (lf 8043735289215570313288) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002017000365523092) (lf 828743704423596040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007229) (lf 17046683688)) (node (node (lf 12282388643) (lf 138002266234954) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 6493929535256949604372) (lf 14832804045) (lf 14832804045)) (lf 3227943) (lf 9371846803936382615596)))) (node (node (node (node (lf 1597587) (lf 9150620983040286703660) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925158) (lf 1130512367248523272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 828753600967917590) (lf 6913040483) (lf 6913040483)) (lf 3522875)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (node (lf 55530505183301) (lf 1130514567479771162) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288167125515646877738) (lf 7453376415266868084784) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3449251)) (node (node (lf 6375858207) (lf 1116994970223198266) (lf 6375858207) (lf 6375858207)) (node (lf 42336231399437) (lf 138003608961118) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495) (lf 1035911484024553496)) (node (node (lf 26941055131685) (lf 8486457149184428113996) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843353) (lf 7305766411889671651336) (lf 1843353) (lf 1843353)) (lf 2105599) (lf 109958276907048))) (node (node (node (lf 13221601413) (lf 123157785346106) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751532957909034) (lf 1130496974353940492) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099008066820260004) (lf 8191264178321450680342) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342663)) (node (node (lf 116558232961156) (lf 9150422830154240180278) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747289221) (lf 1103475378334548006) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 891817186803892286) (lf 69826438324327) (lf 69826438324327)) (lf 3441023)) (node (node (lf 12013838499) (lf 981901273039798336) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 1130514570298343492) (lf 6375989319) (lf 6375989319)) (lf 1693419988264583272) (lf 8486511163792654336024)) (node (node (lf 6936768500368374268044) (lf 8486484175180238897236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 104576584825608357357961290) (lf 8191020978444014092300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227913) (lf 139646433312808))) (node (node (node (lf 13423018121) (lf 119860189937736) (lf 13423018121) (lf 13423018121)) (node (lf 35738356244535) (lf 1103478675661520916) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941383) (lf 891813892295540772) (lf 135805726941383) (lf 135805726941383)) (lf 3539291)) (node (node (lf 101715094462601) (lf 9371981917422762115126) (lf 101715094462601) (lf 101715094462601)) (node (lf 15503777987) (lf 1103478677137915946) (lf 15503777987) (lf 15503777987)) (lf 974931) (lf 139646432968711)) (node (node (lf 125355869642884) (lf 1117019159478976576) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728659) (lf 138002266128458) (lf 1728659) (lf 1728659)) (lf 893021) (lf 12214255656)) (node (node (lf 1450033) (lf 1117018059967381604) (lf 1450033) (lf 1450033)) (node (lf 761947) (lf 7305676342096147333132) (lf 761947) (lf 761947)) (lf 3293463) (lf 8264979109117012951084))) (node (node (node (lf 112161729912964) (lf 123159530176596) (lf 112161729912964) (lf 112161729912964)) (node (lf 4765294659) (lf 1130512368188047382) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 101166210678822) (lf 66527500738633) (lf 66527500738633)) (lf 3441003)) (node (node (lf 119859250946194) (lf 8412616119798322495546) (lf 119859250946194) (lf 119859250946194)) (node (lf 1663051) (lf 1130511270421233712) (lf 1663051) (lf 1663051)) (lf 2056419) (lf 116558433779736)) (node (node (lf 26940786647049) (lf 954873079279550536) (lf 26940786647049) (lf 26940786647049)) (node (lf 2023647) (lf 6125057697579801018376) (lf 2023647) (lf 2023647)) (lf 9445858999802391134396) (lf 102261695397928)) (node (node (lf 837769598262853778) (lf 1130485978969063432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825364451407) (lf 6494001592850987663380) (lf 69825364451407) (lf 69825364451407)) (lf 3162411) (lf 8486421102795223040044))))) (node (node (node (node (node (lf 155659) (lf 954857686116761644) (lf 155659) (lf 155659)) (node (lf 11437512784544503578662) (lf 1130494775062216712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321435) (lf 855785094202769428) (lf 15101321435) (lf 15101321435)) (lf 3326251)) (node (node (lf 139277) (lf 139652204838996) (lf 139277) (lf 139277)) (node (lf 13356277955) (lf 1103512760656707606) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084331) (lf 7305703380186586021930) (lf 61030211084331) (lf 61030211084331)) (lf 3309935)) (node (node (lf 172045) (lf 8412670162993851039802) (lf 172045) (lf 172045)) (node (lf 99740291179273090748661770) (lf 1130525564072607792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1728691) (lf 10201415704)) (node (node (lf 58827831877675) (lf 8412724213885960978504) (lf 58827831877675) (lf 58827831877675)) (node (lf 14967005383) (lf 828753600028393480) (lf 14967005383) (lf 14967005383)) (lf 69826438225983) (lf 123151745286184))) (node (node (node (lf 1409359877) (lf 116560447045686) (lf 1409359877) (lf 1409359877)) (node (lf 136901614297241) (lf 137997836943368) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 7305676347593705472022) (lf 15369789603) (lf 15369789603)) (lf 3408193)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (node (lf 112713432342723) (lf 1103475378200330276) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315742765) (lf 104465953521726) (lf 7315742765) (lf 7315742765)) (lf 3219847)) (node (node (lf 4362280977) (lf 981894675969933376) (lf 4362280977) (lf 4362280977)) (node (lf 12249124504285601103884) (lf 1130511271360757822) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 17114800375) (lf 7822320290746845429784)) (node (node (lf 59926672416805) (lf 8412697194487219961932) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101239449) (lf 5534689831825006821388) (lf 15101239449) (lf 15101239449)) (lf 3195139) (lf 1026937269984591912))) (node (node (node (lf 188423) (lf 13690830912) (lf 188423) (lf 188423)) (node (lf 103916399648923) (lf 1103489670241091596) (lf 103916399648923) (lf 103916399648923)) (node (lf 61029942616135) (lf 855785094605422618) (lf 61029942616135) (lf 61029942616135)) (lf 3375445)) (node (node (lf 10256632915856673923078) (lf 100062672191542) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8412634141899923931268) (lf 1130507971215212582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718439) (lf 909835983359918150) (lf 17114718439) (lf 17114718439)) (lf 94560953106443)) (node (node (lf 15235113123) (lf 1117012562409111616) (lf 15235113123) (lf 15235113123)) (node (lf 1843405) (lf 1130534361507938372) (lf 1843405) (lf 1843405)) (lf 17249018041) (lf 9150620972045170425880)) (node (node (lf 8707709976289488437388) (lf 9150593986731289870426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (lf 3244301) (lf 112161729380396))) (node (node (node (lf 614411) (lf 136352864600136) (lf 614411) (lf 614411)) (node (lf 11732417495893935570974) (lf 1130512368053829652) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1108016365720846502) (lf 891802893152731172) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490145)) (node (node (lf 12416393365) (lf 918836583665762362) (lf 12416393365) (lf 12416393365)) (node (lf 57729259986953) (lf 1130511270018580522) (lf 57729259986953) (lf 57729259986953)) (lf 679987) (lf 1026904284635398168)) (node (node (lf 10847144912192706764806) (lf 7822338331533634011208) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12544308438262509879316) (lf 138004682096744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056381) (lf 14227767336)) (node (node (lf 1369129474381414416) (lf 137998105485324) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 761941) (lf 7305793435686459179020) (lf 761941) (lf 761941)) (lf 3391773) (lf 94565114052652)))) (node (node (node (node (lf 548883) (lf 8486511174787770613804) (lf 548883) (lf 548883)) (node (lf 105015777091735) (lf 134702523547656) (lf 105015777091735) (lf 105015777091735)) (node (lf 139653010940122) (lf 828747003898052630) (lf 139653010940122) (lf 139653010940122)) (lf 3244337)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 1130496975293464602) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801099) (lf 7453376411968333201450) (lf 61030076801099) (lf 61030076801099)) (lf 3391859)) (node (node (lf 516127) (lf 8486511182484352008250) (lf 516127) (lf 516127)) (node (lf 119860459299010) (lf 134702926594110) (lf 119860459299010) (lf 119860459299010)) (lf 958565) (lf 819738699360550936)) (node (node (lf 10994736881380184383498) (lf 9150611991234194735176) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1108007568218308758) (lf 828759097586614280) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 14093884496544365527102) (lf 139646432968744))) (node (node (node (lf 4630814725) (lf 12214681654) (lf 4630814725) (lf 4630814725)) (node (lf 136351858475160) (lf 1103464381473275916) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876069) (lf 7453277321781414592534) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (node (lf 125908377182403) (lf 1130507971080994852) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941733) (lf 108864000032838) (lf 1941733) (lf 1941733)) (lf 3441021)) (node (node (lf 2617548835) (lf 109958276907072) (lf 2617548835) (lf 2617548835)) (node (lf 13758931085) (lf 1103503967247908926) (lf 13758931085) (lf 13758931085)) (lf 17114783975) (lf 8486421091800106762264)) (node (node (lf 103915728511147) (lf 9150593979034708475980) (lf 103915728511147) (lf 103915728511147)) (node (lf 52233044189259) (lf 6272559594774731063308) (lf 52233044189259) (lf 52233044189259)) (lf 3318163) (lf 1026943867054456872))) (node (node (node (lf 79790579942186610048679940) (lf 15301640256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9224227824150620029098) (lf 1103503963892465676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808365607) (lf 828753601907441700) (lf 61029808365607) (lf 61029808365607)) (lf 3490133)) (node (node (lf 100065759912082) (lf 8265042165009354391606) (lf 100065759912082) (lf 100065759912082)) (node (lf 1630279) (lf 1130512369261789222) (lf 1630279) (lf 1630279)) (lf 2105583) (lf 15301640203)) (node (node (lf 125905692565667) (lf 123152416636992) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107603027) (lf 1130525565549002822) (lf 6107603027) (lf 6107603027)) (lf 1007723) (lf 918828887084204072)) (node (node (lf 1958065) (lf 8486529217773582450784) (lf 1958065) (lf 1958065)) (node (lf 9224371956933029609626) (lf 7453160222693544607756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260687) (lf 126455380754476))) (node (node (node (lf 5167751181) (lf 123158993305676) (lf 5167751181) (lf 5167751181)) (node (lf 140200551866551) (lf 1130488178931875862) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 7305703377987562766374) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 6107389979) (lf 102261695447098) (lf 6107389979) (lf 6107389979)) (node (lf 1646791) (lf 1130525563669954602) (lf 1646791) (lf 1646791)) (lf 2007267) (lf 7822194189957278826520)) (node (node (lf 126456052375714) (lf 8486421118188385828936) (lf 126456052375714) (lf 126456052375714)) (node (lf 14832804037) (lf 630578721601978376) (lf 14832804037) (lf 14832804037)) (lf 2105533) (lf 15435874344)) (node (node (lf 3959873587) (lf 138000521404464) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 1071933684510949388) (lf 14832853197) (lf 14832853197)) (lf 3227941) (lf 8265042159511796252716)))) (node (node (node (node (lf 1335429) (lf 9150611975841031946284) (lf 1335429) (lf 1335429)) (node (lf 100617327796375) (lf 1103489669972656136) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 7305649325995941199894) (lf 1843421) (lf 1843421)) (lf 3522871)) (node (node (lf 3422773267) (lf 15033253984) (lf 3422773267) (lf 3422773267)) (node (lf 8338874188302428700867) (lf 1130507970409906202) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609034) (lf 891813893100847152) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375481)) (node (node (lf 6375596059) (lf 1035930175990972474) (lf 6375596059) (lf 6375596059)) (node (lf 14631395522) (lf 134703463465030) (lf 14631395522) (lf 14631395522)) (lf 2007253) (lf 9371783742546483036184)) (node (node (lf 12550758563) (lf 8043735291414593568844) (lf 12550758563) (lf 12550758563)) (node (lf 1745049) (lf 891813890416492552) (lf 1745049) (lf 1745049)) (lf 9445881521099733975230) (lf 1008916274136809512))) (node (node (node (lf 13221568645) (lf 109963645616186) (lf 13221568645) (lf 13221568645)) (node (lf 34638576115739) (lf 1130493675819008012) (lf 34638576115739) (lf 34638576115739)) (node (lf 107598678076773038304034852) (lf 7453376400973216923670) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3227975)) (node (node (lf 83572884127876) (lf 8412553067204515938358) (lf 83572884127876) (lf 83572884127876)) (node (lf 125908377215173) (lf 1130525563267301412) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676909) (lf 130854232637544) (lf 15906676909) (lf 15906676909)) (lf 3359103)) (node (node (lf 6644129827) (lf 1008918473160097856) (lf 6644129827) (lf 6644129827)) (node (lf 5302214727) (lf 1130534361105285182) (lf 5302214727) (lf 5302214727)) (lf 16577781943) (lf 9150566928849641881624)) (node (node (lf 97318390243469) (lf 1035940071595622476) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909905947) (lf 7231790286609372577804) (lf 52232909905947) (lf 52232909905947)) (lf 3383707) (lf 1035953265466703912))) (node (node (node (lf 109961364447364) (lf 17046683712) (lf 109961364447364) (lf 109961364447364)) (node (lf 12685107373) (lf 1130485979774369812) (lf 12685107373) (lf 12685107373)) (node (lf 131407143526599) (lf 828759099465662500) (lf 131407143526599) (lf 131407143526599)) (lf 3440987)) (node (node (lf 1677910025) (lf 9150593966940080570422) (lf 1677910025) (lf 1677910025)) (node (lf 12027736546106405347334) (lf 134701315325990) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 140753462198448) (lf 102258876825607)) (node (node (lf 1026915284114751620) (lf 125351439925312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 1130534361642156102) (lf 14295916739) (lf 14295916739)) (lf 2056411) (lf 94565113888808)) (node (node (lf 1564839) (lf 1117015860944126048) (lf 1564839) (lf 1564839)) (node (lf 6510321755) (lf 828753600296828940) (lf 6510321755) (lf 6510321755)) (lf 3211543) (lf 7379517379178834346028))) (node (node (node (lf 13691363460) (lf 136353133035596) (lf 13691363460) (lf 13691363460)) (node (lf 4362592305) (lf 134702523662358) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755017) (lf 891813892429758502) (lf 66527500755017) (lf 66527500755017)) (lf 3457383)) (node (node (lf 12483518610) (lf 7822320309438543102010) (lf 12483518610) (lf 12483518610)) (node (lf 13490495625) (lf 1103486374122078256) (lf 13490495625) (lf 13490495625)) (lf 2023651) (lf 10201071640)) (node (node (lf 26940786663433) (lf 8265096218100487585864) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728711) (lf 7453151213295266594824) (lf 1728711) (lf 1728711)) (lf 1941725) (lf 1026920777309929512)) (node (node (lf 12282388627) (lf 138003608412254) (lf 12282388627) (lf 12282388627)) (node (lf 1008927827197329612) (lf 828744804740546580) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3260711) (lf 7822338316140471222316)))) (node (node (node (node (lf 1597603) (lf 1116987273641803820) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925142) (lf 1130514566271811592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 747680008495218710) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 12013707411) (lf 15301689444) (lf 12013707411) (lf 12013707411)) (node (lf 55531042054213) (lf 1130525562596212762) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176132714901618730) (lf 891809490222497840) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473785)) (node (node (lf 532505) (lf 1144016568390074426) (lf 532505) (lf 532505)) (node (lf 59928551710733) (lf 16443179112) (lf 59928551710733) (lf 59928551710733)) (lf 8121147447) (lf 83569997774872)) (node (node (lf 26941055131661) (lf 954875278302806092) (lf 26941055131661) (lf 26941055131661)) (node (lf 2040009) (lf 855758702970912776) (lf 2040009) (lf 2040009)) (lf 17249067233) (lf 1144024264971190312))) (node (node (node (lf 11074183301) (lf 125356808634426) (lf 11074183301) (lf 11074183301)) (node (lf 11585104751532957909018) (lf 1103478675124649996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074083391570215076) (lf 909809595080851478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195211)) (node (node (lf 116558434312324) (lf 9371783759039157452854) (lf 116558434312324) (lf 116558434312324)) (node (lf 125907840311429) (lf 1130496976098770982) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438324303) (lf 8781541999571487998020) (lf 69826438324303) (lf 69826438324303)) (lf 3506559)) (node (node (lf 15235063971) (lf 1008922871206674496) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 1103503967650562116) (lf 7449731143) (lf 7449731143)) (lf 1693419988264583272) (lf 1008889886529028120)) (node (node (lf 8707709976289488486564) (lf 9150611997831264501844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584825608357357961242) (lf 666609717644263436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681) (lf 1144050653250650152))) (node (node (node (lf 109961364447364) (lf 123158724870216) (lf 109961364447364) (lf 109961364447364)) (node (lf 69823350956091) (lf 1130500273425743892) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805726941351) (lf 909828290805055524) (lf 135805726941351) (lf 135805726941351)) (lf 3277151)) (node (node (lf 10268893321) (lf 1116992771199942710) (lf 10268893321) (lf 10268893321)) (node (lf 126457260597442) (lf 1130500274902138922) (lf 126457260597442) (lf 126457260597442)) (lf 974899) (lf 774702701744554008)) (node (node (lf 1368103) (lf 1144040757645852736) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 1130534361910591562) (lf 14698569923) (lf 14698569923)) (lf 1711434936395595868) (lf 12482723880)) (node (node (lf 35737416605737) (lf 1144039658134257764) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321749) (lf 792710507210866700) (lf 6510321749) (lf 6510321749)) (lf 3195163) (lf 918828887084367916))) (node (node (node (lf 253969) (lf 125358553464916) (lf 253969) (lf 253969)) (node (lf 5033730115) (lf 1130514567211335702) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738601) (lf 1071957877524906022) (lf 66527500738601) (lf 66527500738601)) (lf 3457387)) (node (node (lf 119859250946194) (lf 9150485882748046737466) (lf 119859250946194) (lf 119859250946194)) (node (lf 58829979623499) (lf 1103490772168654896) (lf 58829979623499) (lf 58829979623499)) (lf 2056403) (lf 119856968712216)) (node (node (lf 57727649128485) (lf 9150539933640156676168) (lf 57727649128485) (lf 57727649128485)) (node (lf 1826967) (lf 6493992579054663139336) (lf 1826967) (lf 1826967)) (lf 2089087) (lf 1116994970222805032)) (node (node (lf 1499191) (lf 1130488177992351752) (lf 1499191) (lf 1499191)) (node (lf 69825364451359) (lf 828753600833699860) (lf 69825364451359) (lf 69825364451359)) (lf 3195179) (lf 918828889097732140))))))
set_option maxRecDepth 524288 in
private def p23904 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30e06180950122296269dc18d010634ec2ff4aa983ba362a51bcaa9146e28f2362c55715da340457545ab8092020c2e685ab0bea15642aa86c49b3704cc22981689b33012440e816708a62baa6cbc6950be9363604a8d56955306940cf8aa88b7b1a542de4d898aae287c6808a1c9a6f01240bb8d8894e334dc0eb8d97011a29c40868d8c9b2f01940e98abe9b1b075c5388d8d02ba36442ac855504ea07fc6ab4d95808e03126c9c49315a536462ab833b067e2b4c6808ace9aaf011c6ab4d8d811e02546c646198d7218626c7c44908a62d4a6c6ccd91519292e2ab8d0106260cac5254d618bfe35840f24d8b8ac6158426b4a37833a28da6c4c027009d361e56984531695171635385c48feb1fd40f24d1f9ade28e2672c557151a2a742298d0115351a36274855f19ca1a322c6cd1f0b1936162868d1f1a411d36525838d14a119ae21984e90e9a19aa6c1c067011a01241c68aef0ab2155408b80830b9a16ac13a85f503fe059a2d4c19b00ce01242e585cd0b5216ac31f85f502ca0044182831900de01ec51e4d818d4e17fa6accd590be9354e0248d7299f72b4c50f8d73011633ea2d8c33b067e2d2a2d7c63d010616c42e945a58be217e42d285af0b7218ec6a94d7f8b5635f62e680829af7020c2e485cd0b4a16ac2dc86371aa7354c0294d798d2a18da6bbc5f90cc218ea6bacd37163935ce09981649ae32c046b6c4531ad935be2ab86c69adb0a0416c4d6b8aae0cec19f8d69960634045804d679a022d3a6b2ca9b1a022a726b1c04f0002030a6b0c6a70c19357e0818a409ab7356c0414d5d8d2a17626adc5d91ab31a542e64d57810617342d585d9019118462d786109aab044c08b8a829aa700141694d5180c601945474d4f897a1f3a6a6ca8f022629ca6a5c6a50ba9351601880749a73011c69c47f3809e020c3f985b88bc71a142f1477b8ab215540c38781097a1dea276c5590aaa083413a415d82ba0734586415d89da05742b38563164707740e981be8d8b20740ff827489db13b46958aa31a8a05740d98af3164634dc54481130d890bde17b85f089db34ac5518d4502ba06dc586803b03ae2b6c0bb8a291646015407184ec9a93075c1104d478d4a17c26a2c15d039a35026a1c6a70bbd35062b3856303a6070a69fc6a50c6534f604185df1a771a9c2e54d39812a34be04185cd0b561764062415d82ba074c57981cd161a06740cf8abb14aa1f9601d80748eb7176c34285f68ea3030c02785d505ef1a942dc415d82ba0bdc0eb81cd15b62c340b8815515751d3635c868c8d8f0cac18946c58d8a023c04a8d2e8d8b011c2ac855504ea07fc0eb80c915b617740998163031316bc2fc415d8eae15643a681d315e6062417b87e50946107c36286c70aae1d442aa875b02ba096c13a81ff03ae073456d8b0d02c617d42d585cd1a7202340414d398a961b7c180858f092e1aec33dc6ad0cf534a62fc80830b5e1742405c5590aae202a0aecd2b1546044c6948a8882ab055400b815c9a6f15642aa820f04e934ae2ac855701f5207609981629017028c07f47f58106182c3f9c6a50b911fbe080810314da29543f6c03900e91b7e2ab833d0672198e5ab8d0116bd0bde17b8d2689db040453642f78ac613f427682f71452198c02c82f908750bde17b85630ac213f427a84ed087a10ec5b385490086083c106822715122b6c0a9817b00361b7c06a8a6d0eb30dcc05d46638ac613f42768035006e10fa2dbc51b0b160c5666b853c85ef158c2ab85550a9613f4276825b087a10ec18a82f705ea33ac3f687f50fe22d7c28d82ff0b161fa435b82bb068e16dc3f587ef0cc60f641fd841285ef010c17b8b6709fa13d41738b57101633ba18ac4fd09da158c21d8b6709ea0c543f9875908f62074405cd2b08cd0c562ab880b103e0acc154831485ef0bdc5144d35803234ce00f81529a6300dc17b4d2f99b22a8a696c58b1a3f1adc2db86a98d52157a18ac801062a0bfc5af4cd98ab2155c07f49f98a3633623f2c9f90aaa152c12d88190fca205c28d858b0d6e16dc34b8d1e9a5708345914d299a4e083c5914d1f8aaa347a3f2c39b0fc9349e2ac855504e9185e2ce84c70b2916d62da8616828305040a185089a3f347c40c4d2581960882691c51d08ee14f2690c51b1a3516ce34d85b30c5209e268fc51b0a81203609f80208fcb203409287e49a3b148c2c646138d72184a68dc54d0b19346628685408d231a44274464b8d3a192a68bc6470ca71ae43294d158ca61ae434b4d138a12006c00e842c8ccb104c34d869d0cc934462cd85489a1f005400e82c49a1b04f409d82529a170944684c1d304a5341e1c683870159341604f80b69a070a3c1874d01851e0c5a67fc7a1134211fc4cd4cfd816e006c0ac4cfb83ca17c4352860a84a715641294cf98a6a0b7a31cc63919ef1a142ed4cf58abe19bc34e86ae827f04f409f850899e715542ac891e99e3287c1dc8a2299d70a246754cef85d60a1c16f42f785ee0162676c2f700ad33ae194830e8c4f157c13c86ab0d5a189a674c3db0aa20bfc2528ce7877a157c3298ce58d721aa2671c50d0a7e10cc670c6990cdb1ab43364cdf87e615f266ec55107b60bfc1e14cdb87ae0efa66cc53f0b16335e34b8cd58d721ada669c0ab01f13346286851f0a81333e2a981ef04ba08f229ec50d0a79) (q (ReplayFast.packedGroup 6 0x2b4c5af81d3165a161c59e844916b92cf604185d10cc21a1c262460d96be13f427a85550ab2183259dcad316062b2e0bb85aa8c1b11bc6c3891a8343018c022855701de06843068d0103aa0c5c5a78aef05122d0401582e51ade294404281cf03b22c1c56a819f026605dc0c580530b7a1802306c1a101de018c0228b59039e07640ed81d5160e2b545988aef011604cc0bb811515962d3c59d83010c1a33ca59dc04501060a0c2e484430d4a33bc2dc8b411b662d8a565c337050611345b141a180c6045c0e781d903b606846fc8af9158e379c59a41a187620edc1dc811701de018c2ab81a11a020c4c1948347068a38445658b3b05d22d4a565c2e705ca2d12225c045067a35fc22545fd81160214520444b808a18dc2fa82d305ca2b2c57e813302ee0592222c3b9022e018c0228e0515be1b1455f8ae7010a009419e81771c1506860ea81d9039e01142a589f515da2c0c569808b026605dc2648b5d1bce2d2c6778b3d00560ba402985b90d4a17c42fe8d7302c6062c2258445040206826f3c08b067a11346f34e0b85ca382c0414e1385ca35ea708c5550ab224041fd88fa9c1f29340e187d9833e1f62706c00f05a1382e2e685bd00a538266b78a509c0f35bc52a4ddf966229141dc8dde9c0b2bbc51e83b91ade2bb2701ca89166e025411c80f29bbb37742d84e0194f229fc6f48df09b3b161c6ce47ef966e1fbc11c819b01e600340c54dff8aae15545728aef15e6161c20181251291174e2e980829bd70f7411c854b0aaa156424983b9077637a448f818f03220c1c4fb85831bd537f654183b914fd37ee362833b15e5198e2ab86629bf3155c5958b311a020ee45964df78d8a0ee457744058b0e10126fac3190625031602280d7018937ce0718dad9b5a2a8a6f8c493061537be0818a509bdb040c52a44ed89da2c726f5c137026a12b43464de98472003c00880f3060606426f3c18305ce35ee0228d7a8b5f16bc16b4de585a20b945a34dcb84f60a246e582d09b1b36345394de39a022d620d0c1a10d1916c62d88b57066e2d7a6f0c5c90105377e6b78b2c8fb309dc11c87d89bbb040c5254aaf81061fd42e486a50c163564572819d155d35962ab8339067a35926edc55706720cf45968dd99a022caa6b3cd6716b1375e13b89489bab040c5264a95820629124e6c5570aaa2b9457685870772272a2c0c45315290416249890b031a2734184830b047616040824d29840a080434642858926242a141cd2902c904162568283050a0414346468f8d5a1a3c2744dd38bf219842ee80c891ab155c2aa855911aa0974130890c9187155c2aa85591186252413288e89ba305dc585c17b1615373602281730052013a6e2c23904cd370e2de860e9b530dec5954da3820628f26cec49316b1358e04480829ab309dc0f44a9585ca0b4a3a8c045152a19842fc8163001a000c3a84a95808a17042ee8d628dbf0d0436f41679ab2059a46ac5570aaa156446a825f1165296602280d7018d231e46388ee8c0b198430241ad827606b252bc13b0385258e0e48abe8c7b189431e41b3807606cc3b8c13b02a51a6e2e580828c532b7c11c8af8835b15640d681988c37040c51c45c78b7a171a2eac23903151506032818a81c71dc44b18dc30186186c02680e30baa295c28d850d0a821a6c34e862910a609e42ac825f1081295e0c1817715b2083459a827710a523862868dc48e97097c13c461b8186258c02680e30baa089c45545d59016369c075420f8d5a186a071c0c30e0e202c06c80d71b4e295a061c9630ee2175454980e3018627fc0bb8a95151a08341088a9714de035c10740c381c6030c6d48a5881c71dc40618a590baa2a4c0718da313fd038e0718a948bab030c52c85d50e2b00cc07280548bab27fc3b885d50e96258c1088a948bab07342ea80d714dd17560618a5912c6140427a8a97041e039c06d821e841f15542ac87148187030c54980af146606dc54585d50396083c54a8771151a23840b980dd13fd175606181cd1525079e0bc8aa0818702bc519808d12c6083c54a80d103fe1dc407080e914de36744ff8047018605f40bb85d515162a34352803b041a04e43058a9702a609dc0cd81e6836f06dc3f2420f952a3734545820f13fe373e01a8054841f258c2aa8559108222b4429870704be035454b820f14dd1d2e546817b15411c563a5871504be1c7a6e6c9630ee215542ac8841115a214c54a825f152e083454681751541372e1728a988a7f14fc6e4c55f0d321ab43554d278d0a173a4b1cd27118e258a693cd271b8f34ac54b4dc58a3614fa538ca711585195635686549b8715544564dc19aba18026dfc1dd0976135a6dec69d0d3536ee2e880829b73143428d8541069e0f6434c83670c931ab432448c78ab2231c6dc8cf292c7156446388ee91c32a3454b850109ea15645378225040622ec463c555118e09741328962918f1554470825f118d36e613088ba8c1b064430085ff0d2a1a9c2fa860d1b6f207413081e89b6b2cb419d8b369b670ba401580529b6311c46714daf83de099411f46b78d721adc6904dad951e124c54e4cf199e227fa6d5c0f107fe2a7a6d4c03300a9369e04e8cd89b4b04e40a94da383062a82519cda3145a04045194da3820e040c52c4da183b62aa26cfc20f019d3676086810b14dd33ee2378d0119f5) (ReplayFast.packedGroup 6 0x17d42e586a70bbe1724352860b0b7201c455f8ae502ee014c000800301e6058c12e81e88cc72be42ec8b0c8133072c04c45d98aae15542ac82390b0e24322e8cda916610a162ab8559169e2bbc5b28d0104720a145ac42d780e2018c5b28aef05ae2d64183c2811be1059e08a8117166102660e68098820b059c041409980e2155c04c810509a236d42c28dd8820b02640388063008a0414598810b09a216140418b2b0b9a0e3434a8a790bb20c1a082c09913e62b1c0388063008a155c2a585550ab2045c26884450106172c35385ff0c7e16145958d01165a07245728133020916162228ac70aae13f427a8559059e114c23789c91212072457281eb030e202204cc071013216042ab84d10dbe2d9419f833b1bc627aa04cc58100e2155c2aa855909a2026456a8adb0b0e243411c896281330454031804509a2020c2e786850cbe01c42ab85550ab202641678d010ba2161411c890b1b3a24322c2c585022a01c420245d1822a018c02280830b961a9c31f85ff0bbe01c42e88663047204cc6f4830503160c64037819b00f6295204cc0710aae13f427a85550ab211bc4f5809908a624244e582390b0e16160e48aee8133172c35385ff0bbe045403880630fde174204bcde9121624340798305091a12542c283e90132025c3464ab78c6a29c6353863e93ef383407949eb8aae15542ac8b4f16ae161c486823903922baa4f3c0450106172435285b900a6000c1414307812a03120d3c557062d04d62ef85ff0c7e04d20c7c045088637441414137822a018c0d3413584720454031854b0aaa15641dd83b31bd2124c1838191031e247c18c84ad026204dc09a819b0b0601bc34689e713d600ec03e478182ee35623becd6f1b4517f61bd8ace84d30a0402280830b9a1a5431b82688b57018c08a80450106173434a863715da2afc2fe8aeb071a16aa2fec0451ad901c62c080708ba30724579444f866e113a2d5c1a714e516062ab855509db1054207444f83aa2bb20d3c0950343080c6ab40718aae068403881a71a022d3c2d584ed05ae2cc42278d751aa9113e5b2844f067e018c0228133039a114c2c0828285af13b4031811505ad13b60428e0885af2d942ab8d01169e0cfc02280830b921a942e182d7160e35bc2238a5085af155c68084ed16ca2d3c19f80450106173434a863703962d945a7833f008a2b5422982d68b5706840388b650aae069c6808b4f067e018c57781d115aa114c2e881d3166204542d545d180e22bbc04581c9160d16ae0e88ad509da155c6808b4f039235ec2c0c177160d13b62ab8d01169e0b946758b40834f02240d3445195aa2d9427e84f50ab22d3c237844b88a6245a0d3c1a100e22d945ac833b034e2cc40e98aef0926112c227c4ed15a9112e03881d315de018c07685550ab2073458381770f7a16ac6d5877c834f06840388b650676018c02281150106172c35385df0bfe18fc0d381d11bd62bba0d3c1a100e22d9419d8063022a011404185cb0d4e17fc56a81a715de124c11c81330321069e0388ad503422d9419d8063022a01141d983bb03922c1c0bb81a6876f1a5431b8d6c84d3114c16c41a78106173434a85f513ee152c2ac87f503360664096813b0506058c55b8451089e08040d3868c80e3022403881a104d20edc22586df022e018c02285570106172435285c30b02075c57c84471bbd16060e583b68897045c0318239039617f42ab8317003e072c36f80450106112c2e785d10b0e1a1433086210d0e09ac26281ff088605ba225c6df008a020c2e486a50b862c342ab8e07088f067c6fa8490876f01c413481a1088e0edc0428ddf039a17f21dbc1a104d201c422384450aae0c5c144827b1a021b7c08b8063008a020c2e686950c6e16040e683b70896114c51b4581834211140228df9158e160459344478aae0c5c144827b09ea340427e846f0dbe045c03180450aaa156411c8447010602145258e070b0e246c2298d1e888f13d427e846f022e15542ac85cf0d0a1884538858704d6246c3c08161159e111c56c4a718b9a1a5431b86df008a37945ab4a3794e22b121dbcb2b159e2b2c580407180e20edc0e881d715c90ede0d08071088a09a436f811700c6155c1db81d303920c5c6fc8ac715f20a24229808b02ee384c593444582ba2cda1dbc07115ca09a42ab81cd062e0a24222407184d2068436f811700c601142b385570ac60c4c18b8319003e006413d8289076e07440e58df715ce2b7c01582e50116381404180690b92070c35285c30c5e01c41528a37085e055a1dbc269076e072459d85fd9ade17f259dc1a109ea155c1348d01062e0a2400e86df022e018c076804509fe020c2e485cf0d4a1a142dc862113ea161c6b780ef04d607fc1c780cf01b628ca4fac04515b62d5c5868b4702ee00ac1728052876f06841db8af28923009403843b78b0e068427a855704d2340427e846f0aaa15646fb8abf08a603bc48d42698772068436f811700c62d145768269165a075c0e68089167509a61dc8b4515da06845af86df022e018c02282390b0e0edc0e58b030116020c2e786850c4209dc13443b783420ee45af8b4515da1b7c08b8063008a358c1d8c3b915a615542c385590472247c248848713ea0ec41db81170a96173c34286211a5209aa5a2c1a10dbe018c08b804507720724581808b03a2))) (q (ReplayFast.packedGroup 6 0x134469582cf0b6200040228aa3151a2a742238453050206b416c8a8b0c7604bc0b986610bf20592223c0011be510160328d56860b124c539412d95e6114c55f4099889a2a8204bcd3f0b7101ee08c811d1506202c54f400181120002038cac7088a155c27e84f508de2cac22989c8800301c404c800100f6025c0ae81d701260cfc6c881d31bf605dc096409783b601ee000809900e2155c2ac807b012e024c2008001012e155c6da84451a020cfc6ee409780020c1404b8ddb0ba1025e04b807b00e2155c2ac840184720c2613b88e8860b025c03d8001066e0c145968d6f15290c16000833d066e026403882390b0206142b385570ac615645ac8d6f038629440cf87da812f076404c8af9000201c428084f5012e2c0451b8339160e0e3411282d6812f000404c833d0b022c1a03dc001013201c42ab850109ea01ec36f8093012e0cfc19d8dfb03a2063c6ee8d01071a0894596828584ee230a0c7c5571acd025e2ab844515e6074456d817704ee1e12049cd6b161901ee00081d500f61b1419c858115dd01ee3be844e800302640388097000201ec0ae81d7012627dc096c045009a155c27e84f50aaa15643bc87ad0f5612f40c3849319f61ea2049c00100f6075c0ae809700e2018c07680450aae13f427a855503a62afc0bb87ad0f5612f43d4846f059e1b146c18d4d010616a43fa407b83b6000604b807100c601142ab810b0002074404185cb0d4e177c2ff863f025a063c2008093088a2cac6808b2d092637c41848011063206340cd819f00f62912049c10b00c6155c2ac8239121603cc0068093012a062c0cd819f033a292c1828e010bb2124c142838d169510060c7812d0216018c02280970106172c353863f0b921a942e180710aae10042228307165a35bc2238a448803063c096810b00c6011404b80830b9a1a5431b85cb0d4e17fc2ef80710aae15542ac823912162434079800f001a024c0c5819b033e067418284bd05b10c165368a55157600fc03a418f80020744571800103a22b940858071031e0b5e46a88c2831f074403181ff04223632096c1d90003042c04b807100c601142ab818f010617242e585cd0d4a1a9c34a85b90c16177c2ff863f0bea0b5c096800116562b1c2228d0102ee2cb46b98df1088609fc6778b26800301c408580630aae156411c890b01e600340c5819f149600046c98ada8003042c0318071047203cc000808f0ab2155c2aa890d008a05dc40e8d73009e07fc40480d1019e380a096c2d70216018c02280830b9e1a1432f85cb0d4e18fc2e486a50b72025c0388557025a2cac5638ae51a0205dc596840519de2c9c015827f00a60c14170831906960dec2088401166110162ac84430cc504b616b810b00c601140c780830b9e1a1432f8071025a2b6c2fe8404825b0b5c0858063008a063c04185c90d4a182c04b80710aae15540bb85ab025a1fbc3d688098aae156425e890b04be07a23f7c9f316ad16ae16b818f012e01c42ab855515e61b1417e85ab050a078e2c38dd6825b020c2e486a50c161564082828303fe04b446a81990336078a16bc10b00c601140c780830b9a1a542fa85cb0d4e17fc2ef85c90d4a16e404b82cf05ae1fbc11c8ac7088a05dc2298d728fdf13d427e846f013201c403185570aaa1564485890d01e624240068093097a062c53689f50336067c020878180ea295216bc18f0216025c03180450ab20b5c5638ae5088a05dc2298663850618a6096819903361fd216bc071031e042c03180450106173c342865f05ae2b6c2c08405880a2b5216bc071031e13d427e82cf08de042c03180450106173434a85f50b921a9430580970ab205dc16b87f503d2066c46a819903fe04b40b142d7859e155c2aa855915e63664229890904ca272a0c7c10b012e0264031804505ae18a404185c90d4a16e43318b2b158e05dc099818f19de2c9c6d98b348cc7018c02280830b961a9c2ff85df012e01c42ab85550ab208e448680f3001a062c0cd819f033a198c3acc0450106173434a85f50b921a9430581771b6d18a631481d515c918a6085809700c6011404185c90d4a182c0ea8781157d0b5e16b809700e2018c02280830b961a9c2ef85ff0c522b1c11c80f3001a062c0cd819f033a198e51c87e5154918a62e686950bea1724352860b008a05dc40e8d7303fe11340f488d516690b5e04b81d515ca04543f782e715e1025e04c80710aae025c16b8b0d03ae2b0c3148a3703a62b7c2498b0b0f5518a60eb8ac3161a159c2ab84fd09ea158c2ac82cf08a611bc4e489090c5206142498187160620246b781c28c53074c56f42d783b6025e04c8063008a2be408a80970106173c342865f05ae2c0457c8b0d022a01c41bd8405160d0b5e04c8af9022a018c02280970106172c353863f00e2155c2aa862903a22b7c33184ed05ad18a62c089ea812f026457c811513de01c403180450aae152c2aa85590106172c35385df0bfe18fc3ac8b01146e07541bd8adf0c52025c583475981322be408a807100c6075456f862912c603cc172808f0126025457e8a5f14ea036c0208758946f155c6b449f782ee28da4f9c383026e2a224f5c2cf09ea13f423785570aaa2be45618b0d160e161c22989ca92c7018c02280990106173434a86370b961a9c2ef818500e218a44fb47ef80c6011404185cd0d2a) (q (ReplayFast.packedGroup 6 0x37b402486dd0b0e2b52093cded067601ec6f740938002155c2aa8a0d1586024c586804900f62c1c0938071806201c2093c049022a018c52080870106173434a8637026e29d41c68d7080f7045403185570a0213d42aa83b90b0e01ec16b8949044a037439c8129024e100c0418d270cbd01ae0ea806a82570bc402c406b804601ac57682390002287c58185570aaa09dc0958031025a01c6038840e825b155c2ac88e90aaa23cc0008a1f16b20fec03888ea82572bb458185670ac61564707406b8046045403180010aae15542ac806b140e2afc561823904ee023436b88ef11d20bfc18083b911ce020c56a85c9081e1a9420883430bda04ac080810301a2296c51c803900ad01ae2c0806a81e30e3411240e38b9e020a035c04900460454031855901c603c401881670472062c09a83b904ee023447783010106173c34286211b8a01ac0968b1c826b00c428084f50269062e018850109ea2c1c1dc813580f604d416b4167806201a428084f515be38140aec28500f604d6112812d81ba0152078c5670ac615640e18da30472357c07883b90fb22942078c5570ab20c22071c0010aae15645048a0d19e2100203dc50109ea087416b4071873a0e6402b405f8002040c4fd4023839213f427a85590046073c18281150226059c5968ac715ca111453c838d092611bc595807108a603c448b40239aa2017c268830500f6038c0118001142a0bc402c8033006228ca011c50109ea08942aa85590472008c5698a7f16be01240998095040622fc45d84bd1ba605a2011c50109ea089411c80230ab204d411c8559040609a4463406b877237f41018ad4804708e42ab85590daa22cc45d830104d2124c181809515b604cc09b80c90bb61a142d686030026062c011806b03361e02071c07b09a20c1427a84fd0ab211bc07182051659038e27a84d109fa11bc03d83050a02017c11285590472038c5698a7f16be361c10188b881c701ec26883050a0213d402f82250472038c27a84fd08de1564096813595b6124c463412d8ab2080c53e8a8904d2112a071c4f509fa11bc2ac88bb1172124c56d80e316ad01ee26883050a0213d402f8225000228245728aed157e29cc5798203067601ec09b82f1010e28f404cc03100b101ee57989ed0aae13f427a854b0aaa1564575846f025a22e446988dd11b608dc1dd83b30b06123c242868c80bf01ec268830502ba026409a82f100be2a5209ac38d059e0c146a881ad026a2b4c0c780490dbe17641d882f10106017c0438a4c826b08e41c685570ab20cec24986d912160ee409a86a70b96020c0438a5105e2017a0d6c2f100be37b20aec4f509fa11bc2ac815d165a2b1c59584450b0a114c24981ac82bb08e40ae8b5f0c1a161c1bf8b5882bb0dfc11c85550ab20574249891f0b0e11420aec4f509fa11bc5ab8b6507720572182cdad018508165638b2b088a114c2498071035b03bc48b415d8aae156411c85d912122b6c071c44d16cd0266000855709fa13d42ac8a07142a287c51482390926242c678838d08de112c50e407b95da1344579833b157e01240008a09151e35442ab84fd09ea155403d8083010e28f4018805f05e2119c6c789cd15de103c1a1807680bf00c402f407b95e60cec55f80490b9a1a5431b807b071a2bac140812d05b101ee2e786850cbe2bcc19d8aef077237fa02fc0df00bd000603d81d71a5601ec000809903a62a3a04cc09900022a4c54681770aae06b468082fd00f6038c27e84f5040a05742378ce50ef61d546b78d40840b076c03d41ad9a5601ec0e9807b03b6111a04cc1cd00f700046e381ad00f602640e881d9021e155c68080010ab20d442ab8559040a00040228a931aa22a8c045833f0106173434a86371b96069a04cc10f035a155c03d8d0105fa00042ac8099146e2a6c567808b101603fc0bb809d075d02660d6807b0aae156404c820581fe080600e83168133026417e8001008a2a8c5498a8d19ca0cfc0458177034e0a2454c82e513ce169400481648133155c6808001008a07540d3801d0512336454c8a9315362a34547802b05ca022c0bb80530b721a942f880991ae501ee1008305040206b41028d2b00022a8c2238a93153a2a6c546806706760ed408c807b071a29ba1dac1770116000402285590106173434a85f5070629bc101862902c508161008205060b0744695844684d30c145444205835a080469582cf0b6200045518a9d151a043c03380011526022c134420183b208140d68d2b04010ebe53e844f14cd08060008a9d15362a341bd800103aa2a3c09980e3091a12540338a9302ee022c4f480450aae152c2aa855900f62a7c6b2828301061d642e686950bea1fd440e81870a4a080448683b5075e1a32102cd2b0409113e10180d50ea108160008a9d03b206b40008a930aae15542768001151a019c03d8a9f1bce2a820d6c00101c6155c2ac84d1035a2a5c22280ff003a08142498317165908160d681c915c906b60e580010aae15640d682051a020d4618b8a9b003a03fa102c4d11a56072422341ad89a200040228557035a0bf418983170632007413d828919b22a645518a8d19ca00ac172833f05b218cc31a863b0d4a1a9c330862f0b4e17e415282a30392000407184a3083e27a4022854b1aa22a3c0998d731b36004c0bd8173040a08041a8866a835b) (ReplayFast.packedGroup 6 0xb7a05dc03f0175130e24984c28f5b011c69747ab808600823d4c131034615023c2c4290a6e1422063c10d1ab6031a3c0c07703851df620e84328d7f152435f477b87e215f23bcc52d0eb3168412a40bf813a03da05cc0bf002a02e23aac28f05bd0b36257857c85870b0c00c82cc8ea316842be474d85120b1239cc4e908051a1625186848dbf1924336843109c60d9236ec35504d11b6e12f82408db30aec134449b8d52111424d46d781961b5629c838e8d8b14e410f46b987a6114424e428b8a060ecc178804305160b1235ac2bb05091ace29c80cb043d1ac612d82508d5f109417846ad884e0082355c3fb07811a9e32583668d4b146c68c469d9b7a0d9c26e8d188d2b109c21280208d27137c68c469186aa0c0a346c35906851a2e12b857c8ce30f643384689848a15f2343c53106a11a1603380650ced1a066de867c8cff372468c46799b7a346233bc41f093919c61a783c2876314c41d8463b809218ec6bc81891afa00240b2466f80ce0cec2c9466b802a054a334c3ef0609199e01e80768cc700fc0ac466185a6025c029427784ee099a32fc51502b1196e015808b03060ba4029464f806201da322c3590605190e05180f68c7f12e419a43c7878e334a31bc531075d18d61bc83028c670d641f58407060518c607b80fb01560c0a2f4c19d0bd1017617d805c8c5f115c22e85088c5b10b4284462b8bce0b12314cdc1032118961a783bc85ef04bc6e682f702c5188e06e8dce8c431354269857c8c3b0fd42be461b84fa0b4230bc043058918562f382c88c1b112426041bb837606e42be4609850e0b12301c5930ba616e431e8053000a0b421e7c581079d08ee11d868c8bff04fc0ad45fd80a617e617b83cc8beb144c11645f183b60dd22f7c44d04fa0b4a0e0c53106e906f60e08579037917b600d815a80f30cbc03c45eb850e0b222f4c1311ac206322f3c28d051614222cac59f0a62102c1ba414d829a165430045df8806152420945db8bee33dc06445d98a7208922eac5390439088e6ae80c88437086c27d82228ba335dc16945cf812a0322141c0490505041602481048b1b15342c645a5809616922e6c0650ba90c1e03383068b9715346c245c98a9a27e22e1c03f19f912462ac8d0a818b0434062406180c212422dbc5531b5d16c62a685b68b5b153468e4053808a014a027c045009d01460228050893f153c24f449b8a9e126a24ec54f093912662a78498892f153c24b43c18aa20f021dec551077910d6287843482c701240b1418d80ca0632079c06301e50b5602582d485a7012c16942d180960b4216cc04b05b105a6024816882cb01240b240c9808e0322063c047018d0dae288836a86d314441b443678a220d9a0c8c06503210c2e033830a8b1315342c4423d8aa608f21e1c55107850efe2a883be8b57154466d42438aa6090a120c553048108fe2a9823e8a8714342a143658a220d922c5c54d0b15163e2a6858e886f143c21b44318a1e10c2219c50f086516a634e86908b4f1a7430a45998d3a19ba200c6ad0801165e35685e68b2b1a542f745938d4a37822c2c6a50d01160e316862a8b0318b430e455f8c5a18222a5c62d0bd51526334866689db19a432d44e98cd2193a24ac6690c89123e33485e888a31a2c33f444f8d1619da225c68b0c85111e3458670888b1ae433c44418c4a1a2221fc6610d0d004e3538012887b1a9c318443b8d6a157a201c6b30abd1006355855e87a71ac42af43d18d5e157a1e7c69309d1004e2d38012822b08e408a8266879b012440e43cb806201521ddc5550c2d0ede2898d10876b00fc68243b38a2a10f21d8c5550b310ebe2aa859484a3156412843758aaa164a1a8c5550b2d0d0e2ab83cc8613155c1e743058aae0f42181c55707950bc628a843a85af145422042858a2a10fa134c51706e909562898548849f156412a42378ab2093a102c55707a5020e17e808283cf00046c441e38002287a0d6c0011431063e0008a0c8317000450441678002281a0aec001140504de00089fc826b00044ff412d8002289a095c59f0af9049e25a857c81e3022c69b40c3897206fa049c6610c45020e0e680239a56008a03dc0011421008e011807b03b2362a03dc1cb0045017e17d80588047017c54e80231526020c54b8a8d0186140427a807b066e0c0454d80f1050901ee033808d021e012403d40838046017c54b8a8d1526023454e8067021e012454f8d6500f7020c2e486a50c16079c6ac406b806e33b202fc05f00462cb46c58ac70b0201aa038c03500b101ae085806316620ce40ea8001142a2be404680490106173434a85f515ca2cd40bc8d73155e113401a812b1655017e011806b0002155c2aa805f143e2c0c13b807b16b201c46ea407b96be155c2aa85590b0e252407788f280bf008c035809300be01ec00085570aaa049c0388a06824f155c2aa812700e20454031808d00920cec04185cd0d2a18dc000813713fa0e346b68a1c824f00042ab855500e228a203dc3f9011a186c08a80630092040c52a833b026e020c51885cd076e1d3202fc06b0aae017c0938277025a2b6c6c88ad507721b6c03d412d806204b408a8063011a012419d80830b9a1a5431b807b02560cec0248d6d169d04b6018850109ea2d941dc815c824f00042ab8555145233c40f18a2280bf155402f8277024e)))) (q (q (ReplayFast.packedGroup 6 0x3bc32e85810db62a8a272c51115361aa432986591602139441f80ef111519664208b931119127e2888a9b0b3a27dc5a28b01107e2284445889d01de0d3c210851d0ce2195c32c865d0b5211442c081ef093e090441584bb15bd2d16420889f1156223445280ef08e214745a24b9381de19c25bfc5a116f707245934b738566272a5b7c0a301f12db6130882e96cf0e8c05c4b658a521192303c3a30526007428985590a560e3c30381f3019d2d8e21086b8877b0d3c1de4b5f804207ec5aec35d0a112d66580886096af0d7406686d496a7140c06680ac969f03341ae80ac94b70fec52d4b4b8946252a3a8c5130ea12d1e00c8158968b19c468a853c968316741a884eb0af92cf6427812511252cee4298b07824a225a0d7c3ef035e1a3235bc6b71a311b0615f868182a20a120d7c347035d06c62868511110906be07681af0362064c17e818515f2213444b883d030a16742d0889b1132097c28d82410b021b042c584bd112a108c19482f0836306bc1f785570326190c34085150afa06c41948345160e0a12340c2fd030a2be2063c047018d06be0d781930c862cec34046b98a9e1ae259dc32907de0d141788b0789ee2c1a340c185068a16742d082fd0d012cde2a684010d322382272c43b07a6160422884e4966b146c6714b318d3214f238dc1210e352cb6092884e965721fc4418afd8a1e2c02489c125109106be0c9832906560fbc2ab8185068a06bc27584f70afa06c4142891292af24ac4ab895911da256c4aa88c508ee2bf2489c2fd0a5614c4340c1250d0106be3218557035e14542be81b1160e0a120d7cb1d0c8606bc2ab857d09de07444e6891309a2119a340c845109e2154551847d0d0106be0d78b2783aa135a58ec01501ed2c3629383509617027405e4b0788462732489c1c702760562487c90f097a244a57cc89315362be444b4b0390fe220c54d8af98a1e2be2580c54f15f3128c57c4afd897a172257cc41f0d712bce2a68af18a3619fa577cdc90a85139624e84e5083e090c41f46db90821b6c4564aa390a62a76251884e9537154c2a788408937153c24d4a8f8a9a153c456468190aa214c427885711c2107c340849c864f0fa419347d987021f624fcc47113f1202e024880a886b128c21a43b9822e0ee24f5c4a313d527ce28b89f28d570f5c3554a8d811a3562183c337060d16b613085ac80c3021403046d180c6155c0338a9d1a022a6c0328a8f03a22a340ea8aa309fa13d436849f78b3a27da576c28904d12bae00c831095cf114c2d246d188a611bc3684ae587a60c8e225832295c707cc10e4adf84b623ba23ac475029612ac3be4adb803600540ac4ad9827205ba56ac6811a311986282846a8b4b19842d245918b22103a569c13302d12b3e206868c8b3f167c1a84acb807e02f221ac2a108692b1e5b7810716f10f2e150829f0f21037e06f83ca958b0d541a14ac38a12179c55fc42b00410c5628d83150b112aee1e4840e956f006405b4aaf8a6a1192552c4a9086127e628e841d13f214f2550c45302c92a7e1fa826895330d341b24a9787b20d3c1b24a958b12335c68c4171825e05c22d9c5b30a852a4e1e480f8951713c4275838e8833041c5b64417882e1062544c15305092a0e0838bda94ff041c5ea4a7d8b3a15f253cc10d012302446ca4a7585d22ce220cc4190af929ce194826894df0fd41a9826894db14d41c74a67830e333a52fc13305050bde0b982f694b71adc470417182e20a0a52ac1a703c7020c0f148eb87b223aa528c41f094610ca526c4230765287650e8b8a88db1074218446988da13dc2344a4b9912067c64b42cd8a2a0b3236cc35307ea1b62522c51b0b1129060738373075528f612f8d209473044c69c46618022000c3304a378b42245a519c4af05e128c6152843d0b7528a61eb858c944f370c0f24a2381a62dea50fc0d701b22fda2edc5db02d128760b88b92943305e45bf4a15980a2dcc0bd8bfc876f149c1db4a1180220b62506c42308d509de08782768b4b16940b24a0984ae0942018c03100ad23be29983ae87730ee407945cf8226173a303c35b052a14220f0c119019106360338493026606340b288ef0bf506360f0818d0c0e23be22084c083c3078447784c0940f0b0401f8284940714244ffc295062127f61e98451092d27ee38180b110fd27e634c866d086127de263852f06e927d628e853c93e70d4c4f7c5390a1127b6019805a93d70a7c4f4c41f0861279e0658539074227361ac83030eaa0e3a4e5c42305e11d361d982f100861d32193c4ad00de0f4c2258326877b0f5c1fd83bc93930aa415c8020835712ac0a581df0355258e5c38c7505ca31da4a4c42305b611aa48bc52b04a90eee29783ba921b096c1d7490b89d20d92484cbfb02062eca479c33b167923be21f8dba8b93143413285c88d3b0f7c286840307a213a434e48eb869e0d9a474cbf102062e9a473c2ff0939236e012804e91ab0f4c223843091a7108c28448c78aa610022dac5b50d45230e1fd83be8f4f0d6418246a78d4e0f4239cc73906c91e863d387a1053a1e4a45fc145028e142245dc0651b750c2e19b828105b22adc18548b986760a0422982d891670c4418b881d87de1a32405c11d1af9202601a80568d6f1adc34b47ef99c214f221ac41f08691f6e6e48cd08fb30dec148837508ae) (q (ReplayFast.packedGroup 6 0x2a3c1f385110b4616846a8882315461f6c42a4d5187ce14446a884a307a236f46b18d1e9ad3049441482611135358e0928cd11051357e54783e71ac6357c6b4884e9a0b341442b4d69894614441e88599068a35a442284810ec1359e23e89ea9abf0bf46af8d6709460f9c2888af907a216646a78537068e347c12a82271adb04946b5c11f0e0135a61a28511168a27ac6b4814b0ec535a61a287c49a9f353c6b484bd068a218c4f584810edd35a645484750ee9353e6a787d49acf0f9c09283471136359c23e834510bd359e2518511166d357e1f3851105fa228c3e684a707a6114467d889d0a6e357c4508255044e359608f87029abf14ec6af4d63951e16841f3851105fa357c580856f03e606146b0c26d046d357e1f38d518a22228c45087cd0a36129c33f49fd8a4e0dd2190c4bb13f90536124814d0b3a26641908ce113ee0bf43e4886b110621fc4408827094e0fa42a7850f1ab635444424d5b8a4a143c238853e8643053412489f705fa0c84320c3e710ea1f443ff889f114a0a84037841d064a19042cc8aa508e211cc455839f10c90c862ce8ce113ee08d417e806d13420f9c28889f70b3a35541908d598a9e2274450842107a6149c22883750976125a6aac87710e235462938b9306e901b64d0854f07ce144420086991a9a01b4668882a9a9b21cc4fa887093f31f343e389f90f9d05360a6881587ce20520a6c14d110609244cc814d04920bf44d0854f0f9221ac43f806f0a1e2b926a0c50d0cfd34e615084a50a22100c1e88b01092a166419281a308690536124814d05fa2a3c4cc899a9a3b0f4c2288cfa8643144419049a1894626820a6c2491332053267fcd1f10a9126e00f8019093533ee21084bd092d26ce09287ca8f53129c25287c686430a842a783c4829b05341248d1d0a9e336417e89b31a3a153c288840315f2125425d87a905420c823d4c87910ee33ec2d08d3880db14440368b00829b09240a642798a2221e467d8af9097611920a6c2fd19b209e468e854f046a26cc67f806d8542107c2a7851108060f4424a8599064a10d4552806f00da04c43d4847f029933fe2a78d1d13660bf466c851110f2211c67d8af9097633fc69cc4691a6f072c26b4cff8b462a26092886e9367144417e88710f9a01bc572481587d221aa3ffc815095612a43ff4815902a12b44d949a1894e12943fd499b8a22266a13cca8f0a2209e44cdc7d1113e21d425682a100de100c24a832493332bac188801f09370a541448a8884f3144424d424984920f8c4cc8279068e21f24ccc3e7049109e612483d504ae15645818278926b0f9c1f183e9133109e62ac825704920f543a8899b07ce268449a855904ae0f543a883e307d226644d18b2b09e6145411b825b19fe1a8c2c1827903ba34424cdc24905fa06142ac825707aa1d441f38d2f133626861f489a0926b0fa449a4d2f87d2267a4cdc55904ae0f543a883e307d226644d18b2b0a2a266c33b867d1b7a33fe67f88e08493095c0d782491a2934a6424812510f9349e6df862683831a6433d84970976070268fc125113127d623889f49a3b129425188709a2b07ac18881c3003201da688c1bf0386342e01d80769a0b12f442849b5894a128c4da4cfd829201a40e24cfb90e221cc679c4bd15f1092612481af19a533c649d8125135d33b621182f119cb0a241884cd389ca0c425f8c86f16b304944234b2b8b460fac32c4a0386c203d41a143c5880612541904249830a06bc12b82fd16b209241e249f9854227e21e2c9f716562fc42888cd315fa21d445282a1095227e2124c59d0ab2144c2938b0d0ea209241e28a0299c309bc299835099a721c444f8b631139301649c812513592d8e2528b6296b306140d782570ab20bf45478b2b0a22334c3a883eb073e2d641d18c0499b702c437b4c0596562cec2888c051602100c43889fb09d20a6c1b54cd385fa06bc0c28bf1165614445478cd90936227c45688750a3612a433f449b8936334c58084bb08361084557889c96db2db4456449b980a126a66cc28f0621334e35c8c05894a2bf44384b5996b221925f8c8a115fa22aa5eac0ed0781172e43d887f1092209c43e88851106221c1fd84a304c2172a5c9c4bb15f12dfe12b855916fd2c760f58b1d029e06fa5bfc32b0c42070a0d7c1af04ae07ac19581c2968b153c20f84a3168333d42194b2d90ae2a8c59b8854963b07ac010807303852c0e1388b4095f3153c20f84a313f92b7e36681250d911ede211868b8a6a142232cc5590d1508060d786b50cb206bc3db820092af155456f4201868e08023dbc395035d127e24184770f6d080635a81930726127c10081d503a22be468083f5030a0bf41a9839715da05140a3865d16f615844f98b3b15fa255c39dc1250e752bb601080b715d92be600c831695bf14c4284473b823e1cea539c397016d19e628d86789083143428788a08d6b0d541fa83430d6a027453946b586aa0fd41a18193163a0c34010813b028e1ad40c282fd068e21024e8c959024a2742420caf916762bf459646878b3a1a1a41fc59b161919de25186768db7148c130858a8cbb14d4237449f83aa074c1d841af832606bc24f8659862e139614a828905e1127e0c282fd160614445bf84e5093e1964580883f1116228c07786710cba1604120825f109d1966420888d0cb2) (ReplayFast.packedGroup 6 0x7cc6b047cf87d20f8c4d7476587c60fa449b46b187c60fa44d846ab80da145c2598b2b0c0e1ac4427825709660bf435546b18a2e12cc595860704ae0bf409288930d572bf40c28d148c0f0f8c1f4886e89370fb41aa8043007e09a211acb6d10ad06be1fd86570d7a1aac69080ed0d6101b611a806d11050536257849a80db01b44e284b1035e053430341af938a12c40d785a10a26209432c4607846a06bc036887b07ba21fc2878d0105fa0c5c14a860717262d92303c235035e1684036887b07ba21fc251850f0a760bf444086070eca27e2303c50f05fa33cc44345cb937a0f6c4ce44ed95aa33ea23ac1f3049d070625187ef13d106be03683c5046a221403682fd035e16744fb888103822b9443f41c18842128c0e089f4835f01b411a887b10fa0f5c23a84af062606bc0a64475846a21f4036887b110e0fec442851b07ae06c42a782fd10fe128c2c68b010b96100c12d818503e613b45ea824e846b01b411a8ae500da3404303806d078a01b411a89f70b3a338423a89c50f9e225c417489f89561002417c88d113e1f4445588a5105e15442558d5a95cb2b943e7831288eb01b41e284749217242c3394ae5895e053223ac475095e08d403689c50f9e053223ac06d1a0211d4303c607062d27e613883b08f9f12c42ac8257104a2c0a23ac06d046a271423a89f90b3a33844fb87ce93f312c40d749c580da0c4a4cdccf513d108d6036823509620c4a44bc3d907be2712435c29f06c920961ea81ae8f9b010c1644589897a14842c44641869e1ce2250c14b19c511d61ec83df111108d60368475029a08d21e2c347062508d611a806d08ea0f9c28882fd111a2a3c456889f0fa20f1425586a90ca60ef41a3889688eb01b41f381af062509e64e38125128d092e058870a846b0f9c0368279062606bc2a783e70a22340417e823507a21aa42cc864b0ca605341258af909760d1c1a28317052a353c5b28d1f19b509e62a783e70a2201b413c84a306260f442cc8d6708ea0d144224475824a0d141a3885e864713ec28284648527049444442798a9e0f9c288806d05fa0c4c0d7823507a21aa43258653029a092e1f3888b11460d3c1de8893073a27ec1b342359546053624d831680db0534250856b0ae215dc25784b100da092c6708235110627dc2a7886b10fe2204413888507d2356a125c14d096612c403687c9151e21ac1f4806f095e21fc28784b110d61284191406d829a12c425784b305fa09e44fb806d0c8108d62ac8527161a0c444ff82930686092c284406d829a09e417e83e70a9e15ac4fb8511096212bc25984a108ea100434c806d1a7235346aa406d87ce3384288823500da356223ac3e713ee144425784b30ad6128423a87d30a4e0dd43b2c4bb1a4d11d625984af096227dc25089f884f3053417e8279096212bc25983c587ce2a3c4cd432385fa2b9213cc54f029a12c425784a105fa0f1413c83231ad20f9c258854f0a22128442383d11b7a04944378cd1073621da191c87100de21c41f2832284f30f142a7814d096212bc17e847504f220946b4882a84f30f142a7814d05fa1d946b485370962336425782fd07ce27fc13c4765896212bc438806f096212bc43883e509420bf4191c3231ae511d623a83c5829a12cc25884af09420bf43e687c705420f942a78511078911d62a7814d096212bc17e8d7105fa05346b7854f096212bc2508421092e19f422885991ae611d46b487649ae7144443883e507a535be25884af0a9e35bc25e8d7190e635a444e4d6f8a9e21e44518d6987ca34e2124c311052614220a6c14d04920fbc6b1c4cb0d11357e2be8531159e09141a84d51883a14746d846898b3a15641d8837509f213ac34483429a4f2be46ac4aa38946129c3e64a9988ea1dca3e7c54f07ce14443e78855109e2a8c428882d88021a644fa47cf87ce1f3c288854f07ce129c200869915320d1441688a790ce228423988a6905b144420086990cfe334428e882c9533150c68f47cf8a9e1f4c3e687cf0f82128c6ad46ad85ae0ecc15f86ac849305341a38248900b0494402493f87c624fa124cd29029a0d1c124473f823e1cfa124ca990492213442a87db82420e8c37b4249951e1564124814d07de2a6450187db07ce1454288830d05fa2db44d981251132225c253840307a613a42288cfb112a293429489cb05320afc1b28021069a04fa5b6c12511352a66124814d0fb60d141f385111a4e2a644d98125112e217c2538b3709061daa54cca8f0a2a14442ac87d5115a21a4253840307a22db42748dbd03e6348c45484230a6e0bc428482991531349e1f3851105fa2a3c42b87c310a6129c1e98b3708a233ec4288b73108a120c3b048d38a72234a39cc5110e712db628888331136147c1ef867e8fb7053412483e70a222a3c3ed87d1115a227c25584010d7635444178d5f115616844298b6d1a4e1b6a6afc3e70a222a3c1e88dbd19a220ba6a8c89f095635446af88ab0a5a214c12a8227023e1c1a6afc3e71abe0d144324d5f8a2211f459b4d518a220f9c2d08af111551f6e54782fd1abe1f6c6a88d6309460f9c2888d6907a2192c1a28cdb87ce211442a829f06d60e8c66d4d6987ce128c28883d10b320d146b388449ac70bf44278d519aa20f9c2888af9068e14441f384a30976135c0ee8d690c4d35461a38b3c8fb7))) (q (ReplayFast.packedGroup 6 0x18c51c489f868e0c4235fc50f113d14be20986bf1a3513361ed83d0875f14bc26683ae9b2712bc58ecb1d0775364602082c49b1f00dc02d4d8d819a08826c5cd271a71362628386c489f313e427d80ac9b0f109415782f09b0b0b5c1d984250589166e1ec859a925f24b425e892e9b07141427b821e88bf117c284470d84be1c324b2c53708d523c6478896493fb14e44fe4d7f90fa2a5c4444b7583d6071a0d4c1870351288e203868c943f287c5118b749aef36840c74cad873a08ca48fc5530a9e247a654c2af06ae09a249cc4ad094e24e25aec53516b9328e6518ca90b0e32b26bac56f09ad359e2ab8d669ae7097c11f4d71952e212a6b7c21d0bb208ca6b4c48308ee1eea6b3cd2713df0d644f74d63829a0c426b0c1870479357e2578897138a29326adc04305e129f6282813d14f9356605180ce8cd7006c3354d558512008259bc50d166d33d60d380229323087407082249243032c67a81d70d8923c6490825d11c522f645e88f09163097c458479f932211e43cf4d4f84be25826a6c37d027d34e629c8b5c8cff143446e867e9a4f07d46934079807a01e2105c20b0a1134ce1c283790a11349e0fb80209a0b076c0114a738a3629ca54ac51b15290d9626e8364923b08cc03d47bd88f21ef2478c8f104ca2322488cd0510a5243e48789109233247425e891899332e6464c817718f9349629c835d03ee142268ac4770ec533d629c8d248daf1b5c1d54ce184be08f238bc25d0e2d31b60fe85e6917b098412f88bc8143027c0508508971f3384636817b171d0a5e1ad829699e71ecc0b089d299db14f447088a899c305e40c18b8699bb0d7c1884cdb853e266a66bc53508cd318e23e847f0ec5317e119822098a7314c631849318bd2fc613783ba97ab14dc2334b7385422dca5c9c40b13ed2dfe114825493f327e43544b73853e25ca5a2c2a116892d9613884cb075d2d1614f8968905f153c1ed882e957f14d42848429157d2cee1558268965b139c1df44a1883e128c25046b78a361ada250c47f09412cae1ac8668903f12ac251881e963b167426381cd09ad2c362ce83ae91df16744774b0388e211fc3d846778cf60bf433b4ae383e6125c57143b784520eda580c1fb092117b601f85ec95e7089c12a4af189621d42576c41f0931266e2a7899a8dc3052c3704ae5853e2a5a4d0c16108a91ffe4d087fe95ab143c5a244358a9e144467a843494fb0bc4021815294e7346466b858a9407143457949fd86b614224fcc653077d26a62a8854f1351271e4e482f0938b010c69982c4937b15342a789e4935b100435d858e9357108c16d8aae933f12bc5264807895e0eca3fbc6651a311f463e884ad094a201a3e8c99f094e1fda3d4c7a913561f422d5c34f0b55176606585d891a7005c00f82c4918714544694811869e230a3fcc811094a129c3fc4811935a12b440848a98a3a22a24ddc999046d237628d851f0a3a2372446c5510a9e22324d7c50d15dd26ae2568874933b09444ccc1f903f6008249bc317066920be354865319b9208628a84af14f9200e15d8ce48f0714542ac81f9084e142235ac6b5094a129c40146b5904212b44dd4641896a2dca2cdc5510c810f162cd89fc80db01b41e286b480db01b41f686b506aa280c1a389368d6b080459d449589661962189c4af05ad080603683950402125418946b1824a2152355c5370856142224ac06d040212541ab8316892b0ca41fa8269092a0c5a344c9d9024a259229fc3e307ba271a276c47f0edd125e0e88236892b007400c8a72888b0f8c1ee8888886711f43c144038a1a14fa100c06d06aa0fb450182010d562674100c43300da080420183ed0576225c1a2855d095e0bf41a383e3112a1ad421086990cf633ec24b889b09761a22201c06d06aa0fb45018937095e266425783ed0a2e0bf432c84450b3a1ac428d855d07d20f8c27689aa840310cc036854f08060804417854f0a1a0f446de82bb112e0fb425789af1ac612524d7c54f12bf1434578482f80da0aec44b83450a1a0d1c1e88dbd024a1ad644a8d2310bd08062198403094e1ad418684af00da0fb450187c30402095c58e46b5880610cc35a882e912f12bc4e5482f894e04941a387ca8d6b01b41f6830d095e280c12b86b5163912564af851d1a31123e28e89d4880701b41aa83ed14060d0c49b850d086603b44d78897080511162578cec880712bc2a7851705fa100c354848f092a111441786590b3a215c67d8ced10a1225e2a782fd08061aa42478495088a26f40928896937b12bc28b82fd0cb21674092889b19f633b444a49b1884e053c1d949af894a2fc2219c06d08660d541f68a030d5626761a38cfe8d57215449b8d1e88671aac4ce806d06aa0fb450189bd0aba0f8c4d7834509620d1c1f685170ab21f2c42f847d086626c444d4433883e238434c866d0866052c3b549bd926e181a4d8c59d1abd26763558aa300da0d541f6834314060bf44ce84b113620d14422884f08fa143457c84bb0d122cb24d8c4b10a1a0fb42a782fd07a236f409289af15f212ec34483470d4a226a4d7c39111252676551850d01da153c17e89370806123c24a8897024a20be423882f0f8524de188801f00320e9c57648978f9621bc417c06f064a042414c80af04d120961f188988d571aac03684b307da145c0c98b7e8fdf) (q (ReplayFast.packedGroup 6 0x2ea40e68bb503922ebc11c80a5049e12ec68383b1177a2efc2c38449123506260518ba9014e2ec40e68bb503922ebc11c81cb175a04cc08b808f003a36046a1819101e6124c5e140a7814e029400d8a2d145606245d682111772118c066816e842306245d6808d05022da45088bb301462ea405280a70036084422f816e9423060c5df4281802a03720c4ca93011a0dfc5de8341031105c6046845302e20a045d54189822e01240518ba900c635f46bc8dbb03120e0c5dc845314222a8208bc0a31752045c1bf8bbc979303cc19b8bc3875a0c5c5dd4907814a028c1a0833f177a341c5dc446388b6118c284445f945628b422c8bc1067e110c0318bbf05ce241c6bd445988b2117a5bcc1771b392b9e0c48ad294bf0dec5dc495b82f62efa2f7c2e105f22efc2f78bb692a70e0c5d345db85de1d52141c08b1b6d037606e8054821707445d7400983a6075c0e68baf175a2ec403281330012022c085828282d32de45d9400d85c20ba416f8287176d002622481db1781001e08c80470406001c6be8d571b2e00340b44007800e00242ed45af88860b8416d8bb9009616ba3d5c1cb039a2eb45da813304061a0e0b4875b0b9d164e5c78bc0831b0cec0c641e5833a0792087c10f0b2518360328d7c8ba3179c3d540e981d2016a262c44d177d0b4e0328a5e85030a0417080708503023419f845315260b4c34184c50c1e07744a981e904c62ed44ad85d10502074c3068bba952705e45df42d388a60cfc6bc8d9705a6004455040e981d22eca484c32919c918365d88baf0266114c0b28d970c1e2efc3068a8d1769183619f860d177a0234573460d921211340bc8065067e0234549444186522eda085c44902f2354c2fd84410c1a124c5dd810b1a012b9e0888ae68c1b18345c7c33f06822ee45c2c37b17792b9e2248179152601944a04a938506256e099894183a62eba085c10b02222ef41e48ba8922b2e9c1c68bbc921304340858ba915262e9a483cbb302162ea4311c0e11ab105d65df81751756188c5d940dd81ba2eca476c45304fa0cfc16c48d986a63742462cae7121122de4a0825f120d1c8e46c895b04ba245238bc717118a0994476471784c2097c45b438187022e12388c70d0e2e1c8a386c70d0e2123c645e88f0970b0ddc2844b6b96d6068c0ce8bc896d72f0c0cf8c128d8b349c3624ac78dd602c43e44a0f8196283a541c51301d208ca53fcd4b0121287628982331625285602080bc941f144c1158a0e916b0ba458f4181807a375a0b9c18118c231f40b98b98830306040bd8175170106066278181170d1c3e5c78c988e1b1c343874419942a10645638a8302ee287220cc41902f6060c53f4419883205e40838b6a8dcb29f40aa46e38dca1b8a3c3c25f04c222d2372c121023e1e1a371c6e5024a1b8a5bcc0e900b928661d18228942b285450c8b7902ee30025b8c0a901ed28760838bde94332ff40bc8b7082ff28740bf8be3143122c613088b082ff28740bf818102ea2e12579c52d15e530360838c0c9be300dc02c415b8592007c0ad482f894a20ba345c3530d150d9e1a780b106cd2ff60bd818317f92be62878af89bdf035c6194c4d81aa301a5f1c17b030606046264b7d9af2368a525ca4b17c50ede1d183b68cc313ec3304a1994322df26f6c35904091ab625a86ac9bd712d41784de98a9e12946f3c3e9080124161f183e71209379600e835f01ee19a2095c555025525161f183dd1289267601080f513391a0625b82c10d01171e2e380609bc7221415088769bc30cb43334ddf8ed6224c0a587ca9bbb025c6d14ddb865e199a6ecc06d0605266e251899a8b2b132c2ca4dd78a2a145c2f54dd58992119a6e9c4c909ad37461c7839305bd372e291854d04ca34b24d0c5251341362e0ec8d3698e3154c3134b31817e19a2486c4bb12191b7e36f8b3098b3075c1bd846898a30b6c2324b83896e0eca2dacd8b0041081e132851f08f2081c2da88e0840f05841034a1d98a228745c14c5198a205dc0b98c5898a331440be8c708a8f151c1194dc98272198a6e3c3fb148933d667a82890045371613281ef0479329625a82d697a70cac01c807c95cf041c5e94a31994a1134639431d867e2b9a13fc02b04fe0c745188dc3810a014a6ccc52502c236626e0c51107ce10025e9c10117a536fe0a588a08f8320ac0a587c09b6f00a46db400382ee000a6dbc17d009d36d60f7823e98db007c00e8c6c9abf12dc17849538c760b4c005c00b00220a0a3a1c74312a604843914743824a047c3a1480187d610241a147fd87da2b3a3fdc08b144e014a3a7c7fb0e9d056e021815a8ff7357c400847908fe120c3fe87fb0fd2369616d85350846225c6d2899e9abf1d3c1ca839f1abd369615c8da508d5357e3f4847b09021ff46af87fa9b670f9c6d8c0b106d530ae21482dd08d52f4661581a317a136be1ee840095df14341f48aee9b5b010c6aa4dab88a6112465749b993ba12a44dc4da9823602426d1c33705020b42549c0a31525368608d80c8958b0fb45624d9d8116014a103c1ef040d16de07685b69b37141427b82209b3307bc12e820694f3034c53c4b658b3a2d92576c4a315d920862aa88208d8312e436049e9894627a2511c3eb144526c625b89b09b2b153448f48f380ce23ca2e8c4530ba22a82001c5f70b7e013c00181649473) (ReplayFast.packedGroup 6 0x5a45b4800505c20b9420a8441069500160068003175a05a45b48177011a0c745e08bbf03aa11345d78d530bf6351c31e85b905aa00145bc400b808a180a001c00d02d22da40018a1103a22ebc0eb8bb50016024c3058a8c81270194046816916d20114087400b83b22f040eb8bb502d22da419f8bb905d6024c5df400383a22ebc0ec8bc1001a02340b48b69177e060c0018bab0bd20794249860f177616f4484865b176d000e0068bbf02d22da40c181d7176a000c09c800b1b5a024e5db865b0b821844546400b827200340b48b69030607445d781d91782000c5dd84930016196c5db804300420a1c5dc82e70f3900365d8800d177d014e6ee8052801b04cc006844901e500360b48b690126073c5e08169001a072c5d6846903922ebc14081cd00ca354c5da8d9706f62e3c4058bbc801b04cc0e78bc102d22da40e48baf0502354c6a385b9001a2ee419f80a6801b05a45b4800d02d22da4029802b015733bc5db40a785ce1692049c17b0265018e07080cf06f20e14105400b83a22ebc2e086110b72161402281cb03b2075c5d88bc1176a02340c1833b0cde07a413184c2800700740018bb900c62ea4005833d066e2ef45dd807f87920c5a005c093175a000c5dc80a7174e002c03f80ab1782114c0038bb5039a074c5d88baf1526354c2fd863d117223b45dd8ceb176d01fe0498bad00062ee40538ba7011e01fc0468bb1022e073c0e480c917822ebc2ee845315cd02ae0498bad014e2e9c04781db03aa2ed45d7811904061012005c093175a002c5de80631752029c5d3808f07922eec03380ab01ba2f040ed8bb50232068206ec0ab00c62ea40058bbd07922eec1d68093175a000c5dc80a7174e114c003830b176a124c4a040ab80162ef40538ba7011e01fc0468bb1022e073c0e480c917822ebc2eb8a710155024e04981d1175e01940e58bb1011a029c5d3804703ae2ed408c8d7d1aba023c00a87ad018a03445b485af00b502ae0318ba900062ee41d683c9060e2eea049c1cb176202340538ba703ae2ed408c81d1175e0194108400b811e029c5d380931b4235740058bad0236011c0ba860d0215024e0058bad03fe029c00183f900c62ea4055801b14da05ba005c00b1762000c5dc80931782114c0538ba7011e07240e68baf176a080c08a8da08127002c0e78bb08017029c5d3811b00062ee4023808f002a02340498b6900162f0406e87ad0ba6034431e85ef00b5037603281d5175d002e04680a7174e046c0018bb908a62a4c0054093811a029c5d3811b00062ee40bb84c5001718ec00582d880c7024c03180f281272ec404680631782024c5d680a7174e044c0018bb9011e00740ed81d5176a2ebc101823901ba2f24074406381262eb40538ba70226018c0018bb908a60cfc0c48bb1011a05c40b28b69040607845da418980062ee40498bad08a6029c5d381c90f562eba0b2c00302ca2ee2049c09302eb02340e58bb08127024c0ba801b031203a20bac00317720cfc0ec8bc082cb0cfc074c0a7174e018c089808f1aad024e0768003014e076427c832308ca140c0564003814e2e9c0c88093175a029c5d3800304062ed40b2844302ea03a45b481e1839a074c5d88baf011a05dc169409381d22da40ba8003014e2e9c02381cb03a22efc5d88baf03ae02340c18bb50232024c45d825d0c2207a2074c16505b6005407441758006029c5d38b8f178207645d6820303b62ed208bc0a7022e2e9a0b2c01d05de0b7a08bc1cd176a072c1018bac8007005408b800300b22da2001c1651762007408b835d05be029c5d3808f06f62ef408d80c919ee035c0468443014e2e9c5168a2b00062eb4231846101522f045d483411471045e0ba8cf70b7e0bcc5b4816517620bb408b8bb682eb029c5d381750323046c5c24175814e2e9c04780c882cb029c5d3808f003a072c0e681c9175a2ed45d782ef05be110c0f081158eb62b4a049c09317620454099c1cb175904560538ba7040604cc0498bb102320194023808f0446180430f8d7d032209ac25f80f3839e2f02049c0f3175202ac054801b145a28ac08a8bad08c606240538ba7011e07842ee809304ed04560538ba70232023c09982030446180430f854104ce077c1e685f719ee0782079c0a7174e0464047811501e60eb40b2808f014e2e9c08c811501e601941d68175175a080c0998d570b9e0c04314417580ca029c5d38119008e05d445d843f03b22f041d884431a022eec24984c08763029c5d381190423023c00d8d57031307fc0b7417583b22f0419d81659a022eea08ac0a7174e046403280470bc6038c06e81151759045e32d8bbe822b07642c940dd8bca024c30285e11b2e04cc10185cd02c6077c08a40a7811e00740518ba900c6045c0538bc1039e076c0ea81d917622ed45d78bad011a08e402480dd17720e345de88b317760ee419c8d3c81bb029c5e081d9175a05d40ea8baf026600540e78bb101ba13140b240dd82ee03745b44175814e2f040ec8bad0092028c5d481db176a07545d78239039e2ec4046811700c6023c00e85f31b2e350c5e48d7c814f029c5d881c903962ebc5d681890be608442218d5302ea256c5b44211831217cc0538bb103962eb402480a3175207245d78133022e018c483869b04222ee45508175050302245b44211814e2ec40e58bad0146))))) (q (q (q (ReplayFast.packedGroup 6 0x82423545b78b6e215c4888a948b6f2db435b8a9504be049448745a585da101c67f458993a6275c2c489d8837715ec12b84e1060214e42bc82810a0a2dc40fa81f70f4e06ec6d683b2837714142bc82f082d315ec12b83590af206ec00e842508be05a426041bb80120e8c05c82ed080e15ec12b84e106020d642ba85670ade15e42db8d271ace1a5405683c90b4a06ec21c8335069516962b7857905ae36140f5832f0b4916de2bd825706b200540a884c106220afc65242ed860214e41ac857b04ae159c2bc868d0606190c36a828f0bc60bb41cf85e513990bb62f185b706020d642bd830304ae1a3432186d5051e159c2bc82ed0bcb230c52681511a4d0bb61ac857b0606095c34686430daa0a3c29c857905be279c17682331b05178e180835904ae15ec346864306061b5466c834700c22cf22e2c8b7138116de2b785790b0b0734262c1db09ad130e1ac857b0aea15bc2068acf0b0a0c0c32189ff0daa0d143ec43018ade17842e2825700120c0413a84c51066097c26181251051130e413839b073a02e411684c30de513162e28257060213142db811f024a1c2c1ce889a898b171426283a3073a347a262c5c504ae0024180825d04ea02e42f1839b0e12131444245e38b8a35ac09285c58b8a21541d1839b0bbb1bdc090884c8b8b208c42b8257060216de29182650af61adc68c83f90d321a3410785b6898b08b4261c0b1180d118e5a5894e860320d4180832d824a20f2180c39d036b047c37a4009872a0022047c463044100260048257011e15ec261845f0ade14e42bc84e10502349c039849b03d61692047c3970465002611582570ade178413a81b5072615ec004808f01a2138418089ed01a5023e262806189460a6a004c4c309ea06d41cb857b04ae15bc2f085e304ea002419685c318b60184619809b019d01861c989ed172a066c04485dd0b7216ec6a585c5018a01840478be100e602da2eec2831b9a32540e58c72865b0d6454f832d0bb9178e1ac8b31060a2a7c1cb864300d6287c19785dc8bc3103429881c081a7301c0698c328bbb09d40048c07020e2f82261c4f507220e5c423886f02521bea0dac39709ea06d415d857b04ae0e541c984c3055e0d642ba856709c20dcc2ee837d0bc214245b883110f4d17861fc82bb0582108c02d85e10e621cd4399872f097a2a522f0c233143d177621f8803036b15ec1c98257072a0d641348391072e13840da45d184660a020dac57905ae0bc40da83b509ee108c11989ed05022b642e6c70f0dc516be1d8873f129d16960de84d68b27097c35b42ed871e0bb4178458586b22b3c5b889568a8313844e644f9907a213451e889a89eb129414d44e186fe190c34644c58e2e1c8a261c359081a1ff4298843f0c8633641c744c181ee0c12059c0b3016a00821b3c3d906cd0bae29082ea897f0a54459449f821a29621efc3df10d5119628b868a88bf0c346f241a9894e06a208ac535022911561fa8b3a889300946e144418a6a30aa21fc3ed0d2110d627e84f518a110a62598b74831b12a421a404980920632202c55713dd0f861ec8810879b07d435543cb88fa127a1dcc03f10190a2601e8289065a0b1a1d8c121024a1c7a1d6c3e105421b7a14dc85305362c1a1b2c6650d49094e0ca825282570fcc095433f87ba03bc4fc40f38a2203ca185c4b90cb10a6e1858365068e21d41f2839910ca0a6c1ce8707082a0cfc4fb88a50a3a346434c86491b610cfe19f8365873622aa099c51702650cfe185833f06ca0d1c43a436585360d24432433f87ce22b428d8d190d3219241b580b1073a1c1a18ec2bb112d0c2e1c88882860f126c2ff415b8086056a180cdef17290bce2ea80ce85d7108425e845485b3143c28889788493144c2958248837b07540de406580ca34ea105c20b16d62f1a16ac1d7046d0b4e1b980b88503352410f4277983a035c5c3426b8a3e100a133c55303de1a3a131c3ef13cd08e650c822a844714140fb81f5139228ca108c4a319b5080e69086bb041e1954596823e83d307a410187a2841701a45b58c11034a308a101c7a103d20a6c3cc41e987961e820f2c88101621c120f0c3651a3107062f8835083430974132893280a70b94029419187a21384218418983aa076c11b4175817e1e9a0b8c531161905a61cf83950e99059625885a319bd04ce2d1877a82370af454f411789c2338a08ac42905ba1192089c20902d6075c67a8d390ba1042e1c18220820b13644d740f387ce02c435340e9803a2ada06ec3550a3609a414c81c0819312dc14240ab830e3712053c25b14e5024e2b6856b00ea0cd2006c50509ee0872004c70d0e2209841328712800f0cac575807c800b04e42e84003812600145dc800d00062eb40b48b6902ee02340228007177e07545d78065001235f416985bd0886196c0554009800e00145dc81db014d001e5df80071776019c5e080051772024c0068003175a05a45b48177011a01142248009176a029c479866f020a098430581e8814f2ed408c811d1229001e0028bb90bb6110c0018005177200345e080a7176a024c5d6808d000e254a053c0051772024c0b48b69001a000c5d6817700122efa049c00517722e3c5e08093177a0ce45dd82ef09921d52049ca5f000b00140b48b69001a02340018bad02ee13140538bbe800b0cdc19e8bbb177a) (q (ReplayFast.packedGroup 6 0x7c44d889c8852713ec282846684cf207c40b84a713b9048e29984090b3d04261fc8ce881e715442a9883a80cb0024079885500ca347a07dc85f024a2112079c06501e61f6c42640f380ca04941d18d6a818f04943b540af91622402004c06504ae002441e8069824a20d2004c065001202bc079888904ce21f4034864711d501a62bd82570012019405780fb01e6213413380c7111221f41a780ef088a14343298671077e0bf41fc81230d32165c463810900d20c7c31f886e82470e8442f8d230d4a22544fb889a818f222443e834f01de1b34222829906d2191c32884e90ca6152c3508671077e042419c806905260c6c07e80ef17f6048c06880e119a2031c474431b802a00741d08d190d4a0b2428e889b1b262252149c12301de034450a809b013a039c66880c7181d03ce00480f3024a212a079c0fb015e15bc077812501e6099c42488eb1a2e16aa133c39701f503ce09283f907f6215c298835104b603cc1cb884881f7019407d82078b4a1c0207dc0650242047c42640af80ca02bc00481b901f634a20dcc293109503ee03283c30012111413385530af615e407780fb10be1dac24189af0a861a643248655152e19c414c831b053e0bf44378893066a06e416b40fb84ce03bc03283c30012111407d8207069a0fec1b2434d90d2120c3ba42078a861a6432a83e109f103ee1e1806501f614e4004844504ce154c2b7834d135e150c34c820f0caa19c42d583f906a2096c103434d8af20d346c983ff87fe218c241876e878710cc03280af07420f0c42481290df910ce03280af07420f0c05885a4878721f40588700869b2c74116847108f21db2116c4ed113903ee032822d078502be2b3857b04ae002403280af045a099c07d839306a609a414c84450a1a15e4219829b108a217c42e886113360d342388869163a218a219c3530af609a414c8445053610cc59e4489824a217a219c50d08fa266a07dc35304d232a416080fb078720a41d8c125104503ee69389f30d2a03ec120434d87f6164a196cb1d12f5099e12b8266845b095c1168267906a0194196426588422682116c065001216341168945109603bc1a781ef0aa6147c2868d411a321a6410782670486122c14d422d80ca00242c689450aa6147c28682570af615bc6a08d190d3219541328267045a24f407783c30912250a116c57b00ca16342b7825700120d4c1164265869a08b61168943072e0ec44a7422d815e251429d81ff0aa6147c6a08d190d32195410781ef0866040412d8265128a090c246822d10ae24f4298835107f20f02116c269072e08b467580fb1891163612e843399a21a6410781011b690ffe23c8d14837b376c0de43fd82da132466b41f183e20bc2120c50516a5080e101847f090624aa101c4330f1107c634a815105ad06d64d889c680cb0e7403240d39a4e14e46a486c4811f021446d4065836a023c1cd83910012095c0cd811f0dfe1bf437a870907b2097c077820307fe0ff428d825f0d8615fc0698d1914e6048c34c820f1ae609040f8848700c9146632488ea836b023c1c8839b0012095c2b781b50383047c37e41b5836a092c298840b038106d60da858d0a62102c1a8825b0a32047c384458d823e1c2a28cc0f3023e1bfa079c8eb01de191c27486190d421a4c11f408f87220e6c0048257011e15bc1c8884b10ae212441a86f70aa20f641a7853108160d44077836701e6096c32386530c320f0c103c241091a0a6a047c84b1092215437b80b11b71002600485e9040e023c1c885ef10ae14641f388488a33280c42a408f811e081c1ce85ef00120e4408f80d38e161bf41f38a02811f17a42bd8257040e0e441ce83991446190c20385ef06b222bc06985390daa2734119808e86871c240588884811f190c5b8808e81a702e413a822d117a1c2432180d2840f081c31780090bd214642fb858c840f18bc12b85e9068614e428c858d0a6a225441e8829040e1daa2c6c6b112a2047c3004519868614e429a85e904ae002428c85ef0be204942fb88548a33095c00485e90bde0d0c28c85350a7217c42a681b103362264426887d112a20f436586cd10521e1c1f382070b1a372c31383410222048c3fa45f1913622bc48f83e30cfd0d0e1a1862e89f3049442b43438c5215ec1ac84f906860fe42f88a9489f300242f983f90c521434317854d09f2100435d8a450be312ec2f844f987c6095c2f784f90cf21af2317c5ef10ae17bc5b646298bd233fa30fc61909be35ca307cdc110f918161f189028c070e5c371408f8aea159c0474601872e1d022fdc25d1b6917de1f18a028be70d642bd82570c860e3c2ba856716e20bbc4e6862f0be315bc2bc82088bdf15bc2f045e987460e6c2f2c5b70bc735ac42645b78242169609286f6898705a412f890486030e8c5bf42ed8a0a0a020ddcb711a2603da0b4c3e7127d0026004839f02d20bb420383f904ae0c0426184f519e216944234169868a00260dd816905da101c00483a300c22742004c57b04ae16dc22f82ed09c2101c1808539001215bc2bc80b900ba07ac26b81db03b20894693807308321b8a2dbc2ed080e0d2a2d2c8390b2621e20ddc16904ae0bb41fc8301098615bc2bc81bb152a12ec104c1eb09ad06ee03088a282d30bb41bd8257080e0fe418084c30a720d642b38169037616942db88c30846) (ReplayFast.packedGroup 6 0x44c06585390712119c4c8825b0d6e0fe416f86d488cf146c05384af0a76075c0e881d905be119c36b823707f21adc261ca9509861fdc31f892f0b2623ea31fc48308ee1ec21c4cd690f3d044e29d80a70696225c15d81130755001621185370a2a230c69280050712317a089c515112e267c2118043055a349c08983291a6211f421185370a2a34941c080051419044e06585370d66044c1124579894a0bfc68e43cb83e60f2a24bc3eb0af90f2e24b85d8814f029c1e5839904750f2e05385790ca618fc1e581290ca1194e238847f16061ba4094878a8ca3255423c87888c9b007c00c81568c8f04943c54579814e0e8411d43d987b215e21e5c3cb0f5d18fe37384790e8918761a9838e8af31ee423c89da87b311c423f87ba879711e44e7423b879608ec1e583d90f31149e25884d682eb0fb40ba424b84961a7223ec1e31aed1166077882e867f077410b42939aea085a10ec5791ae9086e0f9826d0439071603281c4814f05b405382db099211a210bc1bf09da070a053c0a7072e029c1c88216843315e4233421784061b8c23f8483067e261a053c0a70406049423e421395460a6a053c415073a14ec1198213097614dc10d8461042e0e3c6c480a70431085e109839d0a7608cc10d8379042e0d1c29d8233058618fc0f48a1d162a116210dc4bb0a6e0864539825b043608741c1866084332e4c30e4213868e0b0c1ce8b930a7608cc31f81e9143a1054161863f03d22c5414985370c8e086410985270a06116c1c74647858618fc0f48ca30ee90a4e29b84690526042a31fc47f0c77120c4304631819a02da2bbc5770ada135a1c4c5030712259223ec85f08fa224a30ec86908fa228a183c355060d05ae0b58964860f145c2ab83068bf7049449545a78a9a34b22cdc54d0a9e277a1adc35b157d15061f383e912cd149e1c08aae898f2664232446d87c20404475425d9256047c39541a187f628a2057c0af118202bc0d088e4815f02bc12e88b111a110760e1813f09d9102e45f819887b72dbc11241bb87c6100a067c1bb072e033a0ddc1bb0df10f6623c898a879f047c49841bb83760f1608f812112510c860c38aec85b30fa41f1896a84932f2c60a81a3184906ee1c880cf837624941ec839b037624941ec80cf037625e44bf82490d320b641a3862912ce0f3c6f3424999a227d44668bf112f506ee42281bb091108561f7820586b237620f0c4b3163906ee1cd81bb125624c41a381e1073a1c620f0c92305420f3c1f380b106d619342238b93125a11c423641bb873a047c37c410985421c92067c10903c2149c289855506420fbc1ac840d107e27dc0dd8205097e33641888249071e00741d18215019d0c86190810886c3052456a41bb81ee0d840dd43098812200466e830883c304240f083ef064310341e241e1906e042416c81e112f2259c254897f124a0fa4463869906420f6609289768643102419041e182120f9c1ec8861081a27dc31482d9079e0f446de81e105b218744c988a7133507864fa896f13121e6c23f81e087b3042420483eb078b27dc1e243cf8952128c4b843c58a6215021d6c63106110cfe094872a83c30f9415083ad09b613744858aa48213216c0f0833f021216741e2892902422bcc38c43c58b3a049408f8af30e51042608484b1067e20dc58e83c5124e04944c043c5908a0d3c16c862910c203bc1e78863083a0f121e7c125119d0f160f78525079e17ea19fc347021107860f0885a864327d44fb897a83c320dc430885d05b201841a7862910ce370419f869907f227d44fb886280bf017c52841098212216202fc05f0ce904260f082d9021225d44bc897d064225ec196c4c713ee31641dd4321924a0bfc25483db0b3a0cb457987270642102c0948976865b23dc4928629119a0f442d38d990f250c8632883c48213078416c81090b362172084c983069e04244fb83f919d22632084c983069e0f944c5898d08420c8408483c486430bfc25286290641078616c81e112ce25a41a7896d11ea18a419689f707f225c4251833e865b25cc1ec896d12de11c428e8971094618ea11dc47f08e21e6a0f0c2d90c5208ec4c18975130a2d1425483e507a236f432581e0847718fc16c83db047612a42cd897d12fe0bfc20f86b9030e1fac32384b30659194625d8af88c8f18a4416423b87b618fc16c862912f2263c1a7898d094a0bfc4178ce907f227dc4c5851d084208ec5b1463f91fa23e447b859b854212a42cd463b8c52100a317c2c1140e09a2314c54f053518764bf8b73131d18062a88ce68bef05ac5ea45f384fa0a8a1e1c4b1078517c61f582cc8bdf0fb436e45e9872a08ca266c551099916d625c81c6875b12a41d643238a0a13ec23581d9064516ae28a85590f062d7a1b6c51701420db41dc448b884e04e41d941a9820e2f9202fc55f035100d601a805e81ff122c07f45a584ae08da2cfc50f0a2226fa2cbc9fd0b6916362c68c37067230e22c6c33d066e30f22b3c5570a120d7e1b0835f0041152e5f28107181113e65658a15050913b601d815885a7039c169448d989a2e52245c0f9049d119e2b78d36887f03d41b080ac8867022c0c18a270cb50f0e28b861c877f01b421f4369998632342498cc086cb1dd40a587d486a309d41a6c99909210c7e5ec8c6f033e31aa18dc0270112036402741f1896e))) (q (ReplayFast.packedGroup 6 0x100c34c84850caa1894425411586ce019411883ef10420024058851f072e05a42a7853d08061a6434b820f19aa215c08a82010b9220d2100c4871b8a20d208ac3ef06b204541008a44822b12ec25e88510a6a225c2118115057e16aa100c3f904020c0a1b3c0b1073a0d9c00481690a9e147c54e8402846302c41ce823089ff0e7405842318a3e08c42a7800906ce24d420184a515110d9e1cb80b084631d942a7851f0012100c25288468383147c2a7840281630a6c05886f3023e02c4411413382421f8a058c1c10012147c29e86990a1a179409980b10bca147c29e86990a9e1f0c25383911b822122058c5e50a3e14f434c853b046214340588133823e37a41a386fa8163168c28f853d0d32192437b813301722124058836700ca298c2f8884a826712bc0328132898f0bd418944ad82ee1fea099c3f1026613fc25641c1898e07046b244ff80d601ea0e0c4c70012147c29e86990a9e128c27f8dc1038113fe1c88d6c89970f8c4d744c7801214ec11884c701721bdc42480b11811131e1c885dc896b1d840a587c2895b04cc27f807b04d20e944f6449585fa0daa247c73b0e36252a11dc23b114d045e26c811689070d74356447f885617da1aec42506b91156286859e86af0d5c22a41918a1e064223ec0450fe50f962ac8b5e80a700ac02941178ab6045a087c08d021d06361f2818c88c716bc251873b0e36118a23bc5a30929119e1ee886c88cb12cc0994441803201cc020893687b3330c66682e517490ebe65e8b9f05ca32ea16dc31102e90ade14f829d0e5909762ab8440845f09c41d7422d840607644d542198ad615bc0df40c787d2119a057c3dd132d02b61f38d2e81570adc1894009815a00242ce84b300ab07ac26584d6801302b400484b30156001429d80af03e226c400a80c702de0d2412e822f00aa07ac2e640c7840619040e881cb0f0102be05680ab000a02bc00482db018d02be46e83d90432001468c869719aa08b423c8471015e1dda063c4b303d6132455784690856074410b40ad818e02b425783ff8b3a16140b8425d874202aa0b8c4cb02e102b6055834901560e4c05642198ca211c423f878a815f1b6c25e829a815b097405580af04320f8c1a280ac815f001412e88dd015e0d14055436d81ea12420dec0f5160102b635a800511ba19fc05687bd037902be49a8a03015e11e405687a5095a1d5a057c0af015a26da193c3e707d2268a16cc4a713bd09760558da5018d080e29a8948818f031c055820308fe0f9c1f1887f074a224a101c0ab07ce0f8c3b383a50ed5031e10980c70a3e18a46a040c7800a1d7423f882a815f12b4252881a815702ac1ff40ad8a1a34640568698815702ac10180c7096e361c12e8d93015d0976211868104b902be05582030a7600141158477015e09d458880c708461a044d884b71b0e00845c182f10a6a11941b680a5072e30cc404848d0df109762ac84c6815711dc0638203063a225c1608299095e361c6c983270722097416c80aa864f0014314850d0fae0c9c465425d84ba1fa425287f084bb129c25689708157108c314850d0d52186414d87c510d202ac29a83530b5620da101c4770406031c63183a704b9080e23b820308fa11fc092879688fb17ec4c34477818e0e4406384830c05119e1ee89a6858b146c2c5412b8a2a12d409540c788ce0b14063848301f50b164cf8897008612bc2d1834708ee0b12063c0c70ec111061ac8abe858b110416244778396374a233cc630c761db2053c1d1014d10361f383e310f90ff60ec8224871308cc4624005800a09ce13984cb11dd0dae206864484370d7c18141bd8a9a153c4f141b5896e06d2053c1cb037d00160028399000a0e4405340ad8a9e10046f484a70e9d029e00280ad014e0d1c25785a30436135c0de8d0b03aa00240e141bd837a0b5a10dc1eb015b029c002824b071212bc1a3821b11a602b400c81531b09079623e8022815b14ec053800506d6092c1a38579062218cc2478389043610e428284af0b46362c14c854d019610fc28683fd02fe119c23b81e50159086e1a380a7049612bc1788425062218cc10d848f8a820f9c23b85ca87fb073411985d486d7029c002824b095e0d1c14584150daa0b7c67786ae8497108c1fe40ad8a1a02b434c8d190d4a22a210cc9d508f21ed2056c64908020dac3e84005815a0e4c002863f0a76029c0568345044614e41198281019a07c410c893504961f4450188868497365412587f91406123c6a0424b9b2a086c35a824a84371ea45014219843609b410c8ae2800b18fc05380ad095e272c4cf8035044614ec119807b000918fe1d080ac8c2f047c092873c8af312bc5198617076502b6056834a898700d407544899a4e27ca1dac5050769119e2a687910f361e742bc879482271414089421983b2086221fc8091b1e0b5a1dac4f705010d761568a32822729f41d940ad815a14ec05384af07560aec36c8539194a0bc401f83b50d2a03342e840ad872e029c23382ad057e349c08980cb0a7212bc28a8389087e10e449080e7015a122c4c8825b14e6130c244892e815b349c010859706ba34ac056443f814e119c15682bf1a4e032c25783b30d5a140c21f44c3890611dc323863e887f248407381130712146c29d82df0dae0fe435b840f087e130a233c0a7095e0bc421285050a06) (q (ReplayFast.packedGroup 6 0x2da2fbc10317ad17c663a85e585d231f22f0c2e718f917760818c448763041c5ff433394d629a42be42b380ca12dc65280590a2a15f41998b74824304841d840d581aa023a02cc4fd0d8212dc17882b300b20ca40f245d592ba047c3a38125073a274a2e5c4dd034114960c981c28a43149429088e28b93040c5f245c78ee636fc3e942d985b220622d9c0b10ee50b7616e835a8b5f07cc2d245ab80122cd22cfc9951262097c47f459382a2053c010458b84b21b9412745798af2162c5d081791711162e0c18177190515e664f8b9102f631ba2b5c78d0efe097c3df455b9466109418844b58096019c19b8d7c870f12d4427412181a2185c090894c8583010c01e8b74855f0d4c15782c10b5504fe1c58387027d0dd600a83748a8303e4248453198ee0cf463d42b9800a16c2154c1d3039a070a069c2b90552034c4e4451f87de0ca43d342d583a20b5226dcd270042165c69584da8a23109406444ff936200840a88482819314e469380c90041034e06680d287c314e41f044f580ea005401d848289b707dc5a744d985e20ecc0218596880f0ab415f8d2687d71b8437543e981de223a1f0c1f71b1903a60748356864f01d41b442ed803e2d1a10dc0ef07c106ae5ed845317d5048e303840280c300340308871015b018400682b70536153c0048aee80c302b403080b1022b00143038530815b018408a84a3180901861c8811501620014030829b10de153c25184ca80c302c40028061035615741938123015906ae058811500c2001443c829b0246128c28f40618162001440a8061166d01be03781aa822b0fa4176800d095202c40028115053a033c1c9881507d602c4176826f0952001408a829b0a9e100c28e83bb04350bb61f480b1000a003417684a9166e215c08a829d02d20e945b642ed8162001417643eb95360fac05842ed8952205459b82ed02290fae00283e9095226ba08ac50d022a136c26c88d4856f13d44384109856e04221dec4ab09521f1a06ec3ed01b90bb615088868483045c1de8402843721cc1508880801b267c00641059aaa086a064c0cd0501003600680ab84e602c2006c0c907220e5c3a180b101920e5c40384af001202ac03280a7072214ec119800d04b616c448885af097a185a055c0b10012238434c8807019202ac1c885390a7614341768241072e04141f582db06fe0efa120c2c111c21a6429c850d0d2a03341b78373048214441f5c40709fe15741f544ff8a9a13fa288c54d01ea27341fc84ff0b261442203c54d07d213fa176c8e10d3214343b28b3712721f9c6f487de820b08cc17640c9880e041429d82330162019425b842901920194053800d03a607340df4105880e01941ce81050b3a20842f083f6820b0e7449a8009020a101c2a08065096e029c05880cb0a72002421480c90a0a156c11240c98cce03222adc25b164616ca2a0c4f5108d101e20380090a81101e2578515080e00243d480ad8a1a150c056851e880f1024203863300da09622a0c7a9126a14c631489ae8a3f22344d74105820a2a3c201420185820abc10044f9814213e216dc5ef01d20b6a1f5c9a907d61002047c5c7011d0c961f4832487cb14d41f243db87b62822204c5a3081114461f4860489ff26bc09287f885ff1cdc17f873281c303841c744e39276258417f8946892f04fc316448d936a26e2198c4b303d6074c6888331038502be3f68936815b02b41f380af0d3112261a282c8877b136c1de4487895210ea23ec96104c2237a1d7c3af08fa2e6c1738cb888fb0ba41718b9c82131c9c084872a88cf048408f895088631d0409287208813155c24b43eb87ba0f8c4d243bd8a1e2d021d8c6170e390eb62468c3285bb0b74191435b96ba0d6c0104375803a0b221b4c3f50669043602082c880930434024430985ca320a135c30906d20b941354367804e0094001430997462e342498ba484d733346638493192108462878210846332c463f844d196d083e28883d3088e0a7c21884e30e71080634a8488815f37a405741c187d2119a091c3eb024610241d683110612007407b419187ce0f7443d412384de048a0b4c0cf10d104ae0be847c816313fc058882901620ec208ac53d0d3236f4336819081630a6c28f8115001214f434b8cd50d32083c2a780b104020e5c0e0812b073a08c4402826b024a204c3ee81691b8109ae28f853d0d2e184c6c981250fba203c6cc87528463147c29e8699041e153c2538a67120a09aa095c0b10462045428f80090a7a1a6410081c106ce04ac34b8cd5041e153c0928dc1068e20f40b4889a825701940958d930a3e14f434b8613024a20f444a8d990ed50d9e1cb8125073a21f20e0c11501620d9c1ce80090382129c4d94367846208042ac85150a3e0454004853d0d2e3354032816506ce0dd444d86db097a225429a8897133e108c15682bf029e0f921bac53116c90d9e092811484cb02645c3416982d2333a100c0b1073a002405881c109462cf20e0c397081a07020b4c4870db504560588009022a0e5c1ce81690a9e1f0c25389ae822b02c41ce836701620e5c2a7851f001205a408a820110ae14f420186990c921954424837504ca225c14c8d7086eb121442683bd109508061cb851f0012364c100853d04cb1a7c227885104ca1d82100c59d0a6205a425d837507f221242a7851f0a7a) (ReplayFast.packedGroup 6 0x8be10183590cd203d401085690aae101429c842704430d1430a421f861a01fc1a642058962007c245848884070fbc102806700920fbc258821f0406010c0a981550a2a0d642ab8d4c843f0fbc2ab8067009212c40aa82cd1a6a01fc10f40e581622b6410c822b0baa08740b080e4843f2dec2c2858a841f14543db42038fca0cd2033c0670406083a10ec0b11192049446b421981620096012878c841f019c28f8312840703d424141c9824a1f82033c067039612c40dbc1d909ad04ee3e0875c80cf012409d80670162037c2e34195868e065206fc52b0601019e03380df00da0c3403f813c827f0d94451413b80ce037c036830d00fe04ec09ec26d08e904ee258806701be01b4186807f068a161412784fb0a0a08e463082551baa08ea06fc06700920fbc1a3813b027a08bc3d38247048a037c0b68537027d037e26480df036b02c411585c718b6314c23e8688827b019c2ab83ef09620124578857d0fde08ac05885c7155904ee2ab83ef09621e9c09d84f3048e15f209dc4b100920fbc1a2813b027a09b46c5813e832b377c0928386827f08941bf8634827b01241a2813b016204f4180823a827b04f411c8c60827b0c042e3413b8a5614e4085c22b047602c42e38c60818726f420686a919aa177c2c44067839207542934049827612c41f782570aae019c2be82cd07860854578819303d613bc27983f90b4a096c0ed8347068a09b413881d7027a110c32e822b071a29dc57a800f16322b840248b2080cf095c09d8569021601cc0ca80f5032607ac061806706ba164a033c257032615a409d810b042a07ac0618073032a0f1c258855700ce14d420e413d881a02c42ea8521137a04f44f089e51386265423984a3041d04f6297889880cf155c1f7825715e2064c2b4810b042a1fbc05885d503d6030c039822b02b22b64007813d027e0624033419584ae19a4283825306bd04ee10a825709620fbc2ab83c9032a04ec2be419584ae13cc6848a08827707ac09d4163801e019c2ea413b82760c3410a83c904ae12c40b18d0d0b26064c10b416384ae071c10c8073032a008209dc215061a0f2412b801b002a07ec684899c82170fbc12b84b10aae18842924109868e081a071c0b100120a6c29d86f70466038c4cf8c610e060fac251841f09662c7438588e10d321a5c351867b19aa160c08484bb08fe042c37a825f0e96329c0ee81d30525042e05886f70536038c4cf8703001214ec1198c6107d6128c20f84b3163a1c2c47086990cf61a5c66a810904da07cc2598b1d0e1614dc653821f0b0e0dfc65a4109858a021c24c825b0dea06142d740e385360524071870302aa128c20f84b30b562c7438540e3849602c206fc5290601034e11c800e810f097c15c4025824a1eca008c39f002200143b98011010e003c1cf8203000a1754226802d0a7205ec5cb8223021500460128087001e07fc01682e11732037c0088be50136322a012c02d00f6021c26383e10a72145401d8695036a34d46938d330441004606f802d1732021c263800f03fe10bc170813b0366034c5f28cab004a112413f85b90b7632cc6a3843d02c6004415283190ab5037e06f80cb010e00b438784c707c20e4c05d81b70a95037e04385390446088204dc5f90891021e11684c715b204e40698a33098e2b6409c81d7039614146c18511019a00ec01f81d9043a0b5407b88c4805b00b417c831280a31754478805080cf36ac11840519462329a016c3a11b9d003e084811101ca31e40078bff01360a8c63a802d00ce0b8417d82ef170e31dc04480510b7a12d2033c00f17fe0ec415181090222039463c800f17fe019c63b8087096a09dc6ae80df12c5019e0728c7902120ce4088806707060bcc60e8cf7008e09940714277821204440728c79010e2df425a40df81be09da132c08904c90a8e0078bff1bb60ec2087ca8d021e182a084c10918f60a8c1bd800f17fe127c4b1810701322f5a24fcc7b054610541a5800f17fe0cbc1d8c10717ad04260848c7a810f021c044826517ad04261bd8c7701ca31e4007810917fd0a8e1bd8c7701ca31e40078bff05c204261bf8da302123072072c2a306560392084c63914f103961d88c75001e2ffc04d80e505de340c3aa834b0bde225c1ce810913f50ec66f082a285e7003c5ff809b07060bca151c3b117ad09de53c8c1c81cb09dc5c383b101c909de13b8c77001e2ffc026849f0b7234fc0838bd70d8e376c1e48c7512c60a8a24fc089001e2ffc0138c77013617840284277801e09dc5ff43b1801e0ec2179cda9183909de0808c44801f003c1ce810281cb193c5eb400f81ca0e8400780b881cb03940078b6681cb09dc63a800f01360eac07280db170e3074044802b05e601442dc8d4b093e07fc058886685e7003c1d580e5170e09dc2f842a38a62186a13bc277001e285213bc09d188a003c687832f0bed003e0078393069503160d2808e801f0c641b1837318ea1c545c385e5011200ac04d80510b7216ec6a5843d0be60a8c63b800f0706031460e4103872202e204dc0d1013601745c3409b809a03645ff8277013603440818c45016e00e42fb4103809a040c06c8bff04ee026c0688d5905e609b405f4103809a09dc2fd8bd70bba07cc0818643188917762fd8bd7009a09dc0688d590bb917ee02680d917fe00e413b809b01a2)))) (q (q (ReplayFast.packedGroup 6 0x235a033c29b010e21bc25280c31132153c0338895015a224c6c9817f113502b604380c311320024056829a810f030c44c80b10012021c14d854f00be12cc0338895109a034c28b831d1126128c4d78445163a155c019845f06aa226c1e680dd016635b2069c5371132217c02f840d10fa08442a188930d3214542118897133e19243608299080e053c2b38d7e810f0a6c04388930946017c033889503c2226c2a7839f1132002447086990726183a043c067045a2252033c08701a622643b5847b00cd034e23c876a810f034c44c80b10886034c077889919da1a7c227889b109a017c0ab829b097a0bac25280870b62057c437883d04b600cc29c810a82af017c22180d301de226467686990cf6226c426829b084212f424c80870b62061441e825b0b5d034e06985a102ad034e2d0805f096620a43b58d8b02c2034a077c175076e03ba0bac0ef0b3a055e4268af31ad9048e25288e681df02ac44c405f80be2264061c3a30bc5019e1cf885e80bf1f2c02f889502ae030c44984ab053603bc2a7859d08e214746a884030292181c03384448187055c02f88950a3a1f2c14d80090a9e129c091840307aa1114061882082471f2c14d84a70a9e002402f88950a3a048a0abc89b0a9a1f2c14d8175094e06a44af405f816200140ab88930f961dac6ef81870776213413781df107a017c14d418782ae1dac3e588931136146c250829a82af364c0ca889681df05d4004850d0f960a6c41e8187094e153c44980b10a6606ac57e843b07a6100c17e858108a2137c0ab82430ada03bc1b5888883571034222817511260a6c20f87cb107a061c25383ed035619f424a849c835700240cbcdbd0a8505d600487cb053620f40c3889b032e146c20684450356224c06e853d02ea19dc34c41ab8f96065c20684450c0e226c004829b094e065436c817505fa238434c867b19f6225c44a41a98c0e00cc22241958f96226c14d8009094e065415d840d166d065e14d84a71406226a0cac7cb0536129c44d854d02ff181c4af40ad90de181c1b080ac82c7095c0f58524808301041894157864224346b0413d86ba13fa084c03d085104160d58bee82072d441728b4281f300242ea40e380660c5a05cc0e3040e02e41cd870881c71c0c0068206817314ec05c40d987e60c2a05cc7090172038c38240b98e120a6c20f84a30012147467181490212018203fc493053500361a38515095e0034204863300ca358a01bc03706720d046644037998a0cec665400d87360e740068347006e01fc08f84e2806f12bc1a38cd3001a0e7401b80d9072202e41a18b7681b30d1c1cc839d001a03e42578cd30e12036406b83cf05ce0e4405c8c0b07062fe207cccad006e12bc1a38cd3001a0e745cc8cb300fe03640818c0880ff0bfc3a4400d873a0d1c006800901f205441198d0b0352302405b809d00fd03e61a3800d073203e4082889681f30e6401b8009025a168c1a384af082a02c40ab82cd04b22dec1c881f3095e145414585390a12109416f8b5701f204f20abc57b095e145420b406b9ab60eca01bc399068e12bc28a806b02ae0ecc18984fd0a0a13dc01b83a70c55055e1cc807080d70e64404806b0625042e0f983da820b0e444e240e5853612f44574093812634d416f409385be33bc04940c380660962049c291050901fe2e48c4a8067080c2b7803303e6168413687ef03a2012629c8d6e8067080c2d080490b46030c1f7859d0962024c0198335099e13546a284f5007601fc0bf85b280ff07440eb81b48067080c2d1859d0186024c00c85a1016226f4024856f006606c4206806d07f201fc248850501ca099c20086bb043a1a242d6885481cb12c444b80e50509024e0618049040608140494033821600cc0f98203018617bc2b784b1077e041401c849107920da2085c20307de030c1aa85ef0ade12c41df8105003218bc01c850506d201fc24840338406168c06185ef009216840828033093613540ca4105818601242588205064d030e10185a301860af415580490ade0aec15881bd004216840aa8df109aa06540cb87ee818707e40b180c3002e006402180371212080c2d080490b460fbc2ce856f0ad2155c31084cf020a1fbc05881b50456075c3878024820b2cac16781d1049a05fc234842d080a0862061c1630186007c24440c38092080c2b781bd02c607e416783ef0b4200840828157054e0a3406181f30646042a061c2030ade01240de85a30b3a16842b483f908aa097420280b104ce030a0b1c1f9059e080c2b782ad057e26640b1836d0905058e10182bf055a266402485a10ade12c424880f500421dc424589bb099e09b423480b10456058a102c2030ade08120fccd3103f1081610f806c83f3080c2d0856f042a07e400c82bf00860ad401e8221045e0b5416f823b040a320c5d08c6717d608ac119808503fe034417b422f8092080c2d183ef0b4215bc2b485570a6a18840ca816d04da35ba0cac22b0432065462b8c6103062e02110c1f3045608141bd8322840b0b7c11d8cae83f312c402482030b42168c2b48557040a14140f981f913321b9411582dd02de05cc10c4205840608542b48557040a0df42f3420587de080c2d1856f0b4208541ac8569043e19a407a80210aae08bc110838b040a18842bc82188443080c33480f5004215a42ab87830441) (q (ReplayFast.packedGroup 6 0x1042474079859e079c041818f09922aa203ac359041d01ce44880ab00e6033c1cf888e80e700340398985124e260409483a3017101ce006839f04f101562ce8054808f12bc0ea8208806f0554030401d803a068c0d28adc803b2a9c0cf8aaa800f02ec28b83b8800301cc00e84d1070a0764000833d067200dc1c1804703360754003807500f234cc052806280f30cf41fc8339006e0e0c0cd804703aa001c18f804d0af2242404084bf0c4607fc04a8079190e327c04d8c9a812b2fac5ee8be700560ba42fe407987f20cf419c8037097e028c14a8503070600040cd81d5000e01d40d2819f18aa0ee40838c0280eb2924574819f15fd011e0ea8c9703363224525819d008e317201bc383193a00dc00a819b03aa323c0cf807517d100de1c18c9d006e00041c18c9d16920de41c281d5191e067c0ce8be918ca00ec406403780020e0c1bc8385006e0754647403780322d240cd819f033a2fa4632807902fe17fa00ec073070601cc00e819b07f20d0419e8037000e2fb4649819f034632841a0833d18d2242465f84d3199a0ba404a84e50c9902561888345016e1d8a00ec3f906820cf400080370142066c1c18cb1003a0c5c1888033012a066200ec01d052a018a050c38316a901ce0008339067a0d040cd80a1188230ec177828f00e633e41bb80071212340466c8a870336225c019840b17a2055460c40a18142066c1fc858d067213446178c3f03060332050c33d014203242688c2c8143176c0cd8001014211842218109183e038c0bb84d1186104260cd80e302f6060c2688c1a81c70c6c08385b91a8e001c5e28d5303aa2f1a050c45708ba0a3c0cd80e314ee2fdc0508bd306ee0ee40ea824881c70a3c17780e3113e13445fa810900060cac1a54109833e07545f940e386ee115c22e828f03362f4c071851701420ee408440e383362f4c07382ef051e038c66c8deb023604260ea8108823717b405d410989a2082a071c3291b2100de1c18036819b03345e78079186a0bbc61f82e90ec503360cf81d51851032606481d5184d03260cd819f033a2f3460b80478076011a04dc2e9013502de19e8341016e05ec0e58c210706321205bcc430706333204ac147028a34ca03ec3ef024d01ce19c833d18821d5461d405780ae01cc004829b0d0a065c33e407b829a038a039c07315bd01de287848680e70e6c36940578d920494367800d00cd011e195807c808302c42558041029600140a4803f00c226bc2a885530ed200cc3af4041816200142558241007f0f8c03340398a2e0eaa018c41d037d00be00980b1072e0e440c3402387d2210a010ca57038d007e058818680270e4c1cb851706a614e4010803f0026007c1ca802304762024096402385da125a00fc3970026052401f83950042007c4f9816d0722106c1198d9b06fe27dc0c3848f08c616ac3a1401f80260e5c1a98565007e202403d801f1b92083467a8268803f004c1cb83530aca008c01f802f003a202400f855709fa15542b1853900ca11bc0e781d50cc6070c1c882690512103c02d861c805f0e442ab85550a72069c2078b570c3a202402d40238026155c680839710120792009c397072612cc1ca80130722008c53780c880470dbc032802300420e5429c83530a2e00bc0e38031007a00e42b081a9158500e648e857c805f019401f8517005e00c4144803903c615f201cc023007e00f401083530a2e15843c2832f058d00be0118517005e0194310402f838a13f40e884d119ad008e0098391007e0e540108353005e046c1ab8057004627cc2168143046605cc3714023802600fc1ca8022805f0e441ca80c8804708ec1a98565025a363c13440138966004c032803916e9004e010801313e60104032851706e215f401185471b35008e03280a68027010402b8373072207fc0ae81ad026e00bc023802304f6369c36881350b9e02542eb8013025e04c40b381d10315008e2ab855506a6008c207853911b1008e09b807b0aae14e40ff844300e60e3c6808023041a369c0b38135025e1a0a039c55709fa14e41bd8317004608342c8846e80b701ec6cf802280830e441ca80410c6203241fa844080830fb41bf83bf09c100fe1cb85e90042016c4f98425072a14e41408921019a00fc1f883f50b26032201fc53900420d4c02d8281019a00fc1008268807f14e40108281019a248405b803f0081016e1cb839309fa1a041ca805b1239008628280211abe0e5403b802103ee01ca03bc397004207dc0f982db01fa01dc0fa81590076170c1c44077872e0e44064407380e60e5c05b8a6e804304240fa81f70356008415580768357019408481f5085205640fb8501040104260328043021101ce0328353097201cc08d803f16e906a61ca83970329032603081868037032400e80150036145421c84da832b03340fb85390ba1061e233843081930b4c00d801d002a03220bfc425052d05d6092806682d72984531857c827304e4276415f85860b2401e85b4826704cc37681250de104ce08f813282af072443e414f85360024528412b86ba0bb2074c0050a8502be01983f501d21b6415d80ae82170f5c1fd89ac81df128c4af40e381c60c42070c09f15950376215816a81a703841d54029805204aa061c5590846145425b89b100d60b741f240b3801a2182056c27504ae0624104408799e6) (ReplayFast.packedGroup 6 0x4742de84330002028201cc04b163600e402d8af5008a15a42b882ef09ae2c7c58b8183067a076c02b8b0e807301fc02585150a2e011c01c834705862c4c1728383162d00e602385730a2a15d42b485130a2e15c401c80db070605ac58b82e516260b0c083806a80ff2a2c1778047009622d454582ef0096016c2b985150aea15a428b857114ee2bd45898181050e0b0c3e68a43021a0c64556816b02fa069406a407d818a2ad203cc2e5068e0b0c59f404b80962a2c177806380b615a42b884d70992289428a85130475012e510805b141615a428985170ae2283c1c18a1b00960cf403183ab05c20bd426b8a170c36076c31e8a13023a023405b40638a2a145c1a48347008e0b0c0318a2480eb0474050401d80b6007451f8a35033a28ea038c517081a142c4f885df00cd010e02d808b010a28fa010c04300b614542ba85170ae20554176865f05960cbc010406b96260cbc521404d809a040c031c06314ea286a031c2e305ce285a02fc63d016d017605888f080b7016c0f58513045614540aa8aad0b8e0e1c09d80ab039a04fc1308b0e80b713ac2798513039a072c6b74047808e0e6c07d405584be0fec21d86010342042c2c084df00fe08f2023c86701f6011c314829b016610bc0778168808f219c07d86290aba02c407486990722370442d403b872e0252016c191005900d6286802d81e61002012c061029203a434c866d029e0ada00dc5511b5d00663e6815e800f001c00d84af022600d2003c5a1001a037c57986e301be16841cf8af3001a020c06f85a1095e006c296839f0032001c5798113087e072c01282df16ae00b434a800d0696120c01d839501760afc0e7804708f60f64071810508a63032023c00d024100b6003801b095e168406f8af30a5a0e7c21f80190226072c52a85151a66073411240258a2a108c23580790701001e1cf84af00360e8c00c81130b42017426b800d146e151406f8025005a024c02382d705e219ac28184fd000e1a540ec803b083202e43b0812900bd011e28a8329057e34145ab81db0d2a018c1fe402d803612bc08985151396267c2118329057e054c0f2838101b90096006834a8033006469a8d8706ba361200dc01b09ee168412a802d00220e8c11482b3004a054434a402d801a006c27e8395005a0fdc25b80650ea100b625b85a100ca006c27e851500fa011c016401b81be1de41138395096e0ecc6af801b027a12dc6af85a11a6201ac28a839f0a560a2c3a68d0f0c12245c008838f00b6018a012c423084a0e7c04e401f816214ec1398051001a00f400f850d00260092028c00d19fd00962068d9501d21a642008067053612945ac401f802200f44d884b7003e00941ff8274804b08ac0b7800f01621a1c4788ca703d632540bc8772803f08ac0588011007a26c425b85150846225c4cf89f70a6a01ac13a88f119ea31b42c9835b0152027c6238101180d004602a8011001a007c207855700e9007e00884b7006a007c5c1842500aa019401e84b7004a02c413a84c7014e08ac16f8050804b004c25b8065003e0b5c1608b75098e0cbc6c2401f802212dc01a8025003e07440e98048806b168429582551b160dfc11c8585044900960a8805500ca00441fc803d1362003425b8515003e004c206802503ae00d46c581cb03b215840e185971a22376c1958345084a032404d80710b3e15ac084868907b209ac6a7891880e30ebc4334025801a007c009840d00ca00441fc84b7009207340ed82a91a22376c1ae834505be01c4012809b81d21a842a4841300cd00962ea8867004a15e408480e308a60f6200fc00d0162043a008c0550a0a357c00680110746007c1158223013500b60f58d10803f00441d184b70a0a01ac6af83b30a0200f44d8801f03fa080405e80cb0985007e0fb80b104ea0dec191816f00a1004601e80a30466007c0f88011005a027c05280b104ea23c41d680b8803f003404a801e814714146af84fb001a16841cf82550452026e203834a807b003404d803d09f614140f981fb1abe08a40f882af0eb20eaa01ec03d04ae026c00680550ab212dc16a840f03d6062401983590aee334c182875101ea08cc0f8843f0b99026e04d82570146141416a40a384ae12dc1d980c303a21fbc56c409b813612dc1d0809902c5026e1d1803d01360dfc1cb80a3045607cc13685d88147095c0b980eb02a20384585849081370e8c01e8559001a12dc1be837f072e026c06680e7076a086204dc03d06fe03ac02a83a3007a0fe412b800d04560f2c12d80250d6e1ed4092878e807b15644d884b70a2a026c0f984d9084a108c01e859316ae028c1d082de814706541cf82de807b26c412b8515096e026c0f9855909b2131c0f5803c813b0b7c5ab403d896e0b5c2118425038e0b7c01e8b570d29026e25b809b03d6095c0c981be813712dc0c981630136109409586671abd026e0a8805504ae12dc4cc859313760d4405680a3013a1684685822b068a01c404d4055896e0152087cad90456003c043c0250baa021c0b081251191037e2d080de8213002423d85d481c732041848b8a806f00cc01b40cf81d21a64002850d08022cdc2a88890819b145427c40c988b60b7a02bc057021d00a602b80288017015c00540b780ae174a050c0571af9026e50f80eb0171025600983aa81070f1405c40818266))) (q (ReplayFast.packedGroup 6 0xf42001c0090156006401283e7166e000a012c00510fd0066109800181560004001c0051145000614d8065096600040218003068e00244708699000a031c0168034800700042d184b3001223846de800504ae000c0218019002d000603380b1004a02ac01b8049002e155c25980650a720d640e681d30001009605580370092005c1f18005004a123c03283590a72155c25985d903a2009c0f58216804b07dc07b8009166e23843508549004a010440e40498012296c00d80050026171201bc00911c21a5c66a8dbd0a3602ac002859b04ae02c40f98037002e371c0d78485037500de05885b7006e096c12b83ca80830fe42094037806e0024470869719aa34841fc835900da0c0c0f58576806f02c412b8009097616c412d83cb0b6d00b600282b680371a9434c86550c9211b2002c0b101d21a6400d8149000a19b4528829a8037018400d806701620a6c25180050a9e132a00dc03701620a6c251801b09720fcc0218039005900de032801a805b03a434c850d002600b200dc01b08220104022401b885e019c1098049006e096405880e90d32012c286801a8097155c015401b8036005a024c0b101d21a64336800500c2052408b8049095210dc150804b102a1afc3e44049816200140308149022e03a434c866d085e0ef43be87c710e61afc29b81c1060e205201bc037085e01240404037872200dc00b83dd0aa202c4074869900921afc05880e90d322b1c28c8849023e1bba025c29d074a011a024c39d00920e5c0208156806f10bc01b404986c61434058800501d21a6402480610292045c1de88150801012602480b101d21a643248033002e2b941cc8046809301040338045824a1f0a018c0310172047c4ac4031873a2742000c0010061010e00084088073000423b402b80020592014c0010799009e00081408043129c3ea40198a1a21c415b84cc802f06e400b80190752223a00ec29f008d00660dc801d0032064405581b90162033c254834710d9005e00b80b8803b00344454019872206e200bc11f1095002e01e807b095e02bc15d86d9016a0c9a001c0d90003000c54180008007000417d80010ae615d42b485710e2a05ac083809914850006000805b0ad215c4262400180020074279851300920062000c4f3001615d412884eb003a00042b98003159e0dfc11280208007000c1a4800102e2103a005c00b0002005c1e486c68017000400b83c90006016c28a85750ae2002c0e382ed068a0c3a005c001002e000c2898399157602ac3e9851700060e64206801705fa00041fc80ed07920b8455d857f00e60f0432b85990a2602ac00584ef09d6007423585d50a2a2a644504017802e016c2b48571164d005e00584ef09d6007423585730a2a13cc2ba851309e200a425d81db046e009c50d8a05007200ac00083f900b615d42b88a01037e005a013c02705ea000a015cadb098203fa013c0010aea13cc00584ef09d60074235802903b608dc013805b0a260dfc112802b15fe2c245608039889a03e2015c00b003a022c01c8acd15922b5c568818300a5009e013802b017e299201cc003069200041d0834505c20fe428a84ad03361ffc2fa80708053016c2b4857109ad0086289805c803b016c2b88569036d005e28a85130b8e02ac00b401984562c3a00bc315027d000e001806280170dec000400380020dec00180470a2a145c161804c8007011c02683190002016c28a85130a2e000c57f8415065e0eac52480d10016023c0cd81a502b62aca005c05b15fe05f40108ab280070d1c28985170ae2011c17383ab01a200041bf805b0ad20ca4197804309ae2c245428b5b03b60cdc59981190052008455c4001800200e402d85730a2a13cc2ba85130a2e13c402282c306ea0ca41a383031482150407e800314ba040454840038002145c28a8045007213c4275851305860d1c06982870f9a0cbc19485eb002e016c2ba801906ea15cc18184f3148215040cc801d00960d9c1d580d10706010c18c800b0222015c027808f0b7228bc53f800280af060c0be8ab8808b00e4000804b00ae011428b8515008e0d1c174805b0ad215c402f84d703d205dc0ec8ad680bf016c584404580020d2c01c80010a26145c1d580e7008e012c02b82e90ae615d42b485710666002c08880010a26145c1d580d1007213c427580d30706011c025805705d2011418d85b91a96024454240458072000427884eb0a26145c0698383008e012c02b82e9150a000401c80470096015c1748a791aba041c529805b06562c24005811100960224022817702fa2ae428a81b302722af456883390c19015e02d851509d6144c28b84f115f6015c1a380d307560e0c06880e714f6299453c8cf70b7e041c14180f1148e2ac409c8ac880af0d2c2898cac8017000402380390096145427585130a2e13c40058a810706034c03c8b4c80172d8402d8b05008e145428b82e705d2060c5a68b3f03020a1c1618a4f0f9a0c6406b807c8003012c02d85690ae20bd426b8001160a2cfc5b0865b03061704308805b160a076c5468b2e8003016c2b8856909ae0bd417782e1151603040ed800115f62bfc57b827d067a0b446bc8089008a01d2000c0450116000419e800b16862ccc30d811d00bd002e19e818300162c9430d80970cb5002e19e808b023a002a000c08b008a2ce45a88b290cb6) (q (ReplayFast.packedGroup 5 0x7c01184b30022010401f802f0056005c018802b002e155c02588410016153401a86a90c320f4c22584010d76000420f802104be12cc033806506b200b400184df0a46338400d818500520cfc63840038042002c01a854d009621041e8864b000216a40f7801b0026006409483df000602e2016c0210016097c03280230966012c000803509ba139c68d823f19c20fe40768185092620745628025006e00cc67e8324805700d4005854d009621041e984470042097c01580670b960152015c065004612ec025884100020e4400c834f005a00ac22c8024805b10d402389eb09020012011c02100962104005802d004e007c12f854d006a00bc35485a70046187a016c0110042012c42080010016153401a8027003e097c01784010d522be42d386bb0c320bf42c784df07f200b411f40358022128c0258000804f00442a782570ab200f401080011082128c20f802f07a611440138185006a005c0918025005605d201ac0210966095c01c4027801e21042a78001094600bc1e8841f0042002c259802704ae08dc0f681f30036148c13085a9006a005c01cc04302e900d6007800b04ae15640d0834f00ce119400c402f805e0e4401d403180ca010a017c3e70031003e13983b70b3a003c0ec81d70c6d003e115832d0b2a0134007402d81da37b2013c02f04ae12cc0e98039037e0774016803104b6004401e8035004d00e601680310292004401e8033800201240c68d28805b0d1402380310059009e2a78841004e189c010402d8066005c01680110a9e00f400a80011082128c1e8864b00ce000457289128063095c1988038802b0e5c0224011802a004408f839d017100460088125002900060008030809b0004043404b80020142024c00119e1008e0008022808b00040c340418002039201fc0010ba900ee0008824806f00046f1403580021232016c0010a7d009e00087ce804b000443b40218002215200fc0011085006e000883080330004442401580022582008c00113ad002e00088ae801300043e9400580021dca001c3a1008d000600180ab0016019c11a80690a76000400180b10012006407480670036001402c89b100221a6432a81251092086c09e8017002a07dc1af88c304c6065200dc29b094e011200cc01f0f51002e0048003000202ac01e800b0f5200f4019801700ce0a6c00d8020801700040018019001634a200cc001007a1ea4004c0b10006045405580b101d21a642868009019e10040198d948013000c01f4005872600ea001c00d000300240018001015600140584009800600040048213166d000e1f180030722019a002c0e91b7a00142cd850d05b2) (ReplayFast.packedGroup 2 0x240ba80070006213c14d8761000a0044424801d13d219cc2748003109236cc05c83a30001001e003800080130e6c0004005873e0006000802080070e541c880148003000c009802502ea0024017800f001a002c000854d00ee157c037800480270d1c0ba40118902011a001c00f004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23904 : (runProg 6 (evenMask 217) (s23904,get4 s23904 0) p23904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h87 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s23904 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5266,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1352,Z5974,Z1352,Z1352⟩,⟨(R Z2423 u43 43),(R Z7105 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3521⟩,⟨⟨(R u7 Z306 7),(R (R Z5377 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1672 1),Z6222,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2682,(R Z7610 u116 116),Z2682,Z2682⟩,Z3818⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5531,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1885,Z6508,Z1885,Z1885⟩,(R u121 Z2960 121),(R (R Z4792 u26 26) u90 90)⟩,⟨⟨Z986,Z5680,Z986,Z986⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3228,(R Z5114 u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5309 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1391,Z6018,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7226,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R u65 Z422 65),(R (R Z5406 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,(R Z6288 u116 116),Z1729,Z1729⟩,⟨Z2772,Z7717,Z2772,Z2772⟩,Z3863⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5586,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1945 u40 40),(R Z6566 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u57 Z3029 57),(R Z4836 u96 96)⟩,⟨⟨Z1080,Z5715,Z1080,Z1080⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6867 u116 116),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,(R u126 (R u120 Z3301 120) 126),(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1471 u30 30),Z6060,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2612 u116 116),Z7282,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3674⟩,⟨⟨Z493,(R Z5431 u96 96),Z493,Z493⟩,⟨Z1758,Z6406,Z1758,Z1758⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z7806 u116 116),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3886⟩,⟨⟨(R u65 Z851 65),(R Z5611 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z6620,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4887⟩,⟨⟨Z1125,Z5778,Z1125,Z1125⟩,⟨Z2319,Z6900,Z2319,Z2319⟩,Z3357,(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5357 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1560,(R Z6130 u28 28),Z1560,Z1560⟩,⟨Z2658,(R (R Z7529 u28 28) u116 116),Z2658,Z2658⟩,Z3756⟩,⟨⟨(R u108 Z582 108),(R Z5505 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1818,(R Z6454 u28 28),Z1818,Z1818⟩,(R u57 Z2942 57),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩,⟨⟨Z926,(R (R Z5648 u96 96) u117 117),Z926,Z926⟩,⟨(R u121 Z2128 121),(R Z6702 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3195 126),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96)⟩,⟨⟨Z1194,Z5862,Z1194,Z1194⟩,⟨(R u62 Z2362 62),(R Z6992 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3445,(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5287,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1369,Z5984,Z1369,Z1369⟩,⟨Z2430,(R (R Z7135 u28 28) u116 116),Z2430,Z2430⟩,Z3534⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5390 u26 26) u90 90),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u65 Z1692 65),Z6232,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2725,(R Z7645 u28 28),Z2725,Z2725⟩,Z3825⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5561,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1895,(R Z6526 u116 116),Z1895,Z1895⟩,(R u121 Z2964 121),(R (R Z4797 u26 26) u90 90)⟩,⟨⟨Z1041,Z5688,Z1041,Z1041⟩,⟨(R u107 Z2230 107),Z6811,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3232 u64 64),(R (R Z5121 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5320 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z6028,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2547 121),Z7232,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨(R u65 Z430 65),(R (R Z5411 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1741,Z6356,Z1741,Z1741⟩,⟨(R u62 Z2789 62),(R Z7745 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3873⟩,⟨⟨(R u16 Z777 16),(R Z5591 u96 96),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u104 Z1951 104),Z6574,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z3046 121),Z4842⟩,⟨⟨(R Z1098 u30 30),(R Z5728 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2287 108),Z6885,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3320,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1484,Z6074,Z1484,Z1484⟩,⟨Z2620,(R Z7356 u28 28),Z2620,Z2620⟩,Z3708⟩,⟨⟨(R Z519 u43 43),(R Z5441 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1762,Z6418,Z1762,Z1762⟩,⟨(R u120 (R u87 Z2858 87) 120),Z7822,(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,(R (R (R Z4263 u26 26) u90 90) u96 96)⟩,⟨⟨Z864,(R Z5631 u96 96),Z864,Z864⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6630,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R Z3119 u116 116),(R Z4899 u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5828 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,Z3382,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5362 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1577 u23 23),(R Z6162 u116 116),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R Z2662 u116 116),Z7551,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3763⟩,⟨⟨(R u108 Z592 108),(R Z5513 u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1834,Z6466,Z1834,Z1834⟩,(R u57 Z2948 57),(R Z4763 u84 84)⟩,⟨⟨(R Z943 u23 23),Z5655,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2161,Z6713,Z2161,Z2161⟩,(R u126 Z3200 126),(R (R (R Z5080 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z1207 u23 23) u56 56),Z5890,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7016,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3456,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5294 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1375,(R Z5992 u28 28),Z1375,Z1375⟩,⟨Z2454,Z7203,Z2454,Z2454⟩,Z3550⟩,⟨⟨(R u1 Z389 1),(R (R Z5396 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1701 65),Z6250,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2732,(R Z7671 u116 116),Z2732,Z2732⟩,Z3837⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5568 u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6536 u28 28),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u62 (R u57 Z2971 57) 62),Z4812⟩,⟨⟨(R Z1049 u23 23),Z5701,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6832,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3257,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5325 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6036,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2581,(R Z7246 u116 116),Z2581,Z2581⟩,Z3633⟩,⟨⟨(R u14 Z453 14),Z5419,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1749,Z6370,Z1749,Z1749⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7753 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3877⟩,⟨⟨(R u1 Z817 1),(R Z5596 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1965 104),Z6592,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4855 u117 117)⟩,⟨⟨Z1107,Z5737,Z1107,Z1107⟩,⟨Z2299,Z6890,Z2299,Z2299⟩,Z3328,(R Z5173 u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5347 u26 26) u90 90) u96 96),Z163,Z163⟩,⟨Z1496,Z6092,Z1496,Z1496⟩,⟨Z2631,(R Z7499 u116 116),Z2631,Z2631⟩,Z3715⟩,⟨⟨Z546,Z5453,Z546,Z546⟩,⟨(R Z1787 u43 43),Z6426,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z909,(R Z5636 u96 96),Z909,Z909⟩,⟨(R u57 Z2093 57),(R Z6646 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u62 (R u57 Z3130 57) 62),(R Z5065 u84 84)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5841,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2346,Z6916,Z2346,Z2346⟩,Z3388,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z5367 u26 26) u90 90),Z270,Z270⟩,⟨(R u87 Z1594 87),Z6184,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2668,(R Z7586 u116 116),Z2668,Z2668⟩,Z3780⟩,⟨⟨Z615,(R Z5519 u96 96),Z615,Z615⟩,⟨(R u104 Z1851 104),(R Z6488 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2952 121),Z4777⟩,⟨⟨Z971,(R Z5659 u117 117),Z971,Z971⟩,⟨(R u108 Z2175 108),Z6735,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u126 Z3204 126),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨(R u57 Z1253 57),(R Z5915 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2386 126),Z7037,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3498,(R Z5254 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1384,Z6000,Z1384,Z1384⟩,⟨(R u108 (R u104 Z2497 104) 108),Z7214,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3589⟩,⟨⟨(R u1 Z405 1),(R (R Z5401 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1712,Z6264,Z1712,Z1712⟩,⟨Z2741,(R (R Z7695 u28 28) u116 116),Z2741,Z2741⟩,Z3859⟩,⟨⟨(R u7 Z722 7),Z5579,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R Z6546 u28 28),Z1924,Z1924⟩,Z3018,(R Z4826 u96 96)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5710,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z6846 u28 28) u116 116),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3263,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5329 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1461,Z6052,Z1461,Z1461⟩,⟨Z2596,Z7275,Z2596,Z2596⟩,Z3647⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5426,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1754,(R Z6394 u116 116),Z1754,Z1754⟩,⟨(R u126 Z2818 126),Z7769,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3881⟩,⟨⟨(R u65 Z840 65),(R (R Z5604 u96 96) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),Z6602,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u107 Z3060 107) 121),Z4882⟩,⟨⟨Z1119,(R Z5748 u117 117),Z1119,Z1119⟩,⟨Z2310,Z6894,Z2310,Z2310⟩,Z3351,(R Z5182 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5352 u26 26) u90 90),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6108,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2652,(R Z7520 u116 116),Z2652,Z2652⟩,Z3738⟩,⟨⟨(R u16 Z557 16),Z5498,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R Z1791 u43 43),(R Z6444 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2938 57),(R Z4405 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5641 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6664,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5071 u84 84)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5852,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u62 Z2354 62),Z6964,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3425,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5372 u26 26) u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6200,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2675,(R Z7591 u28 28),Z2675,Z2675⟩,Z3801⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z5524,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R u108 Z1859 108),Z6500,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2956 121),(R (R Z4787 u26 26) u90 90)⟩,⟨⟨Z977,Z5666,Z977,Z977⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6746 u116 116),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R u126 Z3208 126),(R Z5107 u84 84)⟩,⟨⟨(R u121 Z1279 121),Z5950,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z7047,Z2401,Z2401⟩,Z3505,Z5261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5267,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1358,Z5976,Z1358,Z1358⟩,⟨Z2425,Z7111,Z2425,Z2425⟩,Z3522⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u1 Z1677 1),Z6224,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2686,(R Z7616 u116 116),Z2686,Z2686⟩,Z3821⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5535,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1888,Z6512,Z1888,Z1888⟩,(R u121 Z2961 121),(R (R Z4793 u26 26) u90 90)⟩,⟨⟨Z989,Z5681,Z989,Z989⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6804 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3229,(R (R Z5115 u84 84) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5314 u26 26) u90 90) u96 96),Z35,Z35⟩,⟨Z1392,Z6020,Z1392,Z1392⟩,⟨(R u121 Z2535 121),Z7227,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩,⟨⟨(R u65 Z424 65),(R (R Z5407 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1734,Z6292,Z1734,Z1734⟩,⟨(R u62 Z2777 62),(R Z7733 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3864⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z5587 u96 96),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R Z1948 u40 40),(R Z6568 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u57 Z3031 57),(R Z4837 u96 96)⟩,⟨⟨Z1082,Z5716,Z1082,Z1082⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6872 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R u126 (R u120 Z3304 120) 126),(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5338 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1472 u30 30),(R Z6062 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2613,(R Z7292 u116 116),Z2613,Z2613⟩,Z3675⟩,⟨⟨Z514,(R Z5435 u96 96),Z514,Z514⟩,⟨Z1759,Z6408,Z1759,Z1759⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z7817 u116 116),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,(R (R Z3985 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5613 u96 96) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2067 104),(R Z6622 u116 116),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),Z4888⟩,⟨⟨Z1126,Z5788,Z1126,Z1126⟩,⟨Z2320,Z6903,Z2320,Z2320⟩,Z3372,(R (R (R Z5195 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5358 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1563,(R Z6132 u28 28),Z1563,Z1563⟩,⟨Z2659,(R Z7530 u28 28),Z2659,Z2659⟩,Z3758⟩,⟨⟨Z586,Z5508,Z586,Z586⟩,⟨Z1821,(R Z6456 u28 28),Z1821,Z1821⟩,(R u57 Z2945 57),(R (R Z4755 u84 84) u96 96)⟩,⟨⟨(R Z938 u23 23),(R (R Z5649 u96 96) u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2136,(R Z6704 u116 116),Z2136,Z2136⟩,(R u126 Z3197 126),(R (R (R Z5076 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z1203 u23 23),(R Z5865 u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6994 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3446,(R Z5240 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1370,Z5986,Z1370,Z1370⟩,⟨(R u107 Z2433 107),Z7152,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R (R Z5391 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1694 65),Z6240,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2726,(R (R Z7650 u28 28) u116 116),Z2726,Z2726⟩,Z3830⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5562 u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1897,(R Z6528 u116 116),Z1897,Z1897⟩,Z2965,(R (R Z4798 u26 26) u90 90)⟩,⟨⟨(R Z1044 u23 23),Z5693,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u107 Z2232 107),(R Z6816 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3233 u64 64),(R (R Z5122 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5321 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6030,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2548 121),Z7237,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1743,Z6358,Z1743,Z1743⟩,⟨(R u62 Z2790 62),(R (R Z7746 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩,⟨⟨(R u16 Z783 16),(R Z5592 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u104 Z1954 104),Z6576,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 (R u107 Z3047 107) 121),Z4843⟩,⟨⟨(R Z1102 u30 30),Z5733,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2294 108),Z6887,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3322,(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5344 u26 26) u90 90) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1485,Z6076,Z1485,Z1485⟩,⟨Z2622,(R (R Z7360 u28 28) u116 116),Z2622,Z2622⟩,Z3710⟩,⟨⟨(R u107 Z529 107),Z5443,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1763,Z6420,Z1763,Z1763⟩,⟨(R u120 (R u87 Z2860 87) 120),Z7831,(R u120 (R u87 Z2860 87) 120),(R u120 (R u87 Z2860 87) 120)⟩,(R (R Z4285 u26 26) u90 90)⟩,⟨⟨Z877,(R Z5632 u96 96),Z877,Z877⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z6632,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,Z3124,(R Z4900 u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5831,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2342,(R Z6907 u28 28),Z2342,Z2342⟩,Z3384,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨Z259,(R (R Z5363 u26 26) u90 90),Z259,Z259⟩,⟨(R Z1579 u23 23),(R Z6164 u116 116),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R Z2663 u116 116),Z7571,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3775⟩,⟨⟨(R Z593 u80 80),(R Z5514 u96 96),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u104 Z1845 104),Z6468,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 Z2949 121),(R (R Z4768 u26 26) u90 90)⟩,⟨⟨Z958,Z5656,Z958,Z958⟩,⟨(R Z2162 u44 44),Z6718,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u126 Z3201 126),(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),Z5898,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u126 Z2377 126),(R Z7020 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3458,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5297,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1378,Z5994,Z1378,Z1378⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z7204,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,Z3572⟩,⟨⟨(R u1 Z392 1),(R (R Z5397 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),Z6252,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7672,Z2735,Z2735⟩,Z3841⟩,⟨⟨(R u7 Z716 7),Z5571,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6538 u28 28),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4813 u96 96)⟩,⟨⟨(R u87 Z1051 87),(R Z5703 u117 117),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6837 u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3258,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5326 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6040,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2582,(R Z7248 u28 28),Z2582,Z2582⟩,Z3642⟩,⟨⟨Z470,Z5423,Z470,Z470⟩,⟨Z1750,Z6374,Z1750,Z1750⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3878⟩,⟨⟨(R u1 Z823 1),(R Z5597 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R Z6594 u116 116),Z1968,Z1968⟩,(R u121 Z3057 121),Z4857⟩,⟨⟨Z1108,(R Z5739 u117 117),Z1108,Z1108⟩,⟨Z2304,(R Z6891 u28 28),Z2304,Z2304⟩,Z3333,(R Z5176 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117),Z164,Z164⟩,⟨Z1498,(R Z6094 u116 116),Z1498,Z1498⟩,⟨Z2632,(R Z7502 u28 28),Z2632,Z2632⟩,Z3733⟩,⟨⟨(R u16 Z547 16),Z5483,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1788,Z6428,Z1788,Z1788⟩,(R u120 (R u104 Z2920 104) 120),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5637 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6648 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 (R u57 Z3131 57) 62),(R Z5066 u84 84)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5845,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2347,(R Z6922 u28 28),Z2347,Z2347⟩,Z3390,(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨Z292,(R (R Z5368 u26 26) u90 90),Z292,Z292⟩,⟨(R u87 Z1597 87),Z6188,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2669,(R Z7588 u28 28),Z2669,Z2669⟩,Z3782⟩,⟨⟨Z625,(R Z5520 u96 96),Z625,Z625⟩,⟨(R u108 Z1853 108),Z6492,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2953 121),(R (R Z4784 u26 26) u90 90)⟩,⟨⟨Z973,Z5661,Z973,Z973⟩,⟨(R u108 Z2177 108),Z6737,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3205 126),(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨⟨(R u121 Z1274 121),Z5918,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2388 126),Z7041,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3500,Z5256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5303 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1388,Z6002,Z1388,Z1388⟩,⟨Z2507,Z7216,Z2507,Z2507⟩,Z3591⟩,⟨⟨(R u65 Z415 65),(R (R Z5402 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1723,Z6268,Z1723,Z1723⟩,⟨Z2743,Z7705,Z2743,Z2743⟩,Z3860⟩,⟨⟨(R u7 Z723 7),Z5580,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1930,(R Z6558 u28 28),Z1930,Z1930⟩,(R u57 Z3019 57),(R Z4832 u96 96)⟩,⟨⟨Z1076,Z5711,Z1076,Z1076⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6848,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R u126 Z3291 126),(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5332 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1464,Z6054,Z1464,Z1464⟩,⟨(R Z2607 u116 116),Z7277,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3649⟩,⟨⟨(R Z490 u90 90),(R Z5427 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1755,Z6400,Z1755,Z1755⟩,⟨Z2825,(R Z7774 u116 116),Z2825,Z2825⟩,Z3882⟩,⟨⟨(R u65 Z843 65),(R Z5606 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),Z6604,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071,Z4883⟩,⟨⟨Z1121,(R Z5749 u117 117),Z1121,Z1121⟩,⟨Z2313,Z6895,Z2313,Z2313⟩,Z3352,(R Z5186 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5353 u26 26) u90 90),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1553,Z6120,Z1553,Z1553⟩,⟨Z2655,(R Z7522 u28 28),Z2655,Z2655⟩,Z3739⟩,⟨⟨(R u108 Z576 108),(R Z5499 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u107 Z1799 107),Z6448,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u57 Z2939 57),(R Z4437 u96 96)⟩,⟨⟨(R Z915 u90 90),(R Z5642 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6666 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u62 Z3181 62),(R Z5072 u84 84)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5856,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u62 Z2356 62),(R Z6969 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3427,Z5227⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R Z5374 u26 26) u90 90),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1659,Z6202,Z1659,Z1659⟩,⟨Z2676,(R Z7594 u28 28),Z2676,Z2676⟩,Z3803⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z5525,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6502,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u121 Z2957 121),(R (R Z4788 u26 26) u90 90)⟩,⟨⟨Z980,Z5667,Z980,Z980⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6754 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R u126 Z3209 126),(R Z5110 u84 84)⟩,⟨⟨(R u121 Z1280 121),Z5956,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,(R Z7058 u28 28),Z2404,Z2404⟩,Z3506,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5270,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1359,Z5978,Z1359,Z1359⟩,⟨(R Z2427 u43 43),(R Z7126 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3524⟩,⟨⟨(R u7 Z335 7),(R (R Z5380 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1678 1),(R Z6226 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2722,Z7617,Z2722,Z2722⟩,Z3823⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z5544,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1893,Z6522,Z1893,Z1893⟩,(R u121 Z2962 121),(R (R Z4794 u26 26) u90 90)⟩,⟨⟨Z1023,Z5685,Z1023,Z1023⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6807,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3230,(R (R Z5119 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5316 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1393,(R Z6022 u116 116),Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R Z7228 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1735,Z6352,Z1735,Z1735⟩,⟨(R u62 Z2780 62),(R Z7734 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3866⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5588 u96 96),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1949,Z6570,Z1949,Z1949⟩,(R u57 Z3033 57),Z4838⟩,⟨⟨Z1088,Z5725,Z1088,Z1088⟩,⟨(R u108 Z2279 108),(R Z6883 u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3318,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5340 u26 26) u90 90) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1476,Z6068,Z1476,Z1476⟩,⟨Z2617,(R Z7322 u28 28),Z2617,Z2617⟩,Z3677⟩,⟨⟨(R Z515 u43 43),(R Z5437 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1760,(R Z6412 u28 28),Z1760,Z1760⟩,⟨(R (R Z2850 u23 23) u56 56),Z7820,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5625 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6624 u116 116),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u108 Z3107 108),Z4889⟩,⟨⟨Z1127,(R Z5819 u117 117),Z1127,Z1127⟩,⟨Z2326,Z6904,Z2326,Z2326⟩,Z3373,(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1566,Z6138,Z1566,Z1566⟩,⟨(R Z2660 u116 116),Z7546,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3760⟩,⟨⟨(R u108 Z587 108),(R Z5509 u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1822,Z6460,Z1822,Z1822⟩,(R u57 Z2946 57),(R Z4761 u84 84)⟩,⟨⟨(R Z940 u23 23),(R Z5652 u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2157 u44 44),Z6708,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 Z3198 126),(R (R (R Z5077 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),(R Z5871 u117 117),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u62 Z2365 62),(R (R Z6999 u28 28) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3447,(R Z5241 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1372,Z5988,Z1372,Z1372⟩,⟨(R u107 Z2439 107),(R Z7156 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3546⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u65 Z1695 65),Z6244,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2729,(R Z7665 u116 116),Z2729,Z2729⟩,Z3833⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5565,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1902,Z6532,Z1902,Z1902⟩,(R u62 (R u57 Z2966 57) 62),Z4799⟩,⟨⟨(R Z1046 u23 23),(R Z5694 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u107 Z2233 107),(R Z6827 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3234 u64 64),(R (R Z5125 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5322 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6032,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2556 u117 117),Z7241,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3620⟩,⟨⟨Z436,(R (R (R Z5414 u26 26) u90 90) u117 117),Z436,Z436⟩,⟨Z1744,(R Z6362 u28 28),Z1744,Z1744⟩,⟨(R u62 Z2792 62),(R Z7747 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩,⟨⟨Z811,(R Z5593 u96 96),Z811,Z811⟩,⟨Z1957,Z6580,Z1957,Z1957⟩,(R u121 Z3048 121),Z4849⟩,⟨⟨Z1103,(R Z5734 u117 117),Z1103,Z1103⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,Z3323,(R Z5171 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5345 u26 26) u90 90) u96 96),Z141,Z141⟩,⟨Z1490,Z6080,Z1490,Z1490⟩,⟨Z2623,Z7490,Z2623,Z2623⟩,Z3712⟩,⟨⟨(R u107 Z535 107),Z5444,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1764,Z6422,Z1764,Z1764⟩,⟨(R u87 Z2869 87),(R Z7832 u116 116),(R u87 Z2869 87),(R u87 Z2869 87)⟩,(R (R Z4287 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),(R Z5633 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2083,Z6642,Z2083,Z2083⟩,(R u62 (R u57 Z3125 57) 62),(R Z5059 u84 84)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5834 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2344,Z6910,Z2344,Z2344⟩,Z3385,(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u14 Z265 14),(R (R Z5365 u26 26) u90 90),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u87 Z1590 87),Z6168,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2664 u116 116),(R Z7578 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3776⟩,⟨⟨Z599,(R Z5515 u96 96),Z599,Z599⟩,⟨(R u108 Z1846 108),Z6472,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2950 121),(R Z4771 u96 96)⟩,⟨⟨(R u87 Z961 87),Z5657,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2171,Z6720,Z2171,Z2171⟩,(R u126 Z3202 126),(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨Z1235,Z5906,Z1235,Z1235⟩,⟨(R u126 Z2380 126),Z7021,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3469,Z5250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5299 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1379,Z5996,Z1379,Z1379⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z7205 u28 28),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3575⟩,⟨⟨(R u1 Z398 1),(R (R Z5398 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R Z6256 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,(R Z7688 u28 28),Z2738,Z2738⟩,Z3854⟩,⟨⟨(R u7 Z719 7),Z5576,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6540 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4822 u117 117)⟩,⟨⟨Z1054,Z5707,Z1054,Z1054⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6839 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3259,(R Z5130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5327 u26 26) u90 90) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1447,Z6046,Z1447,Z1447⟩,⟨Z2585,Z7266,Z2585,Z2585⟩,Z3644⟩,⟨⟨Z481,Z5424,Z481,Z481⟩,⟨Z1751,Z6390,Z1751,Z1751⟩,⟨(R u126 Z2815 126),(R (R Z7766 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3879⟩,⟨⟨(R u1 Z828 1),(R Z5598 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1975,(R Z6596 u116 116),Z1975,Z1975⟩,(R u121 (R u107 Z3058 107) 121),Z4858⟩,⟨⟨Z1113,Z5741,Z1113,Z1113⟩,⟨Z2306,Z6892,Z2306,Z2306⟩,Z3339,(R Z5177 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z5350 u26 26) u90 90) u96 96),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1499,Z6100,Z1499,Z1499⟩,⟨Z2635,Z7505,Z2635,Z2635⟩,Z3735⟩,⟨⟨Z548,Z5487,Z548,Z548⟩,⟨(R Z1789 u43 43),Z6440,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u120 (R u104 Z2924 104) 120),Z4313⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5638 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z6650,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3151 121) 126),(R Z5068 u84 84)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5846,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2348,Z6960,Z2348,Z2348⟩,Z3422,(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z5369 u26 26) u90 90) u117 117),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6192,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2670,(R Z7589 u28 28),Z2670,Z2670⟩,Z3783⟩,⟨⟨Z644,Z5521,Z644,Z644⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6494 u28 28),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u121 Z2954 121),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨Z974,Z5664,Z974,Z974⟩,⟨Z2187,(R Z6738 u28 28),Z2187,Z2187⟩,(R u126 Z3206 126),(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨⟨(R u121 Z1276 121),Z5930,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),Z7042,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5305,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,Z6004,Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R Z7217 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R Z5403 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1724,Z6272,Z1724,Z1724⟩,⟨Z2744,Z7712,Z2744,Z2744⟩,Z3861⟩,⟨⟨(R u7 Z725 7),(R Z5582 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1931,(R Z6560 u28 28),Z1931,Z1931⟩,(R u57 Z3020 57),(R Z4833 u96 96)⟩,⟨⟨Z1077,Z5712,Z1077,Z1077⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6849,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R u126 (R u120 Z3292 120) 126),(R (R Z5134 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5333 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1469 u30 30),Z6056,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2608 u116 116),Z7280,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3651⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5429,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1756,Z6402,Z1756,Z1756⟩,⟨Z2836,(R Z7780 u116 116),Z2836,Z2836⟩,Z3883⟩,⟨⟨(R u65 Z845 65),(R Z5609 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),Z6608,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3092 u44 44) u64 64),Z4884⟩,⟨⟨Z1123,Z5763,Z1123,Z1123⟩,⟨Z2316,Z6898,Z2316,Z2316⟩,Z3353,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R (R Z5355 u26 26) u90 90),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1554,Z6126,Z1554,Z1554⟩,⟨Z2656,(R Z7524 u28 28),Z2656,Z2656⟩,Z3741⟩,⟨⟨Z580,Z5502,Z580,Z580⟩,⟨(R u107 Z1805 107),Z6450,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2940 57),(R Z4465 u96 96)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5645 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6668 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u62 Z3191 62),(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨Z1182,(R Z5858 u117 117),Z1182,Z1182⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6975,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3428,Z5228⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5375 u26 26) u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u1 Z1663 1),Z6208,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R (R Z7595 u28 28) u116 116),Z2680,Z2680⟩,Z3805⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5526,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1871,Z6504,Z1871,Z1871⟩,(R u121 Z2958 121),(R (R Z4789 u26 26) u90 90)⟩,⟨⟨Z982,(R Z5668 u117 117),Z982,Z982⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6793,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R u126 Z3210 126),(R (R Z5111 u84 84) u117 117)⟩,⟨⟨(R Z1282 u90 90),Z5964,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2415,Z7096,Z2415,Z2415⟩,Z3517,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5273 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1363 u28 28),Z5980,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2428 107),(R Z7128 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3525⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z5381 u26 26) u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u65 Z1689 65),Z6230,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2723,Z7636,Z2723,Z2723⟩,Z3824⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5545,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1894,Z6524,Z1894,Z1894⟩,(R u121 Z2963 121),(R (R (R Z4795 u26 26) u90 90) u117 117)⟩,⟨⟨Z1032,Z5687,Z1032,Z1032⟩,⟨(R u107 Z2226 107),(R Z6808 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3231,(R (R Z5120 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5317 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1430,(R Z6024 u116 116),Z1430,Z1430⟩,⟨(R u121 Z2542 121),Z7231,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩,⟨⟨(R u65 Z428 65),(R (R Z5410 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1739,Z6354,Z1739,Z1739⟩,⟨(R u62 Z2781 62),(R (R Z7739 u28 28) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3868⟩,⟨⟨(R u16 Z775 16),(R Z5590 u96 96),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R Z1950 u40 40),Z6572,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u121 Z3045 121),Z4839⟩,⟨⟨Z1089,Z5726,Z1089,Z1089⟩,⟨(R u108 Z2281 108),Z6884,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3319,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5341 u26 26) u90 90) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1479,Z6070,Z1479,Z1479⟩,⟨Z2619,(R Z7353 u28 28),Z2619,Z2619⟩,Z3707⟩,⟨⟨(R Z518 u43 43),(R (R Z5439 u96 96) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1761,Z6416,Z1761,Z1761⟩,⟨(R u120 Z2856 120),(R Z7821 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5630 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6628,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u108 Z3116 108),Z4896⟩,⟨⟨Z1128,Z5821,Z1128,Z1128⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,Z3375,(R (R Z5197 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5361 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1574 u23 23),Z6144,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2661 u116 116),(R Z7550 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3762⟩,⟨⟨(R u108 Z588 108),(R Z5510 u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1828,Z6464,Z1828,Z1828⟩,(R u57 Z2947 57),(R Z4762 u84 84)⟩,⟨⟨(R Z942 u23 23),Z5653,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z2159 u44 44),(R Z6712 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z3199 126),(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z1206 u23 23) u56 56),Z5878,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7009,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3452,(R (R Z5243 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5293,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1373,(R Z5990 u28 28),Z1373,Z1373⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7178 u28 28),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3547⟩,⟨⟨Z387,(R (R Z5395 u26 26) u90 90),Z387,Z387⟩,⟨(R u65 Z1698 65),Z6248,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2731,Z7667,Z2731,Z2731⟩,Z3835⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5567,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6534 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4800 u96 96)⟩,⟨⟨(R Z1047 u23 23),Z5696,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u107 Z2241 107),(R Z6829 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3235 u64 64),(R (R Z5126 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6034,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2560,Z7242,Z2560,Z2560⟩,Z3632⟩,⟨⟨Z440,(R (R Z5417 u26 26) u90 90),Z440,Z440⟩,⟨Z1746,Z6368,Z1746,Z1746⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3876⟩,⟨⟨(R u1 Z814 1),(R (R Z5594 u96 96) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1963 104),Z6590,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3055 121),Z4854⟩,⟨⟨Z1104,Z5736,Z1104,Z1104⟩,⟨Z2297,Z6889,Z2297,Z2297⟩,Z3326,(R Z5172 u84 84)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5346 u26 26) u90 90) u96 96),Z162,Z162⟩,⟨Z1495,Z6090,Z1495,Z1495⟩,⟨Z2626,(R Z7491 u28 28),Z2626,Z2626⟩,Z3713⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5447,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1765,Z6424,Z1765,Z1765⟩,(R u120 (R u104 Z2912 104) 120),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z897,(R (R Z5634 u96 96) u117 117),Z897,Z897⟩,⟨(R u57 Z2089 57),Z6644,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3129 57) 62),(R Z5062 u84 84)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5838,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2345,Z6911,Z2345,Z2345⟩,Z3386,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z5366 u26 26) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1592,Z6172,Z1592,Z1592⟩,⟨Z2665,Z7581,Z2665,Z2665⟩,Z3778⟩,⟨⟨(R u14 Z609 14),(R (R Z5517 u96 96) u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6484,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u121 Z2951 121),Z4774⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5658,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 Z2173 108),(R Z6729 u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u126 Z3203 126),(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨(R u57 Z1248 57),Z5910,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2382 126),(R Z7036 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3491,Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1381,Z5998,Z1381,Z1381⟩,⟨(R u108 (R u104 Z2491 104) 108),Z7208,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3579⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1706,Z6260,Z1706,Z1706⟩,⟨Z2740,(R Z7690 u28 28),Z2740,Z2740⟩,Z3858⟩,⟨⟨(R u7 Z720 7),(R Z5577 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6542 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 (R u121 Z2997 121) 126),Z4825⟩,⟨⟨(R u87 Z1060 87),Z5709,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3260,(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5328 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1459,Z6048,Z1459,Z1459⟩,⟨Z2586,Z7272,Z2586,Z2586⟩,Z3645⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5425,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1752,Z6392,Z1752,Z1752⟩,⟨(R u126 Z2816 126),(R (R Z7768 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩,⟨⟨(R u1 Z830 1),(R Z5601 u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1990 7),Z6600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121),Z4881⟩,⟨⟨Z1114,(R Z5743 u117 117),Z1114,Z1114⟩,⟨Z2308,Z6893,Z2308,Z2308⟩,Z3341,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R (R Z5351 u26 26) u90 90) u96 96),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u126 Z1535 126),Z6104,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2651,(R Z7512 u28 28),Z2651,Z2651⟩,Z3737⟩,⟨⟨(R u16 Z551 16),Z5492,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R Z1790 u43 43),(R Z6442 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u120 (R Z2926 u116 116) 120),(R Z4369 u96 96)⟩,⟨⟨(R Z913 u84 84),(R (R Z5639 u96 96) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2117 121),Z6652,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5848 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u62 Z2351 62),(R Z6961 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3424,Z5210⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z5371 u26 26) u90 90),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u16 Z1614 16),(R Z6194 u28 28),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2674,(R Z7590 u28 28),Z2674,Z2674⟩,Z3789⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z5522,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R u104 Z1857 104),Z6498,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z2955 121),(R (R (R Z4786 u26 26) u90 90) u96 96)⟩,⟨⟨Z976,Z5665,Z976,Z976⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6742,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R u126 Z3207 126),(R Z5096 u84 84)⟩,⟨⟨(R u121 Z1277 121),Z5942,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2396 u78 78),(R Z7043 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3503,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5308 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1390,Z6008,Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z7225 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1726,Z6284,Z1726,Z1726⟩,⟨Z2745,(R Z7716 u116 116),Z2745,Z2745⟩,Z3862⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5583 u117 117),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1934,(R (R Z6562 u28 28) u116 116),Z1934,Z1934⟩,(R u57 Z3022 57),(R (R Z4834 u96 96) u117 117)⟩,⟨⟨Z1079,(R Z5713 u117 117),Z1079,Z1079⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6854 u116 116),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,(R u126 Z3293 126),(R Z5137 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5334 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1470 u30 30),Z6058,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2611,(R Z7281 u116 116),Z2611,Z2611⟩,Z3663⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5430,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1757,Z6404,Z1757,Z1757⟩,⟨Z2839,Z7802,Z2839,Z2839⟩,Z3885⟩,⟨⟨(R u65 Z847 65),(R Z5610 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),Z6618,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3093 u28 28) u64 64),(R Z4885 u117 117)⟩,⟨⟨Z1124,Z5777,Z1124,Z1124⟩,⟨Z2318,(R Z6899 u116 116),Z2318,Z2318⟩,Z3355,(R Z5192 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5356 u26 26) u90 90),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1557,Z6128,Z1557,Z1557⟩,⟨Z2657,(R Z7525 u28 28),Z2657,Z2657⟩,Z3754⟩,⟨⟨(R u108 Z581 108),(R Z5504 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6452,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z2941 57),(R Z4751 u84 84)⟩,⟨⟨Z917,(R Z5646 u96 96),Z917,Z917⟩,⟨(R u121 Z2126 121),Z6672,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z5074 u26 26) u84 84) u90 90)⟩,⟨⟨Z1193,(R Z5859 u117 117),Z1193,Z1193⟩,⟨(R u62 Z2360 62),(R Z6990 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3443,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5376 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1666 1),Z6212,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2681,(R Z7596 u28 28),Z2681,Z2681⟩,Z3806⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5530,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1879,Z6506,Z1879,Z1879⟩,(R u121 Z2959 121),(R (R Z4791 u26 26) u90 90)⟩,⟨⟨Z983,Z5670,Z983,Z983⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6795,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3211,(R Z5113 u84 84)⟩,⟨⟨Z1341,Z5968,Z1341,Z1341⟩,⟨Z2417,(R Z7097 u28 28),Z2417,Z2417⟩,Z3519,(R Z5264 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23904 ok23904)
