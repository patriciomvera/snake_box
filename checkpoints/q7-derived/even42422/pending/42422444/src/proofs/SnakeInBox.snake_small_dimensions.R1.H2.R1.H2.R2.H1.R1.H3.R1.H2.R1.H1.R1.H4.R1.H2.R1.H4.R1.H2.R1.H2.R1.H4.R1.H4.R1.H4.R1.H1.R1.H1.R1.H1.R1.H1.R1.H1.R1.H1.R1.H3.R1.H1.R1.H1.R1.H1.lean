import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s25708 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134700107071508) (lf 155653) (lf 155653)) (node (lf 4362477613) (lf 666609715362562060) (lf 4362477613) (lf 4362477613)) (lf 6510338139) (lf 3539285)) (node (node (lf 3288473613) (lf 138001058660388) (lf 3288473613) (lf 3288473613)) (node (lf 1153027620231151792) (lf 936849887898239002) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1108016365787996386) (lf 123158724870216)) (node (node (lf 103914386186389) (lf 138002266783818) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535388921869) (lf 1071957877793341482) (lf 44535388921869) (lf 44535388921869)) (lf 2056419) (lf 136350985551916)) (node (node (lf 7046750245) (lf 828744803935240200) (lf 7046750245) (lf 7046750245)) (node (lf 12544200349672429731860) (lf 8781695136252470034526) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3162383) (lf 1130485978969063432))) (node (node (node (lf 4630585349) (lf 137998776172566) (lf 4630585349) (lf 4630585349)) (node (lf 12819308711) (lf 7969759128750899150860) (lf 12819308711) (lf 12819308711)) (lf 53332690018337) (lf 3408231)) (node (node (lf 1543675923) (lf 1103478676869480486) (lf 1543675923) (lf 1543675923)) (node (lf 97926681079912863791333380) (lf 6494001601647080685604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835916005) (lf 126458870415456)) (node (node (lf 6375596055) (lf 1130525565012131902) (lf 6375596055) (lf 6375596055)) (node (lf 5436465223) (lf 936853188446388286) (lf 5436465223) (lf 5436465223)) (lf 25233924184) (lf 123158724870216)) (node (node (lf 11678351531) (lf 7969741112153366380552) (lf 11678351531) (lf 11678351531)) (lf 6510288981) (lf 3195163) (lf 134699301765128))) (node (node (node (lf 9664798852) (lf 1130507970409906202) (lf 9664798852) (lf 9664798852)) (node (lf 16711688377) (lf 1044916484389994516) (lf 16711688377) (lf 16711688377)) (lf 843875) (lf 3187075)) (node (node (lf 117108525670533) (lf 1103478677137915946) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933703852101) (lf 936849888569327652) (lf 48933703852101) (lf 48933703852101)) (lf 1630363545496207402) (lf 8265060165114212745244)) (node (node (lf 2885984291) (lf 138003205521478) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 972891881070067792) (lf 1712209) (lf 1712209)) (lf 2105589) (lf 123158993305676)) (node (node (lf 130304007577741) (lf 999900281473581064) (lf 130304007577741) (lf 130304007577741)) (lf 136354006204616) (lf 3473717) (lf 1130484879725854732))) (node (node (node (lf 918820095555379332) (lf 16844881952) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105565935485086) (lf 828752501456273430) (lf 105565935485086) (lf 105565935485086)) (lf 9003074085041039229092) (lf 123155772080156)) (node (node (lf 6107127827) (lf 138000521003056) (lf 6107127827) (lf 6107127827)) (node (lf 127557845983368) (lf 936849888703545382) (lf 127557845983368) (lf 127557845983368)) (lf 16040902830) (lf 126454307012636)) (node (node (lf 6778363941) (lf 1130534362313244752) (lf 6778363941) (lf 6778363941)) (node (lf 1008921229322158224) (lf 122052099489860) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195139) (lf 123159932829786)) (node (node (lf 7449468971) (lf 8191291192222633558024) (lf 7449468971) (lf 7449468971)) (lf 1126021967331868874) (lf 3162439) (lf 1103509461450686476)))) (node (node (node (node (lf 1161964990027153412) (lf 1103509461987557396) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 864788446912544912) (lf 8191020978444014092300) (lf 864788446912544912) (lf 864788446912544912)) (lf 778331) (lf 3391835)) (node (node (lf 5435957257) (lf 137999715696676) (lf 5435957257) (lf 5435957257)) (node (lf 4765294659) (lf 12348604448) (lf 4765294659) (lf 4765294659)) (lf 1108016365787996326) (lf 116561923440716)) (node (node (lf 103364630364300) (lf 138003608961118) (lf 103364630364300) (lf 103364630364300)) (node (lf 44535388872717) (lf 936849889374634032) (lf 44535388872717) (lf 44535388872717)) (lf 1859763) (lf 119859653066816)) (node (node (lf 3288637449) (lf 74771488571400) (lf 3288637449) (lf 3288637449)) (lf 1098997070630109332) (lf 3293455) (lf 1103472077786349576))) (node (node (node (lf 4630683653) (lf 1103496267982045206) (lf 4630683653) (lf 4630683653)) (node (lf 12819259559) (lf 8560081960708442816524) (lf 12819259559) (lf 12819259559)) (lf 12986944728738600517712) (lf 3285391)) (node (node (lf 10403094675) (lf 1130507971215212582) (lf 10403094675) (lf 10403094675)) (node (lf 12027736546106405347394) (lf 8560036937906308562980) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 136355080093924) (lf 2031736)) (node (node (lf 14966579355) (lf 16844898372) (lf 14966579355) (lf 14966579355)) (node (lf 6375989323) (lf 114361557975108) (lf 6375989323) (lf 6375989323)) (lf 141303956054201) (lf 9150611991234194735176)) (node (node (lf 26941055131685) (lf 828755799051681800) (lf 26941055131685) (lf 26941055131685)) (lf 8120967257) (lf 3244321) (lf 1130514566271811592))) (node (node (node (lf 1155085) (lf 1130517866014703642) (lf 1155085) (lf 1155085)) (node (lf 21072691226) (lf 828759098391920660) (lf 21072691226) (lf 21072691226)) (lf 15369789603) (lf 3416479)) (node (node (lf 116558232961156) (lf 138000118349866) (lf 116558232961156) (lf 116558232961156)) (node (lf 48933166948361) (lf 999889283538518052) (lf 48933166948361) (lf 48933166948361)) (lf 893005) (lf 8486457122796149047324)) (node (node (lf 12013838499) (lf 134706147213382) (lf 12013838499) (lf 12013838499)) (node (lf 12396644407632502259728) (lf 1044953873154637912) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007229) (lf 8412697198885266473044)) (node (node (lf 8707709976289488486564) (lf 855758700689211400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 52233044189259) (lf 3391803) (lf 1103473177566429196))) (node (node (node (lf 385041) (lf 138002668584992) (lf 385041) (lf 385041)) (node (lf 175926223028256) (lf 936849887629803542) (lf 175926223028256) (lf 175926223028256)) (lf 1892455) (lf 105564659515436)) (node (node (lf 86871888846994) (lf 1103496269726875696) (lf 86871888846994) (lf 86871888846994)) (node (lf 12175256455500821782594) (lf 1071957877524906022) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 131407076245678) (lf 8043699245025388494892)) (node (node (lf 125355869642914) (lf 1130534362850115672) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107603027) (lf 1044949469739221060) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 125359358771296)) (node (node (lf 11879702699) (lf 8781650052977196253192) (lf 11879702699) (lf 11879702699)) (lf 6510321755) (lf 3342663) (lf 134700106776596)))) (node (node (node (node (lf 1335443) (lf 1130493676490096662) (lf 1335443) (lf 1335443)) (node (lf 105564995944592) (lf 101164465258508) (lf 105564995944592) (lf 105564995944592)) (lf 123160269373646) (lf 3408225)) (node (node (lf 9731940489) (lf 1130517866685792292) (lf 9731940489) (lf 9731940489)) (node (lf 14161633475) (lf 127555697704992) (lf 14161633475) (lf 14161633475)) (lf 57731273498697) (lf 123159530176596)) (node (node (lf 2214846491) (lf 134702925643838) (lf 2214846491) (lf 2214846491)) (node (lf 130306155323533) (lf 1071957878195994672) (lf 130306155323533) (lf 130306155323533)) (lf 2007269) (lf 136352327729216)) (node (node (lf 1333122667527847972) (lf 6493992579054663139336) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 6376071191) (lf 3227925) (lf 1103475376321282056))) (node (node (node (lf 11074084997) (lf 1103509462121775126) (lf 11074084997) (lf 11074084997)) (node (lf 16577454231) (lf 1044936278015803404) (lf 16577454231) (lf 16577454231)) (lf 141302345441489) (lf 3424627)) (node (node (lf 12013723795) (lf 137999849930790) (lf 12013723795) (lf 12013723795)) (node (lf 57729259987013) (lf 8560054952304818077732) (lf 57729259987013) (lf 57729259987013)) (lf 136355080077512) (lf 8412490002516081475612)) (node (node (lf 999903581552459926) (lf 134704670638148) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7449862223) (lf 130854232637508) (lf 7449862223) (lf 7449862223)) (lf 9445854497302812229816) (lf 8486457149184428113996)) (node (node (lf 11068532859376786292772) (lf 7969786148149640167432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 66526963769417) (lf 3309863) (lf 1130522262853320712))) (node (node (node (lf 95118293082253) (lf 134701180551200) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992669) (lf 936849887495585812) (lf 12684992669) (lf 12684992669)) (lf 1876069) (lf 3359103)) (node (node (lf 152834129715218) (lf 1130525563669954602) (lf 152834129715218) (lf 152834129715218)) (node (lf 57729796874249) (lf 828755801064947750) (lf 57729796874249) (lf 57729796874249)) (lf 15906676941) (lf 8412697168098940895260)) (node (node (lf 15235080355) (lf 1130525565817438282) (lf 15235080355) (lf 15235080355)) (node (lf 123709085556937) (lf 104458302816318) (lf 123709085556937) (lf 123709085556937)) (lf 25636487262) (lf 123159530176596)) (node (node (lf 8707709976289488437388) (lf 936823494653018120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 50033349713947) (lf 3408193) (lf 138001058463756))) (node (node (node (lf 1695889) (lf 134705744511008) (lf 1695889) (lf 1695889)) (node (lf 106115691389105) (lf 7969849206241004863510) (lf 106115691389105) (lf 106115691389105)) (lf 61029808136231) (lf 1409068)) (node (node (lf 119857371898002) (lf 1103509463866605616) (lf 119857371898002) (lf 119857371898002)) (node (lf 981897982156300482) (lf 8781695105466144456742) (lf 981897982156300482) (lf 981897982156300482)) (lf 2056437) (lf 8265123224305089069100)) (node (node (lf 1368103) (lf 5460866824533992112136) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 999913472794427462) (lf 14295916691) (lf 14295916691)) (lf 3211529) (lf 126459138850916)) (node (node (lf 11745452199) (lf 666609712812425228) (lf 11745452199) (lf 11745452199)) (lf 6510321749) (lf 3211601) (lf 1130494775867523092)))) (node (node (node (node (lf 1089541) (lf 1130500273559961622) (lf 1089541) (lf 1089541)) (node (lf 2523156) (lf 8560027917512914272268) (lf 2523156) (lf 2523156)) (lf 123160269275294) (lf 3375461)) (node (node (lf 14026940553) (lf 1103509463061299236) (lf 14026940553) (lf 14026940553)) (node (lf 55530505183301) (lf 118753161953312) (lf 55530505183301) (lf 55530505183301)) (lf 66527500738633) (lf 123159932829786)) (node (node (lf 2080595991) (lf 1130514569895690302) (lf 2080595991) (lf 2080595991)) (node (lf 129756131049612) (lf 1044931877553094704) (lf 129756131049612) (lf 129756131049612)) (lf 2023655) (lf 112163608428616)) (node (node (lf 368683) (lf 8560027915313891016712) (lf 368683) (lf 368683)) (lf 6375923735) (lf 3227927) (lf 134702523547656))) (node (node (node (lf 738671712145571973) (lf 1130494776270176282) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1107989974287270038) (lf 738671705165398036) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 140752589619408) (lf 3424633)) (node (node (lf 1220629) (lf 1130525563401519142) (lf 1220629) (lf 1220629)) (node (lf 44535120453641) (lf 8560081973902582349860) (lf 44535120453641) (lf 44535120453641)) (lf 7449894987) (lf 7527172387765978988572)) (node (node (lf 10625756950164884652048) (lf 138002265882694) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14966972619) (lf 122058139484230) (lf 14966972619) (lf 14966972619)) (lf 25502253148) (lf 8486484170782192386124)) (node (node (lf 95119232770189) (lf 101164197134344) (lf 95119232770189) (lf 95119232770189)) (lf 136904298930377) (lf 3309873) (lf 1130531058946473992))) (node (node (node (lf 112710479093893) (lf 134701985955872) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362592303) (lf 7969930269934786052116) (lf 4362592303) (lf 4362592303)) (lf 13134568226422340206628) (lf 3506559)) (node (node (lf 1946378259) (lf 138001058758704) (lf 1946378259) (lf 1946378259)) (node (lf 128107132035209) (lf 855785095410728998) (lf 128107132035209) (lf 128107132035209)) (lf 909415) (lf 8412724189696705167388)) (node (node (lf 1351717) (lf 1130525566220091472) (lf 1351717) (lf 1351717)) (node (lf 1008921229322191048) (lf 1044939574134489150) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249018049) (lf 126458065109076)) (node (node (lf 4228259887) (lf 972852292208869384) (lf 4228259887) (lf 4228259887)) (lf 122610245066955) (lf 3178821) (lf 137998105100300))) (node (node (node (lf 113261375897744) (lf 1130496975964553252) (lf 113261375897744) (lf 113261375897744)) (node (lf 141300197695665) (lf 828753601236353050) (lf 141300197695665) (lf 141300197695665)) (lf 135805726957799) (lf 126456722931776)) (node (node (lf 51129505521691) (lf 138001461477438) (lf 51129505521691) (lf 51129505521691)) (node (lf 119860593516738) (lf 101166478819370) (lf 119860593516738) (lf 119860593516738)) (lf 2056439) (lf 123156845821996)) (node (node (lf 15503581351) (lf 8559919828922833928200) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 1044957166320730182) (lf 46734814781461) (lf 46734814781461)) (lf 3178765) (lf 1130480481410842632)) (node (node (lf 16040452263) (lf 6493920523659648335884) (lf 16040452263) (lf 16040452263)) (lf 6241820701) (lf 3375445) (lf 134702523645972))))) (node (node (node (node (node (lf 548869) (lf 1130514567077117972) (lf 548869) (lf 548869)) (node (lf 11215908654132681342992) (lf 7453151215494289850380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510338139) (lf 3359063)) (node (node (lf 5435957261) (lf 1103486373316771876) (lf 5435957261) (lf 5435957261)) (node (lf 1153027620231119024) (lf 101166075904032) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9076870068535266394278) (lf 125357748158536)) (node (node (lf 103914386137229) (lf 134704134553680) (lf 103914386137229) (lf 103914386137229)) (node (lf 42336231399437) (lf 855785096081817648) (lf 42336231399437) (lf 42336231399437)) (lf 2056403) (lf 8265060184905422045248)) (node (node (lf 3288653833) (lf 828747002958528520) (lf 3288653833) (lf 3288653833)) (lf 12544200348022960848916) (lf 3211535) (lf 1130488177992351752))) (node (node (node (lf 1409392645) (lf 134700241305622) (lf 1409392645) (lf 1409392645)) (node (lf 12819308695) (lf 8560054939110678544396) (lf 12819308695) (lf 12819308695)) (lf 53332689952801) (lf 3457383)) (node (node (lf 1812111379) (lf 1130500274633703462) (lf 1812111379) (lf 1812111379)) (node (lf 97926681115941660810297348) (lf 828753601907441700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108608659657) (lf 1835104)) (node (node (lf 6375858207) (lf 1130531062570352702) (lf 6375858207) (lf 6375858207)) (node (lf 6376005711) (lf 972881985465417790) (lf 6376005711) (lf 6376005711)) (lf 206716307046488) (lf 9150593976835685220424)) (node (node (lf 11544125602) (lf 8191102041038283653128) (lf 11544125602) (lf 11544125602)) (lf 5973385289) (lf 3244315) (lf 137997836648456))) (node (node (node (lf 109960827576452) (lf 137999044608026) (lf 109960827576452) (lf 109960827576452)) (node (lf 16644571321) (lf 828752501322055700) (lf 16644571321) (lf 16644571321)) (lf 6913024035) (lf 3219847)) (node (node (lf 85771907383428) (lf 1130500274902138922) (lf 85771907383428) (lf 85771907383428)) (node (lf 57729796874309) (lf 972878685588357156) (lf 57729796874309) (lf 57729796874309)) (lf 1630362445313294378) (lf 8486421093999130017820)) (node (node (lf 2886000675) (lf 134705073340486) (lf 2886000675) (lf 2886000675)) (node (lf 53331750395977) (lf 999913478834339920) (lf 53331750395977) (lf 53331750395977)) (lf 2105581) (lf 125358016593996)) (node (node (lf 103915460010125) (lf 1044936277747367944) (lf 103915460010125) (lf 103915460010125)) (lf 136354476007624) (lf 3506485) (lf 1130488178260787212))) (node (node (node (lf 918828891648401540) (lf 16844898336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1581121) (lf 828753600967917590) (lf 1581121) (lf 1581121)) (lf 1099005867797004452) (lf 125354795368476)) (node (node (lf 10404368998033204142098) (lf 134701986136112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1663051) (lf 972878685722574886) (lf 1663051) (lf 1663051)) (lf 131407076245678) (lf 136349911810076)) (node (node (lf 125905692565667) (lf 1103503968992739416) (lf 125905692565667) (lf 125905692565667)) (node (lf 1008921229187940496) (lf 127550328717380) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3219847) (lf 9150593986731289870426)) (node (node (lf 4228243495) (lf 8560226073697495678984) (lf 4228243495) (lf 4228243495)) (lf 1126021967331868826) (lf 3211591) (lf 1103512759985618956)))) (node (node (node (node (lf 1204357) (lf 1130531059751780372) (lf 1204357) (lf 1204357)) (node (lf 105564995961004) (lf 8559955859918876213260) (lf 105564995961004) (lf 105564995961004)) (lf 778319) (lf 3440987)) (node (node (lf 3288604689) (lf 134701180829732) (lf 3288604689) (lf 3288604689)) (node (lf 5033730115) (lf 114361557975072) (lf 5033730115) (lf 5033730115)) (lf 1108016365720846502) (lf 125358016593996)) (node (node (lf 846763051944411276) (lf 134705745166440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 130306155323595) (lf 972878686393663536) (lf 130306155323595) (lf 130306155323595)) (lf 1728691) (lf 123158187999296)) (node (node (lf 7046832165) (lf 972852292208558088) (lf 7046832165) (lf 7046832165)) (lf 134154714497172) (lf 3326223) (lf 1130493675550572552))) (node (node (node (lf 4630814725) (lf 1130517865746268182) (lf 4630814725) (lf 4630814725)) (node (lf 12819259543) (lf 101164465553420) (lf 12819259543) (lf 12819259543)) (lf 12986944728738600517664) (lf 3482023)) (node (node (lf 12013707411) (lf 134701315031078) (lf 12013707411) (lf 12013707411)) (node (lf 1646665) (lf 8781397866791225835556) (lf 1646665) (lf 1646665)) (lf 128108541542600) (lf 7527046286976412385308)) (node (node (lf 12819095703) (lf 134703730999364) (lf 12819095703) (lf 12819095703)) (node (lf 7449731147) (lf 118759604551748) (lf 7449731147) (lf 7449731147)) (lf 136904835801273) (lf 126457259802696)) (node (node (lf 26941055131661) (lf 828759097586614280) (lf 26941055131661) (lf 26941055131661)) (lf 8120901705) (lf 3277089) (lf 1103496267042521096))) (node (node (node (lf 9887652997286160605188) (lf 1130525562596212762) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 21072527386) (lf 7969786154746709934100) (lf 21072527386) (lf 21072527386)) (lf 15504007363) (lf 3441021)) (node (node (lf 954848892909928580) (lf 138000118366250) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57729259970569) (lf 8191327236412815376420) (lf 57729259970569) (lf 57729259970569)) (lf 892973) (lf 116558702215196)) (node (node (lf 15235063971) (lf 138004682096710) (lf 15235063971) (lf 15235063971)) (node (lf 114912858317001) (lf 1071975470918910040) (lf 114912858317001) (lf 114912858317001)) (lf 1941693) (lf 119860995244116)) (node (node (lf 8707655931444491223180) (lf 8191210127429340741640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 51133398212635) (lf 3440955) (lf 1130494775330652172))) (node (node (node (lf 1216014783430770704) (lf 134704670638112) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 175926222913568) (lf 999900282413105174) (lf 175926222913568) (lf 175926222913568)) (lf 61029942616135) (lf 116559775957036)) (node (node (lf 981871590655615122) (lf 1130517867491098672) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 120410416455883) (lf 8191327237512327004198) (lf 120410416455883) (lf 120410416455883)) (lf 811091) (lf 8265060173910305767468)) (node (node (lf 1026915284114751620) (lf 1103509466953613406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 745555) (lf 1044953867785797700) (lf 745555) (lf 745555)) (lf 3350935) (lf 9150612004428334268512)) (node (node (lf 11879702695) (lf 8781695088973470040072) (lf 11879702695) (lf 11879702695)) (lf 6241869909) (lf 3162443) (lf 137998641659924)))) (node (node (node (node (lf 1597587) (lf 1130494776001740822) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 6125057699778824273932) (lf 1466531) (lf 1466531)) (lf 1008928926708908190) (lf 3440993)) (node (node (lf 11879456909) (lf 1103500666968145956) (lf 11879456909) (lf 11879456909)) (node (lf 15235375299) (lf 4698177568) (lf 15235375299) (lf 15235375299)) (lf 7047274597) (lf 125358553464916)) (node (node (lf 2214846487) (lf 138001460527166) (lf 2214846487) (lf 2214846487)) (node (lf 129756332400842) (lf 96761721421872) (lf 129756332400842) (lf 129756332400842)) (lf 2007253) (lf 7822338331533634011208)) (node (node (lf 1333122667527847944) (lf 828752500516749320) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 5973270551) (lf 3326229) (lf 1130496974085505032))) (node (node (node (lf 10000375941) (lf 1130534358420930582) (lf 10000375941) (lf 10000375941)) (node (lf 16577257623) (lf 1071957875780075532) (lf 16577257623) (lf 16577257623)) (lf 123709958062288) (lf 3252619)) (node (node (lf 14161207443) (lf 1130514568285077542) (lf 14161207443) (lf 14161207443)) (node (lf 40136939708425) (lf 828759099465662500) (lf 40136939708425) (lf 40136939708425)) (lf 7449976907) (lf 94568469331996)) (node (node (lf 53330676293663) (lf 134705073340484) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027448523) (lf 111063023042630) (lf 14027448523) (lf 14027448523)) (lf 9187586568371679461560) (lf 116561923440716)) (node (node (lf 97318390292645) (lf 8560081958509419560968) (lf 97318390292645) (lf 97318390292645)) (lf 123709622493385) (lf 3457321) (lf 1103503963624030216))) (node (node (node (lf 112710479126669) (lf 137999715434528) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564735) (lf 999900282278887444) (lf 1564735) (lf 1564735)) (lf 59930430971973) (lf 3383707)) (node (node (lf 10671546515) (lf 1130531061228175402) (lf 10671546515) (lf 10671546515)) (node (lf 57730333745161) (lf 828759099599880230) (lf 57730333745161) (lf 57730333745161)) (lf 15906676909) (lf 8486484144393913319452)) (node (node (lf 12013887651) (lf 1130534361910591562) (lf 12013887651) (lf 12013887651)) (node (lf 114912724066449) (lf 1044939574134472766) (lf 114912724066449) (lf 114912724066449)) (lf 25636487230) (lf 9150593983432754987092)) (node (node (lf 1433647) (lf 972852292208853000) (lf 1433647) (lf 1433647)) (lf 12765570287955625001034) (lf 3440961) (lf 1130507969470382092))) (node (node (node (lf 1433759) (lf 138004682096672) (lf 1433759) (lf 1433759)) (node (lf 141300197744825) (lf 8191210135125922136086) (lf 141300197744825) (lf 141300197744825)) (lf 13208364209916567371846) (lf 136350985551916)) (node (node (lf 1286173) (lf 1130531061630828592) (lf 1286173) (lf 1286173)) (node (lf 113263389532354) (lf 828759099868315690) (lf 113263389532354) (lf 113263389532354)) (lf 2007267) (lf 8486484153190006341676)) (node (node (lf 1324114368627269666) (lf 6051162634893771505672) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14698569875) (lf 1044949469739221062) (lf 14698569875) (lf 14698569875)) (lf 3227913) (lf 136354743648356)) (node (node (lf 12819226795) (lf 6051198665889813790732) (lf 12819226795) (lf 12819226795)) (lf 6510321741) (lf 3244369) (lf 1130496974890811412)))) (node (node (node (node (lf 872488965) (lf 138001058545686) (lf 872488965) (lf 872488965)) (node (lf 20669825044) (lf 828753600296828940) (lf 20669825044) (lf 20669825044)) (lf 122610177917086) (lf 3391845)) (node (node (lf 14027202705) (lf 1103512761596231716) (lf 14027202705) (lf 14027202705)) (node (lf 55531042054213) (lf 127550328717344) (lf 55531042054213) (lf 55531042054213)) (lf 8121032805) (lf 125358956118106)) (node (node (lf 4228112411) (lf 1103496270666399806) (lf 4228112411) (lf 4228112411)) (node (lf 129756332400780) (lf 8191327243009885143088) (lf 129756332400780) (lf 129756332400780)) (lf 2039929) (lf 8265096218100487585864)) (node (node (lf 385067) (lf 8781388844198808289288) (lf 385067) (lf 385067)) (lf 1540282755513466950) (lf 3277079) (lf 138001058430984))) (node (node (node (lf 1122313) (lf 1130496975293464602) (lf 1122313) (lf 1122313)) (node (lf 1107986675349635222) (lf 747678904554356756) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 6913040483) (lf 3449251)) (node (node (lf 5704491029) (lf 1103509463195516966) (lf 5704491029) (lf 5704491029)) (node (lf 57730333745223) (lf 855785095276511268) (lf 57730333745223) (lf 57730333745223)) (lf 7449894955) (lf 8043681221830785957916)) (node (node (lf 87046201075363972919820304) (lf 134704133701702) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 16040714443) (lf 127555697705030) (lf 16040714443) (lf 16040714443)) (lf 2105595) (lf 119860458373196)) (node (node (lf 103915728511141) (lf 909828288926007304) (lf 103915728511141) (lf 103915728511141)) (lf 1117015867454554312) (lf 3375413) (lf 1103512759717183496))) (node (node (node (lf 112711552835717) (lf 138000520839200) (lf 112711552835717) (lf 112711552835717)) (node (lf 516143) (lf 8560262109091584475156) (lf 516143) (lf 516143)) (lf 13134550210374361710628) (lf 3539327)) (node (node (lf 50029725442067) (lf 1103486374122078256) (lf 50029725442067) (lf 50029725442067)) (node (lf 128107668906121) (lf 101166210383910) (lf 128107668906121) (lf 128107668906121)) (lf 909391) (lf 123155772080156)) (node (node (lf 368677) (lf 1103509466014089296) (lf 368677) (lf 368677)) (node (lf 8265082710607389065360) (lf 8191327250706466537534) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17248821441) (lf 136353669906516)) (node (node (lf 7449485359) (lf 999873890375745544) (lf 7449485359) (lf 7449485359)) (lf 122610245066907) (lf 3195205) (lf 1130514566540247052))) (node (node (node (lf 1187857) (lf 1103478676735262756) (lf 1187857) (lf 1187857)) (node (lf 869299194305118384) (lf 828759098794573850) (lf 869299194305118384) (lf 869299194305118384)) (lf 131407277777063) (lf 1572928)) (node (node (lf 15944730714125) (lf 16443179076) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 101166478835754) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 125355869110316)) (node (node (lf 126455515504802) (lf 666607513789169672) (lf 126455515504802) (lf 126455515504802)) (node (lf 51133264076869) (lf 8191327260602071187536) (lf 51133264076869) (lf 51133264076869)) (lf 3195149) (lf 1103463281693196296)) (node (node (lf 16040583343) (lf 828743704692031500) (lf 16040583343) (lf 16040583343)) (lf 6241755165) (lf 3391829) (lf 138001058529300))))) (node (node (node (node (node (lf 548883) (lf 1103500665894404116) (lf 548883) (lf 548883)) (node (lf 106114751783085) (lf 7674512144379207122956) (lf 106114751783085) (lf 106114751783085)) (lf 794719) (lf 3490135)) (node (node (lf 2214731785) (lf 1130507971080994852) (lf 2214731785) (lf 2214731785)) (node (lf 1153027620096901296) (lf 101166210138144) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1071984270166999206) (lf 1638472)) (node (node (lf 86321998758028) (lf 138002669437008) (lf 86321998758028) (lf 86321998758028)) (node (lf 51132727140421) (lf 101166881472560) (lf 51132727140421) (lf 51132727140421)) (lf 2056371) (lf 116561118134336)) (node (node (lf 7046832167) (lf 101164196823048) (lf 7046832167) (lf 7046832167)) (lf 119311307530389) (lf 3244303) (lf 134699301470216))) (node (node (node (lf 2483134469) (lf 137998776188950) (lf 2483134469) (lf 2483134469)) (node (lf 16577454265) (lf 828759097855049740) (lf 16577454265) (lf 16577454265)) (lf 53332555735073) (lf 3359083)) (node (node (lf 1812127763) (lf 134702523793446) (lf 1812127763) (lf 1812127763)) (node (lf 97926681115943860034904068) (lf 7969741127546529169444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 136904835915977) (lf 1867876)) (node (node (lf 10671579287) (lf 1130534361105285182) (lf 10671579287) (lf 10671579287)) (node (lf 7449747535) (lf 12348604484) (lf 7449747535) (lf 7449747535)) (lf 141303956185305) (lf 8486529204579442917448)) (node (node (lf 11678343330) (lf 8560036922513145774088) (lf 11678343330) (lf 11678343330)) (lf 8120901717) (lf 3178785) (lf 134699301781512))) (node (node (node (lf 13422895236) (lf 137999044624410) (lf 13422895236) (lf 13422895236)) (node (lf 4228210715) (lf 7969732111551181389844) (lf 4228210715) (lf 4228210715)) (lf 15504023779) (lf 3375485)) (node (node (lf 954848892909928580) (lf 138001058709546) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 44535120437257) (lf 999900283352629284) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 112160655638556)) (node (node (lf 11208532131) (lf 138003608223814) (lf 11208532131) (lf 11208532131)) (node (lf 101553310987325458780586000) (lf 1044949475108126800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105533) (lf 126457528238156)) (node (node (lf 130303739076749) (lf 1071957875511640072) (lf 130303739076749) (lf 130303739076749)) (lf 1117015867454554312) (lf 3522869) (lf 137998104789004))) (node (node (node (lf 918828892453732493) (lf 138002265882656) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35738356162593) (lf 828759098526138390) (lf 35738356162593) (lf 35738356162593)) (lf 1099008066820260004) (lf 126454307012636)) (node (node (lf 120407194837147) (lf 138000521019440) (lf 120407194837147) (lf 120407194837147)) (node (lf 50032947060803) (lf 999900283486847014) (lf 50032947060803) (lf 50032947060803)) (lf 16040706222) (lf 7822284272944942678060)) (node (node (lf 125905692565637) (lf 1103509466550960216) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 972891874627551300) (lf 1728595) (lf 1728595)) (lf 3227907) (lf 125358956118106)) (node (node (lf 7449468967) (lf 8191327221019652587528) (lf 7449468967) (lf 7449468967)) (lf 1126021967331803290) (lf 3227975) (lf 1130534357749841932)))) (node (node (node (node (lf 1335429) (lf 1130488178931875862) (lf 1335429) (lf 1335429)) (node (lf 97318457409680) (lf 8781316788803793485836) (lf 97318457409680) (lf 97318457409680)) (lf 123710025195727) (lf 3178845)) (node (node (lf 5436088337) (lf 137999715713060) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 118759604551712) (lf 5033746499) (lf 5033746499)) (lf 1908841) (lf 1671244)) (node (node (lf 103364630315148) (lf 134706147819630) (lf 103364630315148) (lf 103364630315148)) (node (lf 114912724082829) (lf 999900284157935664) (lf 114912724082829) (lf 114912724082829)) (lf 9224480056518695862450) (lf 125357211287616)) (node (node (lf 7046733833) (lf 1044909887320227848) (lf 7046733833) (lf 7046733833)) (lf 134154915848340) (lf 3178773) (lf 1103473177297993736))) (node (node (node (lf 9463472261) (lf 1103500666028621846) (lf 9463472261) (lf 9463472261)) (node (lf 12013854871) (lf 101164465569804) (lf 12013854871) (lf 12013854871)) (lf 123710025179345) (lf 3359091)) (node (node (lf 14161191059) (lf 137999849914406) (lf 14161191059) (lf 14161191059)) (node (lf 44535120453701) (lf 828755800930730020) (lf 44535120453701) (lf 44535120453701)) (lf 1117020816129425608) (lf 8043555121041219354652)) (node (node (lf 14966579351) (lf 134704133701700) (lf 14966579351) (lf 14966579351)) (node (lf 6375989319) (lf 122058139484228) (lf 6375989319) (lf 6375989319)) (lf 9445854497302812360920) (lf 136352864600136)) (node (node (lf 24741897609229) (lf 792708305771692040) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769429) (lf 3227943) (lf 1130517864806744072))) (node (node (node (lf 9887797112474236461060) (lf 1130531060154433562) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12953559213) (lf 101165002424340) (lf 12953559213) (lf 12953559213)) (lf 15504007331) (lf 3506557)) (node (node (lf 116558702747780) (lf 1130514568553513002) (lf 116558702747780) (lf 116558702747780)) (node (lf 57730333810761) (lf 8560289139485441769508) (lf 57730333810761) (lf 57730333810761)) (lf 7315693645) (lf 9150539909450900865052)) (node (node (lf 11476983971) (lf 1130517869235929162) (lf 11476983971) (lf 11476983971)) (node (lf 123709085573325) (lf 1044957171689521246) (lf 123709085573325) (lf 123709085573325)) (lf 1153058959936815292) (lf 9150566961834990714964)) (node (node (lf 8707709976289488486540) (lf 8560145008904202862600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232909905995) (lf 3522875) (lf 1130496974353940492))) (node (node (node (lf 1302673) (lf 134705073340448) (lf 1302673) (lf 1302673)) (node (lf 106115691421881) (lf 1044936278686892054) (lf 106115691421881) (lf 106115691421881)) (lf 61029942616103) (lf 119858310889516)) (node (node (lf 119857371906203) (lf 1103500667773452336) (lf 119857371906203) (lf 119857371906203)) (node (lf 120410282221763) (lf 8560262118987189125158) (lf 120410282221763) (lf 120410282221763)) (lf 24831082578) (lf 112161729380396)) (node (node (lf 125355399856260) (lf 1130534363252768862) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698586323) (lf 1044957166320730180) (lf 14698586323) (lf 14698586323)) (lf 3383707) (lf 126458870415456)) (node (node (lf 12819243183) (lf 5534689831825006821388) (lf 12819243183) (lf 12819243183)) (lf 6241869901) (lf 3195211) (lf 1103472078591655956)))) (node (node (node (node (lf 1597603) (lf 1130496975025029142) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 828752500785184780) (lf 1466515) (lf 1466515)) (lf 123160269373598) (lf 3490145)) (node (node (lf 14026940557) (lf 1103503965503078436) (lf 14026940557) (lf 14026940557)) (node (lf 124258908455107) (lf 122052099473440) (lf 124258908455107) (lf 124258908455107)) (lf 66527500755017) (lf 1736788)) (node (node (lf 4228128799) (lf 134702925660222) (lf 4228128799) (lf 4228128799)) (node (lf 114362968260748) (lf 972874282441408560) (lf 114362968260748) (lf 114362968260748)) (lf 16712130791) (lf 8043699260418551283784)) (node (node (lf 1400875) (lf 7969732104954111623176) (lf 1400875) (lf 1400875)) (lf 6376022087) (lf 3162391) (lf 1103478674856214536))) (node (node (node (lf 11074117765) (lf 137999044313114) (lf 11074117765) (lf 11074117765)) (node (lf 855785096216887446) (lf 8560289126291302236172) (lf 855785096216887446) (lf 855785096216887446)) (lf 140752589668568) (lf 3375481)) (node (node (lf 12013756563) (lf 1103496269055787046) (lf 12013756563) (lf 12013756563)) (node (lf 48933703852103) (lf 7969786163542802956324) (lf 48933703852103) (lf 48933703852103)) (lf 7449976875) (lf 8043645193033766928412)) (node (node (lf 53330676293661) (lf 134705744511044) (lf 53330676293661) (lf 53330676293661)) (node (lf 14966989007) (lf 114361557975110) (lf 14966989007) (lf 14966989007)) (lf 2056411) (lf 9150539935839179931724)) (node (node (lf 97318390292621) (lf 855785093397463048) (lf 97318390292621) (lf 97318390292621)) (lf 136904298930389) (lf 3457325) (lf 1130525561388253192))) (node (node (node (lf 112711552868493) (lf 137999849668640) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362592303) (lf 1044936278552674324) (lf 4362592303) (lf 4362592303)) (lf 57731139018789) (lf 3408255)) (node (node (lf 10604437650) (lf 1130534359763107882) (lf 10604437650) (lf 10604437650)) (node (lf 128107668971721) (lf 7969786164642314584102) (lf 128107668971721) (lf 128107668971721)) (lf 15906480301) (lf 119857237147676)) (node (node (lf 15235113123) (lf 1103500669920936016) (lf 15235113123) (lf 15235113123)) (node (lf 123709085556881) (lf 972881979022819390) (lf 123709085556881) (lf 123709085556881)) (lf 25636356158) (lf 125358553464916)) (node (node (lf 3288719403) (lf 1044909887320522760) (lf 3288719403) (lf 3288719403)) (lf 12765570287955625000986) (lf 3522881) (lf 137998105083916))) (node (node (node (lf 1695903) (lf 1103473179177041956) (lf 1695903) (lf 1695903)) (node (lf 141300197744817) (lf 8560289131788860375062) (lf 141300197744817) (lf 141300197744817)) (lf 131407277777123) (lf 112163071557696)) (node (node (lf 18143888236565) (lf 1103512762401538096) (lf 18143888236565) (lf 18143888236565)) (node (lf 119860593524939) (lf 7969786166841337839658) (lf 119860593524939) (lf 119860593524939)) (lf 2007251) (lf 119858310889516)) (node (node (lf 11745419427) (lf 6124949611188743929864) (lf 11745419427) (lf 11745419427)) (node (lf 1744981) (lf 999917870841004102) (lf 1744981) (lf 1744981)) (lf 3260681) (lf 136354877866086)) (node (node (lf 16040452267) (lf 6124985642184786214924) (lf 16040452267) (lf 16040452267)) (lf 6510321693) (lf 3260753) (lf 1103478675661520916)))) (node (node (node (node (lf 1409359877) (lf 1130507970141470742) (lf 1409359877) (lf 1409359877)) (node (lf 12819308723) (lf 8560036924712169029644) (lf 12819308723) (lf 12819308723)) (lf 1843297) (lf 3457381)) (node (node (lf 936845489248239752) (lf 1130534359360454692) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 55531042086981) (lf 999913472794427424) (lf 55531042086981) (lf 55531042086981)) (lf 7047258185) (lf 1785946)) (node (node (lf 6375596059) (lf 1130517868430622782) (lf 6375596059) (lf 6375596059)) (node (lf 1695823) (lf 8560262124484747264048) (lf 1695823) (lf 1695823)) (lf 206716307046488) (lf 116561655005256)) (node (node (lf 95669055742114) (lf 6494001586253917896712) (lf 95669055742114) (lf 95669055742114)) (lf 1540282755513466902) (lf 3293463) (lf 1103486371437723656))) (node (node (node (lf 4899020805) (lf 1130500273828397082) (lf 4899020805) (lf 4899020805)) (node (lf 1107989974287171734) (lf 792714901499150356) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 827491) (lf 3473785)) (node (node (lf 10182981046450943836164) (lf 1130531060959739942) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 48933166964745) (lf 101166076166180) (lf 48933166964745) (lf 48933166964745)) (lf 7449698347) (lf 7822338307344378200092)) (node (node (lf 10625756967207516225552) (lf 138002668585030) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 16040845519) (lf 130854232637510) (lf 16040845519) (lf 16040845519)) (lf 2056429) (lf 9150566957436944203852)) (node (node (lf 97318390243469) (lf 936849886690279432) (lf 97318390243469) (lf 97318390243469)) (lf 123159866671304) (lf 3391797) (lf 1130534357481406472))) (node (node (node (lf 112711552966797) (lf 16845832224) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953575599) (lf 8781623037976501747732) (lf 12953575599) (lf 12953575599)) (lf 13134568226422339960868) (lf 94568469331996)) (node (node (lf 6107144219) (lf 1130507971886301232) (lf 6107144219) (lf 6107144219)) (node (lf 118761216090248) (lf 101166210400294) (lf 118761216090248) (lf 118761216090248)) (lf 7449927759) (lf 9150593952646429409308)) (node (node (lf 6778363941) (lf 1130531063778312272) (lf 6778363941) (lf 6778363941)) (node (lf 941365585509941392) (lf 114354578571332) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162371) (lf 8412724223781565628506)) (node (node (lf 3154468903) (lf 1044909887320539144) (lf 3154468903) (lf 3154468903)) (lf 122610245001371) (lf 3227973) (lf 1130517865075179532))) (node (node (node (lf 1140957193) (lf 1130500274499485732) (lf 1140957193) (lf 1140957193)) (node (lf 9445602264933595545776) (lf 101165405077530) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 135805324288167) (lf 112163608428616)) (node (node (lf 18143888187405) (lf 16443179078) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388921925) (lf 936849888971980842) (lf 44535388921925) (lf 44535388921925)) (lf 2023635) (lf 9150611975841031946284)) (node (node (lf 3288653861) (lf 828743704423596040) (lf 3288653861) (lf 3288653861)) (node (lf 48933972254741) (lf 8560262142076933308496) (lf 48933972254741) (lf 48933972254741)) (lf 3244301) (lf 1130484879457419272)) (node (node (lf 1450033) (lf 7010429357724455305228) (lf 1450033) (lf 1450033)) (lf 105180088500219139439820828) (lf 3424597) (lf 1103486372243030036))))) (node (node (node (node (node (lf 548899) (lf 1130525562193559572) (lf 548899) (lf 548899)) (node (lf 106114751766673) (lf 7969660049559096819724) (lf 106114751766673) (lf 106114751766673)) (lf 6510338079) (lf 3359067)) (node (node (lf 3288473609) (lf 134701180813348) (lf 3288473609) (lf 3288473609)) (node (lf 1597507) (lf 12348588064) (lf 1597507) (lf 1597507)) (lf 1108013067185963174) (lf 136352864600136)) (node (node (lf 103364630364308) (lf 134704671424600) (lf 103364630364308) (lf 103364630364308)) (node (lf 59928820162629) (lf 101166881488944) (lf 59928820162629) (lf 59928820162629)) (lf 1859795) (lf 8265123235300205346880)) (node (node (lf 7046750217) (lf 74771354353672) (lf 7046750217) (lf 7046750217)) (lf 134154915848402) (lf 3260687) (lf 137997836353544))) (node (node (node (lf 4630618117) (lf 1130514567211335702) (lf 4630618117) (lf 4630618117)) (node (lf 12416508055) (lf 7969786150348663422988) (lf 12416508055) (lf 12416508055)) (lf 53332287299617) (lf 3391851)) (node (node (lf 10134659219) (lf 138001058676774) (lf 10134659219) (lf 10134659219)) (node (lf 6912811079) (lf 8191102056431446442020) (lf 6912811079) (lf 6912811079)) (lf 136904835899593) (lf 1884262)) (node (node (lf 12819095707) (lf 16442245188) (lf 12819095707) (lf 12819095707)) (node (lf 5302214727) (lf 111063023042628) (lf 5302214727) (lf 5302214727)) (lf 141303956185273) (lf 125357748158536)) (node (node (lf 1417261) (lf 8781397851398063046664) (lf 1417261) (lf 1417261)) (lf 6510288969) (lf 3211553) (lf 137997836664840))) (node (node (node (lf 13422952585) (lf 1130514567479771162) (lf 13422952585) (lf 13422952585)) (node (lf 21072691242) (lf 828753600833699860) (lf 21072691242) (lf 21072691242)) (lf 15369789635) (lf 3391869)) (node (node (lf 116558702747794) (lf 1130507971483648042) (lf 116558702747794) (lf 116558702747794)) (node (lf 57730333745221) (lf 1044936279626416164) (lf 57730333745221) (lf 57730333745221)) (lf 893029) (lf 8265096193911231774748)) (node (node (lf 11476967587) (lf 134705744511046) (lf 11476967587) (lf 11476967587)) (node (lf 12396576851988690042896) (lf 999917876880851032) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007277) (lf 136353133035596)) (node (node (lf 6936768500368374268044) (lf 855758700554993672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1794139) (lf 3359035) (lf 1130493675819008012))) (node (node (node (lf 918828892453707908) (lf 134704133701664) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 175926223028272) (lf 101165136642070) (lf 175926223028272) (lf 175926223028272)) (lf 1099008067021611172) (lf 1277980)) (node (node (lf 120407060603027) (lf 1130514568956166192) (lf 120407060603027) (lf 120407060603027)) (node (lf 6107537483) (lf 1044936279760633894) (lf 6107537483) (lf 6107537483)) (lf 131407076245678) (lf 8043645201829859950636)) (node (node (lf 94569074278532) (lf 1103512765085892696) (lf 94569074278532) (lf 94569074278532)) (node (lf 696403) (lf 999913472794427460) (lf 696403) (lf 696403)) (lf 3252619) (lf 126458467762266)) (node (node (lf 7449600047) (lf 8560262102494514708488) (lf 7449600047) (lf 7449600047)) (lf 1126020317460381850) (lf 3293511) (lf 1103464382010146836)))) (node (node (node (node (lf 1597573) (lf 137998775877654) (lf 1597573) (lf 1597573)) (node (lf 105564995960976) (lf 828747003226963980) (lf 105564995960976) (lf 105564995960976)) (lf 123710025195679) (lf 3318163)) (node (node (lf 5436219409) (lf 1130514568150859812) (lf 5436219409) (lf 5436219409)) (node (lf 5570617411) (lf 122058139484192) (lf 5570617411) (lf 5570617411)) (lf 66527500755045) (lf 119860995244116)) (node (node (lf 1302559) (lf 138004682702958) (lf 1302559) (lf 1302559)) (node (lf 130305886871693) (lf 1044936280431722544) (lf 130305886871693) (lf 130305886871693)) (lf 2040053) (lf 126456722931776)) (node (node (lf 7046832137) (lf 6125057697579801018376) (lf 7046832137) (lf 7046832137)) (lf 6376071239) (lf 3195157) (lf 1130494775062216712))) (node (node (node (lf 10000343173) (lf 1130525562327777302) (lf 10000343173) (lf 10000343173)) (node (lf 12819161239) (lf 936849886958714892) (lf 12819161239) (lf 12819161239)) (lf 141302345490641) (lf 3391859)) (node (node (lf 10403111059) (lf 134701315047462) (lf 10403111059) (lf 10403111059)) (node (lf 48933166964805) (lf 7969759141945038684196) (lf 48933166964805) (lf 48933166964805)) (lf 136355080093896) (lf 8264916049926136627228)) (node (node (lf 14966841503) (lf 138002668585028) (lf 14966841503) (lf 14966841503)) (node (lf 7449731143) (lf 127555697705028) (lf 7449731143) (lf 7449731143)) (lf 9445854497302812360888) (lf 8265096220299510841420)) (node (node (lf 26941055082509) (lf 792708305905909768) (lf 26941055082509) (lf 26941055082509)) (lf 66526426865737) (lf 3260711) (lf 1103500665089097736))) (node (node (node (lf 9887797121270329483268) (lf 1130534358689366042) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12953559197) (lf 101165002440724) (lf 12953559197) (lf 12953559197)) (lf 1035953273856082082) (lf 3539325)) (node (node (lf 1237015) (lf 1130517867088445482) (lf 1237015) (lf 1237015)) (node (lf 48933703852041) (lf 8781695104366632828964) (lf 48933703852041) (lf 48933703852041)) (lf 7315693613) (lf 8265123215508996046876)) (node (node (lf 12013854883) (lf 1130522267282505802) (lf 12013854883) (lf 12013854883)) (node (lf 123709085573321) (lf 1071984267011932264) (lf 123709085573321) (lf 123709085573321)) (lf 7449862207) (lf 8412724220483030745172)) (node (node (lf 8707709974640019669132) (lf 74771488866312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 52232909840411) (lf 3350935) (lf 1103478675124649996))) (node (node (node (lf 1433745) (lf 138003608223776) (lf 1433745) (lf 1433745)) (node (lf 106115691421873) (lf 855766397270605846) (lf 106115691421873) (lf 106115691421873)) (lf 57731273252903) (lf 123156845821996)) (node (node (lf 119857237680274) (lf 1130525564072607792) (lf 119857237680274) (lf 119857237680274)) (node (lf 120410416439491) (lf 8781650069469870669862) (lf 120410416439491) (lf 120410416439491)) (lf 2023669) (lf 116559775957036)) (node (node (lf 125355869642884) (lf 1103512766159634536) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916739) (lf 972891874627551302) (lf 14295916739) (lf 14295916739)) (lf 3178761) (lf 136354475212896)) (node (node (lf 16040468655) (lf 5682263784414951669772) (lf 16040468655) (lf 16040468655)) (lf 6241869853) (lf 3178833) (lf 1103473178103300116)))) (node (node (node (node (lf 106663500726404) (lf 1103478675795738646) (lf 106663500726404) (lf 106663500726404)) (node (lf 2523172) (lf 7969732107153134878732) (lf 2523172) (lf 2523172)) (lf 1008928926708908190) (lf 3514795)) (node (node (lf 11879456905) (lf 1130525563267301412) (lf 11879456905) (lf 11879456905)) (node (lf 46734412161093) (lf 127550328700960) (lf 46734412161093) (lf 46734412161093)) (lf 8121032807) (lf 136353669906516)) (node (node (lf 6375612447) (lf 138001460543550) (lf 6375612447) (lf 6375612447)) (node (lf 1062963875027697804) (lf 972874282441424944) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2040055) (lf 8265060189303468556360)) (node (node (lf 3154485291) (lf 8191093033839028895752) (lf 3154485291) (lf 3154485291)) (lf 5570617367) (lf 3211543) (lf 1130500272620437512))) (node (node (node (lf 11074183301) (lf 1130493676758532122) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974287270054) (lf 828747003763834900) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 140752589668560) (lf 3408249)) (node (node (lf 14161240211) (lf 1130517866820010022) (lf 14161240211) (lf 14161240211)) (node (lf 57729796874311) (lf 8191147092427720228900) (lf 57729796874311) (lf 57729796874311)) (lf 7315480619) (lf 105563585773596)) (node (node (lf 10625612834976808796176) (lf 134706147213380) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 16040730831) (lf 118759604551750) (lf 16040730831) (lf 16040730831)) (lf 893021) (lf 8265123241897275113548)) (node (node (lf 130304007577771) (lf 101164197117960) (lf 130304007577771) (lf 130304007577771)) (lf 136903762026697) (lf 3244337) (lf 1103509461182251016))) (node (node (node (lf 95118293049477) (lf 138000118136864) (lf 95118293049477) (lf 95118293049477)) (node (lf 532543) (lf 7674755343157132083220) (lf 532543) (lf 532543)) (lf 13134568226422340206660) (lf 3441023)) (node (node (lf 1269787) (lf 134702523875376) (lf 1269787) (lf 1269787)) (node (lf 119311039013001) (lf 8560081975002093977638) (lf 119311039013001) (lf 119311039013001)) (lf 1957999) (lf 9150566931048665137180)) (node (node (lf 8338730055520019054755) (lf 1103503968455868496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123709085524113) (lf 999903577189695550) (lf 123709085524113) (lf 123709085524113)) (lf 17249018081) (lf 9150611997831264501844)) (node (node (lf 3288719399) (lf 936823494653034504) (lf 3288719399) (lf 3288719399)) (lf 12765561280206010400794) (lf 3547567) (lf 134699570216972))) (node (node (node (lf 1695919) (lf 1130494776941264932) (lf 1695919) (lf 1695919)) (node (lf 106115557171377) (lf 101165404782618) (lf 106115557171377) (lf 106115557171377)) (lf 128108608643239) (lf 125357211287616)) (node (node (lf 18143888236557) (lf 1130534360165761072) (lf 18143888236557) (lf 18143888236557)) (node (lf 119860459299010) (lf 8560081977201117233194) (lf 119860459299010) (lf 119860459299010)) (lf 2007219) (lf 8412724198492798189612)) (node (node (lf 15503515811) (lf 828739306377019400) (lf 15503515811) (lf 15503515811)) (node (lf 51132995624981) (lf 1044953867785797702) (lf 51132995624981) (lf 51132995624981)) (lf 3326217) (lf 1103458883646619656)) (node (node (lf 12819226791) (lf 6272559594774731063308) (lf 12819226791) (lf 12819226791)) (lf 6241820749) (lf 3342673) (lf 1130500273425743892)))) (node (node (node (node (lf 2483101701) (lf 134700241289238) (lf 2483101701) (lf 2483101701)) (node (lf 12416606375) (lf 828755799320117260) (lf 12416606375) (lf 12416606375)) (lf 53332690018385) (lf 3506533)) (node (node (lf 1204243) (lf 1130496976098770982) (lf 1204243) (lf 1204243)) (node (lf 97926090784102505085681668) (lf 1044957166320730144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8121032777) (lf 125359358771296)) (node (node (lf 4228112407) (lf 1103500668712976446) (lf 4228112407) (lf 4228112407)) (node (lf 5436465227) (lf 8781650074967428808752) (lf 5436465227) (lf 5436465227)) (lf 25233924200) (lf 119860189937736)) (node (node (lf 95669055742114) (lf 828753600028393480) (lf 95669055742114) (lf 95669055742114)) (lf 1777753) (lf 3162395) (lf 1130507969201946632))) (node (node (node (lf 1188989885118226436) (lf 138001058578458) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1107989973884518550) (lf 101165002129428) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 6778806307) (lf 3539321)) (node (node (lf 117108525670547) (lf 1130534359494672422) (lf 117108525670547) (lf 117108525670547)) (node (lf 57729259986953) (lf 101166076182564) (lf 57729259986953) (lf 57729259986953)) (lf 6644391979) (lf 8043699236229295472668)) (node (node (lf 1335331) (lf 134704670638150) (lf 1335331) (lf 1335331)) (node (lf 1071978771065200842) (lf 972888582535184458) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2056381) (lf 8486511192379956658252)) (node (node (lf 130304007577765) (lf 972878683709308936) (lf 130304007577765) (lf 130304007577765)) (lf 136354476007636) (lf 3424565) (lf 1103463281961631756))) (node (node (node (lf 774704907479523460) (lf 138001460477984) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953575583) (lf 8560289130689348747284) (lf 12953575583) (lf 12953575583)) (lf 1099008067021611234) (lf 105563585773596)) (node (node (lf 6107160603) (lf 134701986119728) (lf 6107160603) (lf 6107160603)) (node (lf 127557309112456) (lf 909828290939273254) (lf 127557309112456) (lf 127557309112456)) (lf 16040902862) (lf 125354795368476)) (node (node (lf 827429) (lf 1103512764549021776) (lf 827429) (lf 827429)) (node (lf 1008921229322190992) (lf 118753161953348) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3187075) (lf 8486511200076538052698)) (node (node (lf 4228243499) (lf 7969930263337716285448) (lf 4228243499) (lf 4228243499)) (lf 120410684874907) (lf 3342661) (lf 1130525561656688652))) (node (node (node (lf 2214731789) (lf 134702523777060) (lf 2214731789) (lf 2214731789)) (node (lf 1153027620231151800) (lf 101165405093914) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131407143526567) (lf 116561655005256)) (node (node (lf 86322065875085) (lf 16845832262) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132727140427) (lf 972878685991010346) (lf 51132727140427) (lf 51132727140427)) (lf 2023603) (lf 126455380754476)) (node (node (lf 2617548809) (lf 7969660047360073564168) (lf 2617548809) (lf 2617548809)) (node (lf 12544200349672429731908) (lf 8560289163674697580624) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3326221) (lf 1103464381204840456)) (node (node (lf 4362477615) (lf 666609715228344332) (lf 4362477615) (lf 4362477615)) (lf 1826911) (lf 3490133) (lf 1130507970007253012))))))
set_option maxRecDepth 524288 in
private def p25708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9040b7818518e612a42328167027e05cc23884bd119531ce64088d2989b326446c890f0a7a14d428084f90916328c6268c7305f20bd40078c19063531ce63986a6978f00c45e34c4d8a7a14d40388041001e00b40188c2906360bdc63f8c4c9947236427c85010916243c29a80990082003c01680311852313463f833305f1327e29a831d06620cbc4a2812f083532664878c870306326419787a69933243c6438c8f0306022c0ed8c9f0f2601ac2c285670b5a3262650c50109f2122c6264c998286076c64c87a6993f07cc0d08c290372324a647cc87121e323c0c18786993b14d417a8c7b05f6006c0264c9b828632662388172992f18cc2d64c9581a2205263fcc7f111d324e0be81830f1532460d781ab10f1323e0ed8c8f008201b403780910132098461487c510d2098c0b78c490356215a647c031191b05f44294c8b8b5215ce3198572990f088c46c8c871026322c0898854990f01ec6434c8b91b2204c4878c8903b601ac2c285670b3231f40684c89865e22c2643c08701021e3c60387ca98fb027c0528c7c990b14d41cc841b1171320e10b8151049132060cc8c4c98ff069c0d4816f119930c604380811862316c3bc4c7d982e20e263dc53505ea1f64186893c98f3022c043878698ef044c08c883498eb06a43e34c73916611c449c4c718c8615ea637c83908e221125d1c4ed0a722e8c316456d8ada1552636c03500bd31ae08880f700d60134634c5810c8215e2633c02d00bd319629f802d005e042a62dc33318b5318e195832f127115ae2f4806b0ad6162a630c58500d5317e03582a90b0a183e31985e48b6316c430785e698bb04fc0d24c5b8a6a302a62cc50509f208ea62bc5350835315623882a898a700440d24c5183e60692627c32f11c9313626c86fe989713643534c138b32034246cc90f044207dc29f853b11b20a14130822f021e04bc0938c12976b00c45da4c49811e0c942dc48d984422362623c02f008131161998078988730e40354c41986e01aa61fc6330b3130f626c870e98770e6440d4c1383b6206c42e883f014a022c0688c13187316643198584986f161c5df80d08b7301ac2c482030ad315a42dc4c359866212c090880c9867046408e882e9863023c04387ac985f19042ca4c2d80d62ff65fe856e98272424198806a981b08844624beb91121e2c159888c921f2fac200456384c604da200c90f113a10042b188bf02fe301c3de490f8802158c48781bd006a23dc5f58c13117d300e08c80d08b2f060c47b44018fca21cc03f8c0d025e04ac093896d1066213c07b80a5180603442ca84010b2d30364878c2903da30341304c2b8c861682614c53f0a7a309e0e681d103e6308a2b1c90f0a7e14f4036806f04c2081c2b181cd184b0744611c1470349158e487806d00de098410388f70a7e14ec0488563050925a619c841a8bc319042f0490f92d2243a610c5a502712fe629f853b17f1307e130807904c60c7409b8c1b80d62ff42d24c158a6a03b24b4cc1512d223dc138826100da08224b4c16f11aa25a40d4889d03561f9460d8563983e1ef2200c55f0ac616942d081390802038a60fc221183b060c45f4c1b806a30660488040982f049c5f64c1580de05bc46a896903da23dc0d4889d03561f940fb88bf006a304e0c180410f7930462ca86410add303e2d386430b1d25a6607890f04e223dc4b48169113a05f411088be981f303c130896903ee07b445f88f702fa05a444e4c0f825e04ac4b688330732252a606c271121d302e18682f4981315a42d84c07805a0102313c6490c4d301629a8bfe82df07cc0d0416982d200340b74c03821e14d40888113109e2ffc4194c01883625b25ffc0af01e12ff6320858097d30cb44a549698a7a1404278845f17d225a4295890e97f707dc5fbc14502f52fa65f48bf70e012fe60378097050a09825fbc25312d20e7c2468bf58aa62e3e5c7851c97e7003c5f8c01502cd15b6328856d0c8a14e25f4c53d0a0213c422f496997d225a25f7c09704192fb629a80f092d325a4419839312952fae110890e97d3088c4874bd780ea09822e3c513070d05465eb85c6829f053c0a8850c979f093c5e74be78a2615325f2c05306352f565ea85c697c718dc2dec6490b792f862af85ef068d2f7e03b841897bb145c2878559048214c25edc149002d2f663288bd78ca616ea2dfc219029714e40a585be8bfb18ec2fe45f98bf2181e329860697ab194c31a463189da182c31d86308c07194c3014bd38c7616fa5e8c0110026113a5e7c053021106760f9819c979b07c40cf436389a20c4a1acc35900e20d8a5e5c511070d2f2604b8040978f0b6c0224bc5818600440b64bc380da01c42094bc1849a15325dfc6290b35052e31d864a829305240a5850c977b0ce417c4bbb867a01e25dcc5150a652ede05380c4976b0b640214bb3866a0d825d8c09700852ebe32085ee975b07bc273442f885e153220ac7a9079e1ed2208c41500ea10425d5c2510a992ea6127854c974f0fb417384c9174b0f4c29c86071747194c3224ba183ea06825cfc51f08b2186e31b86490c352e7628184f5173713542a64b998a1613f4092812704712e5e05680b7020d2e561a7835700f12e4e28f8b918aa62e3e31a8b8d8ca619425c5c3a917130e943a84b8786de0dc400b4b8587d210045c1c36b07a5) (q (ReplayFast.packedGroup 6 0x5fc0c185990c66168c05280f300e61fac07183cf10f221f44778195025e33ca43cc07319fe332c44b8879025e09144424807800201cc0c1817f125d1fae07980850002043c29a87eb0c52166c2d58ce70272107420888450732212a3f5c0850aea201c3f5492f999a20f2403c5870a7e00040848085021e01d403985350042201c17a8c5b00ba24a449781a1064223240ee806a900f007c039888f0306201a3f5c53f000204240838073007600fc0c1817f0fd6223c403cccb11cd1fae01980750a6a0bd417c8beb00ba2fc20cbc53f000204240798085019e043c41c80a519ce16542cc86410c6615bc2d180e3032e22cc62d88b1116e22b415c8563804200fa0cbc50509f20f3c45c812f047d000628284f9180a049c11f807500e6201c5f48cc51a56049c0878197118e215c04287eb00d616142b186330002304a3f5ccc500ea01cc0f384e511a9158e6958cc510ae021409388c7100e043c03680730a6a16042c286410c6615e42d2859901a2347404f826304ca03bc46180f304121fac0d3804a832f158c6958127021e065c00087ff188703440ef8c42832f158c4038d2b024e043c29a819701de027c068859b0c52161c69b4d238732245a2b1c07d0ac5065e01d81971a46049c0cb8cd901e6201c087806b0fd6066469c4cd983be075446e419781e6201c093810f00ea01cc0cb85630fd601ac0ef81e109ca24923f5cd2b021e16042c286410c6616942cc80d101421fac20281388fd71f1464f87ea8ac701d40398085011221a43e28c5b19b221920cbc0f3198a043c024807d1a72069c0cb81ad00d6160432085a50ac6051465c81669a7301f44038d2b024e043c025857b0c86160c69bc06b0732077c48b4807998a34ac0948127021e01b40398535124221bc468808503be34dc03585810b0a190431985790b4a166468e80d104c6099404f8001014223bc0778807041203cc64f81a700961f7a69bc12900ea01cc4a2832f09ca25b269ac4e5117d1fc600d801d0f96327c3f84d3380420b2c01f4be9866213945f44d3183ce235266cc4bd19b134be15982a89a5b11a40bd4d2b980a04a44178127103a01d4039854f196534a621183489a4f01d40398d2588f613a2691c08518f2216a690c33117d1214e42b8ced10a53476087853501a204dc04f8d1c9a3f0cb44124d1d81e603ba68dc32900d5158e087806d00e614fc29e81cf10a6158c1044d19814e345e06a812b046d21f643e8c23118534560538d0c9a17342c4274ced828e33b2689c1e909c9344603b83609a1f108c1918bae9a1b04b406a4d0b848a2352684c2f911cd177631985dc9a0f051c0e64d058502090a2f4c5cf0bd1340e0e9809319fe227c0ef88a91a0309c41074cff836a068267ec31d191222fc67dc1ef09c931a6634806a99f300d40dc8cf7828e059a67ac58300d52ebe0358349175e1602679c8c319e3091446e4cef81e603dc63687d099db06cc0d14c4d806e3132675c51b048533a62b9857c99cf02940684ce5824e338e0f6826099c3139447b4cd380e6334a0c8c1910b6618f266fcbed0152043265cc53f0a6a002c01b80351971337612b826699b707a40d24cd989ca21ca66bc6490b9133560428113026e034461f85a899a701b41074cd1805e2f22667c5f70b9e15fa666c8371997024c0de8208999307ac1074c6d812606f46364cc784420a02662c14d03e20692661c41d082133060de820c997f147c65ec5390c6e192432345b38c5616ca5fec06b17fa00fa65dc00b005a32e608680ee8277306c09d4cb780da311a65ac1ef192132ce2728832996305f4442463b990e228a304c6490c1118e631d86388b1316240354caf9082301440e4cad980a20fa2fdc6490bf532ae17c8918995306944634ca78a0a13e411f4ca584e220fa651cc7b123132860d181a1002201cc5f64c05824a301264fc535193d1ffe29a801b003a1f4c3ff8c9f815203fc0774c9983f6324619b84e48b1f163c3218570990320ec25e8846870f07f41c388d91942243a5fcc06d17f10e1e1c381fb1902229c0be818311021e6c632c03118c9105620a8782990307ec1c3822f10363204484839911fd320619e84e498ff0cdc03c48bd83aa075c44f466d91a20e64465438783fa19b464381fb09ae094c63f8c81044220e4648878f0312063c43b88bd006e059c0088386992300bc6324c8f865a22c2640c2210a7e041c42a88390fe203d432e4c7f83fa321c0fd8c170022002c1108c650f1e059c63bc18910ed319e0488c6698e707ec2724c4d828a059a336cc73189a07ec632800b182e05f43364c65808201c4272466d8a6a19b40188c65106e037432e4c738a7e31cc0058c170306324c3c38035006e04243bc877d01fa1972639cc73182e313426b8253030606143c187b9070f14fc27885350a0619b45c980dd0ce619742958107070e032263ac07509c931ce0088167192531364878171194130a64328113104d222663b880d0222203a2b3c10f10ae0444089883b180a20522afc1fd0abd13762c385af00d613740b9455f921e321c0ed8c8f0116326464f8c4d00d616042af85790ace00640168031185205bc639817d0f8e2224181804e98e7324463a87cc8acf236427c8501191e32644878c87193e313404581db00d6122c2c285670b5a14f4278804100da01bc04882611852) (ReplayFast.packedGroup 6 0x162e2c5806a922733142d74821998a232a2d7c141119516566708be88263165401e80010262088406c88fe8b2b00f406c8cc5119604ac0a0c245122d0366000803d198a043c5f58cb301b2213c41d8d0103c201aa06cc0d9028233cc6598beb000200f4662810f0b2a16bc0358ccd104116be0a08cf3007a043c2c186430b42038c05285af1039165606c814119e632cc5f5803d198a043c2ca806b122633360978be9918e07844924913807a33140008821826234e4487459599e6043c29a85810c821694410859517d120862c286330b32043c6738141196600f403a80730a6a20bc1e7882705f23334410414199e62fac01e8cc50256231c4928c8f007a3314659810f19e62fac49288c703c201ac03a80730a6a038617c8ccd1225036606c80e1025e050269cc1e11a6f205469ac39911a10506070812b007a088440d8399121103860798cf319662fac070803d198a043c463892510be078407b806b0fa6160c6368643110a15840a04d0b9a16347e1228d1e99e700f45f58cc51966043c670806b19e634066598beb007a000403a80730a6a340417c8ccd108533ce01e8cc51966043c5f58ce100d616143198599048a33ca698c2fb05e934be122885701ea1fca696c01f007d34ae15c803e99e733cc46a4d1f8a9e234268ec06d1a1301cc1064d038732209a680c03d198a000467ecc81109d33ce01e8cc5000220ec087854f11a204b4673881499c3077c6984ccd8b0a18cc2f28287002a0acc665cd2d055132ce5f5803d198a0004197884f11aa243c12289249957108c5d74ca397d221ba479ccc30691218611089088b5f088440d45a38ae617ca070c0e10b462374095812f103223bc1cc88e48b47038403a80730b46313c67045a381c2239401e8cc501c2230c0ef810f00d6161431985e500ea14d42d788f3057e168c1548287051a34222d1c07500e611a423585a28b5f161431985990002038441e803d021e349c47b854f11de04b4673881881c301d403984e501c221cc01e80e111b2331462c810f10ae12f42d7806b0b0a18cc2f285af00ea14d426c886505f2218c14382a9056621820a0c03d198a231c03a8535003e05040048287097a32aa070c53b0a7e00f403a807309ca23641408cc5000214d465182010e12066446a883b118e153c07080dd11a204b466a8814994700f4662807500e6139446c8c590a7e0004087853d196609946518841009203dc08481cd0d6532ce2dc84db1a162492651c07504ca2494659832506560cbc6514cb384ca0004420803d021e01ac2c288f90c6620742cc8ce698c7318c4a5832712a532a6490812d103932762c0806a91f3089c47c4c5999b20764463403d80ea01cc272803c832f0cb448b403d832e04ac01e8897912e07940f388a8912f22fc0f18924807b065c0958073007a22fc492889711aa06940a3817f1139225e0008245109d00f60cb812b18b2000401e88b91242212c44b8bf1848a234244bc073034a214e0a3817f112d00f60cb812b10a600f45f88073030631f60bf887c807b214c000803d18df20e40c1883c90a70cc463e8001021e01d429a885310723274640806b05f216146378845050e18cc42185e51a5d327600088ad99da05fc41b4853807a22b442a817f10a522b663e803d032e04ac4568bf18a9e22a2456c331021e01ac2c086410af201cc3ea81a119fe33b40d3817f17e21f1a3eac54f118d00f61988c7d021e01ac2c286330bca16043208579032e04ac03a853519520bd417c82fb050e32cc1a08c5b19961f5401e87d901ee32723eac8ad0f96008407b804c807b11c4154803d056631ac3ea4ccb90aa218c43084711a5d32ce03a8535032e04ac198810f00d632a417c82870b0a18cc2f28cb310aa21a443182b918a932ce0cb853500ea04ac198810f00d632a417a82fb0b0219042f7854f123a245c21182b9068932a62a78c8f897a246263ec197025600040398085010e01f441a885f10b61f1467f824510ad065e0cb8073102631f440a81a5028e05fc4084c7d832e01d40398cb3032e204c0ee8c59105e347c63e8c87897a209a63ec10f00ea14d417c8825050e11c441082b305521794319858500d602144074c598a0a13e40978c13825a08fa2d7c32f10c5065e60981970b5e01b4039818310ba340442d4be9825e217a3f5c6490c5e13b22d7c855032f1fac0cb8c130b5e04bc45c8c8f18fa000441c8085021e01d40398ce719aa166c07b86290f96161c67f806b113e078469a47eb9826065c2d780cf00ea01cc4518c5909ca321a2d7c001030616bc41e883f04e22fa22d7c10f030602140528ce719aa166c07980f70c522fa42c385af02fe1fac13887d118da2202609c0cf194d2fae03a887980e6139243bc073027e050c6544595998604e20cbc263010a0004087806d00e6065c5f4883919ce16542cd86410c5215e42c38beb00d6304c43b801f0312228c45382091a06069c43c87ca9827000441c8263010a01b403981ff114631b410487cb034e2fc600d887897d7323c45c812f1152099467e88a297d30004036807303062fa4107883c97d3043c0c1808519ce166c31485870b5e334c0bf87ea925f11a4274487981ee012a403c8d519da22723f5c10f00ea01cc43e814303ba01ac0b98c4f08d2168e27488f6832f098c0cb853f00020424087880719ce))) (q (q (ReplayFast.packedGroup 6 0x33ea06cc0d90006360c06d85350a0213e419a833d1aea365c45b8c5d8916223206cc0d919f6317406c8cfb01b614d428084f909161f646d0888d88e21d9a06cc0d9112e1f644468c5d9172153c45f488d823601ac2c286330b5a01dc6d08471048a153c4688c5d02e5036608d800301b6000419b8959116e24f40f1806b0b06190c2d083990b2e20aa001c00301b20c746c140d981b222a400180010a6a106c06d833d0672245c492891908e20a346a28d650bc6204632185ec81b3036418e8321064a33ec4a540d98006000429a80d90835201e0f4807881b3046c001833d0672225c03585810c8217bc06c88b1116622fc6d18cc281b30cf419c888d048a046c03585850c6617944038d7b08e233b46a280d88007204400189169adf0c8c4a240038006204467d87d88007204400189169acb12f417488c7060233fc3e940039022036c00187d9928a153c4a5400382360c7403b833b127222c40f1806b0b02160c32086430af217b46b282e9000609144658cff03421f640d3804e9acb0bf4494488d848a232c0bf8ced1119204619082b9102233ec44b8d65124204746b74d65902233ec44b8321023635940354da3897a0c0444f8cff0f95359667d85850c6617942c086410bde15bc6d082b90642342c6a184711aca22e26d0c245100d342e001803e90230ae41908811124222a408e8d0b112e35be03585810c8217bc20283489a1701dc19080db067624641468d0b1a5f34f46a24d0b8bc6179432186330bda1614174806b06020774429c7d319fe231a408c321023634bc44b806b0b06190c2d0881101b600042cb481180ee035c685885319da0e64408817f102534be08d807706420004697806b03be078c45c889f07320694409801101a934be19d80770642161431985e5026234f46a1459781aa046c03b8011013e029c0d28d2f01c504c614682450261036e0008d6f0b2e036c03d8085010e022442f885b03da21a46cfc33500f13676639892481b735bc29a800101b6106a6cdc0d702222224117885e9ad3024c6ca4d6383da35a2479c53505f1036e2cb8d6f067a036c48b88f311ca23640c188b091e7000403b85971ac6036e2cb8d6f067a0cd406d891d11e623ac46c8d99830622da479c00100ee165c6b7833501b6247413082711209037e4328cd5104d036e18e85971ade0cf449280db03c2037c03585810c8217bc15c853511e5036e6b7833d0b2e036c6cc8cc511b2231a6cccd6f067a036c2cb892506720c7469d80df0f8f15ec3e34c0d830622ca2bdc1db03ca228a06dc59701b6331460688c681b7165c6b7831d00ee000406f80dd1b3215ec06d8cff118e098413888c481b7165c6b7833d124a0ce418e87cd01b61f2a6ccc5971ade0cf44928339063a233445980db83ca036a2bdc01b060201342bd86430be2330a6cbc3351279165e2cb808500fa021c42d82450f8936560f580788f8b215c67f87c48fbb1f7467f88ce9b270b141a24d918a6a0bd429e81eb1abe358403c4d8f800214d46c5841a9b1b07ac2724d8b867a252a4a7c2bd0572253c216894c9b1301c403b820c9b0f0cf46c2c1f909c935f619e8cfa8b2f09142cb4d75866a0cf44b04cc38a6a0ae466183448b2f35bc2cb8535000225a22cbcd6f1aea318c2cb81e7023635bc03585810c8217bc6be8cc51196360666285351b02360e0008c569b030cd446782b911e535f62cb81e7023635bc6bd80db1ace079c08d87c79a92000429a87c7114635f46bfc077083535f60d2814718ed1f1e03585850c661794000853508e2351420d833505cb060c47540db80d607a46768cff034206940d3813f01b624e42c186430ac216043208579111a1f6400f82e481b701ac2c186430ac2160432085790f8e007c0bf88b30f960a3406d47c78b06190c2b085810c8215e444787c7051a006c06dc0db009535ee0f3811b00d6161431985e5119a227c46580010a6a11c46a288cf066a106a2cbcd6f1aea235466288bf0b2e201e46a8cc5117e05fc4034d799af224e4465831f18f624f26bcc3270642233463d894c9aef07640f188a29aeb14d40008d73867a106a6b7c4091ade0914490886190c235046a94d7185ee0bec1a34d6f8812234466288b91aa607a44294cff83d233fa430c8611171350600081ed1a8209826b6c11110dd354e0c188ee85cb354c02582e501b7036c0044d6b835634c46a94d699abe21a231dc63b114d359e458818311c9359669488549ac7245c130827111fd3586049831a9abf0ccc6aec09b00f1356e4548d5983062372492c90f1249355e2cb88be9aab33142a788d49aa7006c0274d51848a23326a7c08510c935362a789529a9701c41074d499166060c4734d478306240413888e69a8b0c7c1468d4385720aa26a0c271121134fe03585850c6617941548d3d88d21382429ccc5034a214c45c4d3b918634e60c1889e999b14fc29e81a1034a01e40a38ccc870f06a41c34d0187322052679c33b09c9333604a81d0996707d40d280150a6a0cec17c4c7b866e218e0fa84e4904307d40d24131919a33140fa81a51166051c06cc17f111d00f64b6839910650006000808500fa1f14044886918b6219401e8cc510ae2fac25e88728003000406c8131108905064a5886318c60c9407b8c7a8263208406c8131025e0502410c03d01b220825f4ccc51189) (ReplayFast.packedGroup 6 0x3660c1863a800f001c09880d9044223fa098c0071226001c06cc0031acd001e00180db0a0213e400380d911b21004245888c81b3036400085350262001c3368cc50b2a036415c853500d6160432085ef0f8e249446384bd068e34c448c47c7800e19b4662859500d6160432085ef01b20ae400082450a6a23541a4854f083a105c468466d8006001c06c80db09f2140424580010a6a106c147888d18390a3e46e814191ee153c477400781b231cc06c8d85000214d4098885d000d03860018cf0800f000c07080071aee075c454400781c203640358d39196607d4497800681c3000c46e88c3196607d40a040d980061f1c66280d911b2038408d825b124a231c19c8c8e81c3000c3e38cc501b223642ca82b900d616042c286410c6617bc2f280e1048a24941a48347097612d426c83f31a860a3c5d140e1918e23542a784d911a2351419c88cc81b31f1c19e80d904b608bc61940d986760cf43e38cc500ee000c06c8221045e038440d81d50cd9206e48489291a0519b6477839910310386336881481b30cec03b800301c20cec3e38cc500ee000c46388c303b203623e3c0db0a0213e440d848b0f8e046c492888d8a6a13643b347c78006206c2bd806b0f8e161431985ad111a100464d863a911b000c40d857b0f8e21760018cf103060914454457b912e15ec20047c7800601dc1a0881b1a76069400a806b0b0219042f7885d111a0cfc3e38c1c911b0ae429a8d709037000c19e881b023a354c45c481b800622340ca881b117b22f40ee88a29037000403b881b04c20cec4948d47116524a603585850c661794697488d80ee000c69d81a5028e223449481d718ed24a603b800310b9223603b833b00d6161431985e5111a138423481831a8a22ca446c07710bb31f4451481b867601dc0018d5b0283000c6bb80d881c3336406cc0d900d5000e000800303d6038418e881b10ba139469081411289217640d831d03d60c9c42e8d5f19f6318a42ecd911299206e18e8321063e364449c40e18006206c070800303d63314000885d125208bc44684e5121e2fa40f0806b0b0a18cc2cc8d5d12812fa60008d5d119d2236465890103c201ac2c286330b3222324a0cce7105524a642e8913000524064a58861866e24f242ec0010a6a21744808cfb121e24a41cc841b10c1240642e8003045e03846628901121e24a41cc8861066a0ce45f488ce92532174001800103d608bc0708cc5105620546af8c8692030cdc47c8881873220aa42ec0e1000607ac662800110ba13944408941000607ac42e84e5125121760708003198a217447c859500d6240448e8335124124060708003198a24045f88335067235d45f4c4bd129923e619e833712b12176070800303d63314000885d12522206463891d124a357c647485d866e247412288ce81c3000c070881b8236366a098c41b04b50386070800303d608bc11082530262331440d885c81c304c40708881000214d420d89449103038447c8929122d03860988003198a000407088811282231c49284bd1b2224624a0c003198a000429a841b17e10386098800303d6331429a88f90b2a01ac49488c7124a12f407089189253153c6d048f9826222066c680028263000c0988221110223fa446cce71049206e46281e100d61614319859919ce206a440c131000600040f5822f04c2098c1298d9b044214d4440890f1876218419c888d03c201ac2c086410b4a104420e84bd027a2192446c00304422fa2440c1310006088419e89090262000c11782531b3633146808881033601aa440c33b0262000c1178d030b0a18cc2f2800303d634ba098c131122e000c66288810263000c098811b023223e440e413180063314098859501b601ac44685830c8617b44948921124a0ce448c828d1ac924a60018cc502621654035888d048a240666288d10b0219042f78d80911b04c4001888d11f20e6440e488d848a355400141318006331419e825b026216ba440c2451195096e08d811d124104c619d8003198a04c4035819b04b6231a098c00303d6036669e80078b0a18cc2f28d451a8604c448c40038002000c003831d01b233ec0f6890f065e24f46af8c6281b30c741908c571add001e06c8007000607b4000826104e2357448240d9800e000c00080db0a6a14ec1a08c57086e036442a88b90fa3108c3b040d981b207b412987d110bb139449247d18fb200040f6826104c61f446a047d9800207b4130827110b91f460f2806b0b0219042d284230279001e001800103da0984138800702222172003c0070006243c0f6800104c209c44538001000607b4130827104c60794035858102fe190442e88810b4a33bc09b40078002000c0f6826104e20cdc4828003067a03640f6800104c209c400388fe81b304746b64007800607b4000826104e2229c001833b03da00041308271000e077469e8901051a35140f6800104c209c406d85e30c8617b41748301118a33fc3e8400780d6161431985e50b5a03646a1800702e503660f68d3c8007036406d800319f6245c49288a90a6a140427c8c5c8007000c06c891d1152036c29a850109f20cdc48b848b111a249206cc0010a6a036418e841b0fb1050629a831d0002105c06d80d70a7e318c49e82f518b610b41a88109125205044a082c90d751f666618d2112da0cbc3ec4cc3863a)) (q (ReplayFast.packedGroup 6 0x407880a919c2318c01e82e51006007403585810c8215bc01f82b9129e22b420b42e58a6a000420d8ce100d6160432085a50ade14d400080f101523054079833505ca12f443987ff84ca04da01ec401180a1ffc4098d35097a00f2409c81b10651ffe413839912a11fce47388c3097a23da3e3c0db10ba048a1e6c077034a231206fc0df1b0a1f1c45887c70306036c47243c9879a0f245d147c781be361406f87c70ffe036c3fb84e503ea1fcc6a447ff8006000429a841b01b11fde042808710b51fce14683271aee0004602806b0b06190c2b08d3b0fe6321440947f38a6a000407880a9013e050c004801d03061fda3e3c0df1b0a036c091c00318dd037e06d8003000214d403b831d066e0cf42d780d901be30140788011013e06943e988f901b601dc29a800101be03c400881a50fa602a4001833d01b20cdc091817b08d211ec3e347d399b2316446147c7913e25740c788ea85cb16bc3f988cf003a34aa091c0db066e0b940918d4885cb0b9445b4123863a036c6bb8003067a036419b85af00ee24a206fc003067a036419b85af063a01dc41e8847109221140ec892881b7000c00085350246037c4208caf124a03c43ff801301b6078425e891905f2245c18e8333067216bc48e8921057204845fe40db81be036c0f488c681bf048c00085350a7a037c3e38cc503d619b4484840106820bd46b08d948b3714d400080f1013e301419584bd102a03442cd86290b0e01ac04288568de7000c06c8535000203c404f8c0512da234c690859b0c52161c379806a8f8f037c0008535083613e409185050fa61f1a379c08510e519b629f85350cd910060018cfc81bf000403b84010de6331406f88ff1201037e03b8123198a24246028535000203c404f8c1501e622b406f8d5f110322044ac40df80e201dc1078263122624e425e80de927320cc66a88729227205466a88569213000c0008849109e357c64046f3880222b437948ff919612f449c8d5f127922b603b8003000214d419a8d75067221244a680f1097a00440d288ce8de7048c200807700021bcc6af89610a9e2562379c1230a0a13e437987d3980a08fa379c003109e20e44568c8088030c740918003000214d404487d30802036447f8cc519c21bca47fc0030fa6100406c8123112e23fa200c0771b160ce420084bd127123fe044831d000214d4379c6f310f923e66208824918b0c74462806b0b0a18cc2cc88d3097a034441348d381a220ca462c31d00d630e464a487d800621123e9c0770246000429a87d3180a03c400880a9034a338442e817b08d221f419c882b113f0ae4044831d000e200c00e8bfc90fb048c3e9885d0a6a0004078801100ee05ec23481a519c20ae4044831d0006036403585810b0a1904319856f0bca218668582a890bb3014653482b823e20cc413881b897a20523eec06b17c216023ecc8d508e2227a3e9c003109e1f4c66287d8872b0e545d147d38006213c41c87d30fb332043e2c3390f891f4e00188ac8f8f000c42787c58a9e212a379cc0501e201ac412809f186d18ee0f1889e824707bc00180010a7e14d40918841182a03c4054863b000632bc19e8d23124119b660a80f1015218ee3368078824707bc65a85af024613922d7c085011221a2091c003067a036419d831d0246077c65a81ef00d6161431985990de618ec2d746f38006000429a8845180a03c4412809f01a118ee0018929108e25446028d02824732d40f78003000214fc29a8123198a20ec60a80f1015218ec6ca866d8126043231dc0031076301440a833d11a20e6420041978bc215ba06dc003000214d442080db118d048e67d866d03de000c19d833d032e100409180d903c618ea336c07d01121f7231dc31d03de000c49485af909223e460288808803000c0008535108a036c46541978006000429a883901b6227a091c003000214d442388cd01b7314c07840d9823e048c4178c051095001e2b58d448007000c042808710b6001c00180850fb1001e06d8003010e01f404480d9000e065c3e9892518b6323a0cbc24501b7000c043808510b6000c03e80850f89036606c833719f6000c0438001011233c406d40d98006022403e8087000f23ac48e82450fb9000e00180d9032e001c48788d901c2060c6444007800e065e06c831d000214d42d7819708362482098c8d5198a3072070cc4f11ed036e47588c303ea333206cc00301c2036c09888d901b104c606d800783f6001c0988c91116e08bc6c2882b10c20e6447c41318306038206dc4010262001c14780e10006036c6628c5900d6160432085790a6a16bc48e8925097a246462d83331ad61f4a2d7c2450803036c66288c50b5e100406d8001198a14d4113841b1a6d100606d8cc5000e233c463813111aa0cd468f4131800e038406d81f90262091448e833709d211ec0c78922826307e466288cf066e13a423d818f11a5036e09884f90a02122c06d888d0006355a147c11b0222217a098c85d01c204c463d8d38826303840038d9881c3001c00180db11d6038409888e511b2228c47b853f0a6a140427c853d08e2122c0bf828f032a12f40cc88e70de6316c0e6428f918607cc43e413181c2094c003800311d6135c19b8d9c81c3000c070800711d60a3c19a8d8281c3000c00388eb18f603844614007800e0c841928d8f1add) (ReplayFast.packedGroup 6 0x14ec1408d730973091425c45a18b3223ac43489590116346a2ccc31f00d6023c046885a897314ec21b85351186215c46888cf079b09941e784230e0d096e00082450f25000e0018073021e096c42088471072078c5f58cfd109e33b467f81a1065620dc3e181a7004a0f341e8807f10690f36181884284b7000c087807519f6318c44b825b123222a4492891710ee0a341e6881d014a12f4463885319da221401280090ac2190c2c1806b073201fc65143cd915201d467d8925122e11c427c8501091614fc29a80cf1952217c1e784bd118e214c67f80f702121b4a12dc4f90a0a08fc001807519f601cc0968597048a12e41e6400384b60004001878284b7096c000879f0007000c0f484b98b32069212dc00303d206946768cff0342069c12d811b0b32318c00087a90972165c2cdc09b1b3d166604b85668b2f00043de854f0f69096e0018d1300e207a40d2800104b6159c3cf425b84b632d400181e90342069c67f8ced032a35e42cb8cfb00e207a42b381a48b2f000425c87a88acf003402044b980021e3c3d6878b0ef2078c012830101060f46634804e8007000c12d8cfd02360f2e48c8401118d096e12d88411afa036212dcd7d04b500f61e883cb097212cc5d140038a0a13e411f8003007a33f42b382451231159e1228401897a249206fc001048a1e7a01eccb501be10044248835011a00f467d440199f632d400180df007a091448e808d10bd04c60008787011a1eb2001c1311076000c29a841b079b0f3446a400390ae233446a832b01be000c035808d119e0cd41e6c7d511a1000e46a832b0b0a18cc2f2800311a2232c19a828d0fb2233c15482ad1191000e2c186430b42000c463413180021e4c04b81ef00f2233465a88cf063e00043c980df067a04c403580830f9a066e0168c1882632334465828d107623441e7831f0b06190c2f682e905fa232206fc0df03be077445440df8c76231a01ec33d063a01ac2c286330b5a037c01e412383de083a06fc123048a037c41c41239152037e0f7814301b734f40b9403d8b06190c2d088c7119a20ec4688003879e165a000c001007a000c06f81f704c2098c11781230262222406d83390cd904c609180df026200f2091c03d01be00040fb822104c214fc29d8285024600f406f800103ee08bc1308263198a19b40cd80db067a243a091c03d01be08bc6628003186a361c20040df807a000429a812301be03c400982f900ee0ce4130826301b5048e01e80010a6a037c078801118a2037c602803d0246243c0cdc0030ace12f46144123807a000429a81fb04c2098c6b980db8a6a0004078809f182a03cc602800301b63354090886e81b7203c08b882e800700f4001812301b6066c098c13111b1066e01e80030246036c00081f7045e09841318cc50a6a066c60a80f10f8a19b4079809f0676244c0f0890e8337000c01e81230b36036a091c03d000202140448d630fed036e00180010a6a036c06f80f100260be403b831d067615ec0914003807a000429a83cd198a07dc1308263045e000c2d78d4f0b32305407887f701e6027c65a8913097a243a001c03d079a07dc1178cc50de614d4001800101e2027c60a80f3007a0984131819b1225000e001819b10751bce01e83cd000207dc11082610a7e14ec37982850f8b14d400080f1013e3054079803d03ee08bc3368071063a307c0358c37101d1bce01e83cd0b370884001883e879b00f428284f9079a166460287f719ca09c411d4599810a000c41a43cd807a000429a850509f20f340e9826104c616646028c1501e208ec0798011013e09c40d288bd1225166601e800103a60984001883903ae329441e43cd879a00f42cc84db121d16661e6831d18e600f21e6c0db007a037c09181f303f61fcc4878d3b097a3032091c535000203c404f8c1501e6301401e826104c601ac2c085850c8218cc2d28599026e034440740df8246036e01e80030002141427c81ed04c209c4656823a807b000c000853501b600f44208caf180a03c43fb80110026037c48c82f905ee245c03b831d06760ccc19c82fb034a165449081210b35037e001803d195e210429a800101e2027c06d87f701be22a466288c70fa612f449282e5188204846c3892085cb0c9c48b40df81b6356401ec0db0006000429a803d0f8e33143e9813101be14d4001800105ca252c42280f100260be419c854f12890b9629a8001079a0b9407887f700260be417b831d06660ce417d859b80d6160432085ef11020ae41a342e58006000429a880d05ca0e6420d884a879b000460282e511e6004c06a42e580061f1442741318676361206fc96901b100f606f8131198a1004602882b01be04c466284010a6a0004078809f01b61fdc6028ce1007a209c61b806b063a348420d8950807b037c0988cc5080214d400080f1013e036c3fb8c0519c200f4172806b063a0ca41958c0085cb33142c286330b32252c25e8c94826300f443e8c050262047c412413181b600f40988c0d11c904c606f889701b600f443e8c050fee14d400080f10022027c1e682e5032a166c070832b0261166e65081a70a6a0004078809f182a03cc3fb8c0500d616042c286410c6615e42cc859b03061fc402587cb037231da2cdc0d110310b962cd8d830de500f606f80db0f8e33142008c050fee1fcc41584010a6a)))) (q (q (ReplayFast.packedGroup 6 0x16c415444dd83ca1372319c07f18d5001e19380068c5b02246c9462b864634a2314c0371789096e089825a882b0c846a1400180021052312c03702cd185e324862c801318cc00445918c6616422f5c64119391576320855c8baf19042f545d58bae17522e6c5d70b9917162eb85c48c2b185c30a46058c2e18122ffc6170bfd188e31586228c3b18ac30e44ed8ca613b22fbc6530c49173e2e785f68bbf173c2ef45ab8c5216aa2b0c6430ac1176e32185da8a73193c29c46478c9a14e2316c6470a711596325853889db18b427640098aca00222b0c561001115762ae80088c8b0294601463b8a1e2ee2230c51108c114b6287852c87c714d41f143e58a6a0f921f3c53507cd0f8629a83e088bf144422f44678a22119a231c51108c511962888464871b144c1c643898a260e221c5c513071514be287852e8a67143c29945318a1e14c206cc11b01b118be0188bb08c1b02645da45ed80021ef22f2c0010f69172600087b08b6b00043d645af80021ea22d6c0010f4d168600087a28b3f00043cb459b80021e4a2ccc0010f1d165e000878a8b0f00043c3458580021e022c1c0010ef116060008782897f00043cf44b780021ee21e4c1fb18fd0e56268854c85ff170431585b485cb156c1268b9a8507046c673427b8506151413d40e18c82167a035c081035e00940254003800600042c0800300020bfc0708395198a1f4c29d853f0502000c1728c0500021e5c63c87810f0e047c13283c90efa028403581290f6a0ca4620406b800214d460a80f3026e16ac314858700d60c74194841b0f690f2600087930f2e14fc29a853d193e02a43bc81cd17da06ac3738129096e12fc1e487b48b030b943cf42ff8f520b962c082ff0a7e010460c806d05c916060548cb717d9096e05080d081c3000c070800104b61e7a26dc1cf0973024c10740e18006038412dc09705fe0102070c395000600043d480e104b61ef21e6c1290b35096e0008cc5079903860008787022a07ac6628535196a038412d846909d205ec03a801101e11006000879a872b217400142ff805e14fc29a8cba85cb043460a403d82be2e7a001c003198a00f467e82e503f200043c18c65107a07e441b84e1031611ec42642e5807a211c0018cc519fa2114146832703f2210441d81df196a0384424884d056e20d408a808d1a7d03e60f5820c81c307ac23d84e0807b000c66280e1007a2464463840103f23244172885f022223740458cc50fa6245c03585830c8617b414688c7123a361419e8921079e0ba425b84bf05fe0e5201ec003198a354400180e10a7614fc1408cc501f2091401e43cb80da01c420d403d8a6a230c46a885704ca00f438440f9800607e4648800301c214ec29f8281198a361419e84b881c303e4001800101c21e7a12dc0010f2604c43d687a70f72077c18f828d056e317a07cc003198a096c070c53f01b6025c0f58cc50a7a083460381ce81b700c45e4400381b6000c420883d0a7e14ec140883504ca038407c85e5109d038600180db108214ec29f8281107220f441a826501c200043c1809902fa061441b8bb510990386425883500021e0c42385350a7614f4424843708461c1c173870303360c5a06dc0db0006246407083cb11ba22a4492858109b606940a38cb089b701cc03b8c5687972464000879f12420f3c26d83cb0b0a249428084f9090622322c2c0990a7e14f416c8bb50086003401681d10345160625e88c689b7248442f85350a76247421b87d081c322a407c80e087fb07d427441418062010a07cc33d10f2315a070c921079e038463d88c700021e7c04c88dd0a7e14d429e81990dea07240c28bb51245038642f811111ba022c0eb8921065201ac2c086410c1a0f3c26b891d0846154c32886550ca6192432285c90c5e091c25b84bf0a7213b407c82ff06ce0ff206dc0db0a0a13e407081411a9a304c4a8414181c2141427c8c130006036c2c2814081c3000c06d8d77023614d407088b311ce254c43282651aa235344a8859911ce219404585350fb616b407b8077082e136c20e813a81c314ec29f80030502036c29a85a101c216142d7859710aa106c03b81a1037232322cbcd7704ca165c45f85e58a0213e42458c3c8b2f099408d85350b2e166620d8077066a06840d381b9189205f444845978a6a106c03b81a1037205f444e45858006036c2c2819b0b2d161629d853f050204242c288730a9e21ba2c2c53504ca16142a787df01ee00f435a45858a6a25b43f283cf01ee1ad2070cd770236000429a87971146038447b854f11de16bc0168091083600043cb833511d623942cc828d08e2161431985e500860aac15445af8a6a35fc2d6c53f0a7a30940d045a18a7614fc001828101b6140427c87f30916091446a885704ca30f21e6c4bd0f25036e2d781f5034a051c00180db1166239c0be888e81b7000c2d781f518ea14f429f81f5034206940a381d1027e000406d833d00f20244336879681b714ec29f82810a6a18ec336809100f20cdc21b80db116e21541e688b881b7046c6bb85a10b0a18cc2d680da8cdb0004649878e8c77000429a853b0f2e216c4778091079e01e419b843711d6108c12b87068b5f2fac6a885af066e14d420d853b0a7e000c140825b033614fc08482450a6a230c3e6885711a203dc13283cf0d6916be001853f0a6a) (q (ReplayFast.packedGroup 6 0x2ec3304c6584ae320a631c2d509092fc609a871090db2fc420f842710d92fc6435842312c5169e03f85a68f53024c3d44bb581162fc242bc0850271001e0448006809f0d0442b4025804a013a4d2c2bf13492c7658e8bb490bb123c42e470381061c0a3f8c0230fe11e2e041878a8c5702343154c5d83c2326a5e6c31f1799105e094841697a704a4601491980462f4a437c0af123103e604b80f890830fc442041cb812a21ba077c095039503b629a80ef002603b403a82f9024e000a60cc4771831316619e81f500f1315e05c821a989f0ed429844cf89260574267884298930044005816c987b14242434c3b8a1608ea608cc11007d019604a806498730cec1fe4173828605ca61bc037019530d626484c70e85215e15c8be88e53146422284808e4b1ca442b872491ff00b416c88fe98670b5c48947df81221f7a614c02f176d30961b683e2984304a40664c1f81060c941e84c1d889a005a5c7cb8f0aa12f3614582fd05d11ac60a68bcc89c300ac16184550541105e19c83dd082d08ce0ad815f0d6108b6119822d029e1434149801689bf137c03b84e0983313ec27985010a0e053c0f5817a975f07640478bae982b025c48e4457899a115a5f8c0fd17e1304e1f5836906fd30361f182f8980f1e3c1214c0387ba03aa600c16708c92ff6289850f077510c6218854c97e306bc0254be997d20b141658b7297d32d741688b6297c30b2c4934bd381fa2f4a2b0c1430ac12f4e03f804c978b117c5e0c5070715013e0d7804e8f1f09e43c74bbb8b8a086a456c8ad0a3d2ee615d82c7139d2ed65da8b5f05a62d8a5dac2c905962dda58ec2b3057e0af45b54aed95da060c58e445d913a11725d8c2b916c92e6e15a82af13a128de4ee82af13a9287e3d282af0f41271613b87a2870f0e1c2cd49a5856e2692454c8a90431269615889d088b310f4263845892db11142304929925226924b4c4b1095e25862228464891316f410d4485891213ec242495d85662ca24accafb03562c1a4a9c4d500ba0c6a4a8c2570aa9253e27e850b047d253614682e8929722b4291494585720ab44db4611928a26e2215c5fb0c220fc4215494585720b1459248bf8a2e090445f494189a615320cbc289032d24f60be817f136124e644e82168cb7176c14f426784ce175432d492982fa26ca422c2511089184e5e98612924b060c0bf8ab29247134c2334921888a121a48ec2db008d246609280d4922f171c0644913805a23fa274c07100de13a2484c1db01023182480c2930a1905ce0ee817291ff024402148f98202033247bc109021a02a407848ef8cc602ec34948e78ab62f0246ec02f0089235628b84ab0a59234e1db85c691a310f422b48cf8a860a02466c90f03f6138245ec4451179232e12884d500ba0732464cb31138a0acc59e48c7933e231656d82b315b9230e28a88bf8ab214ba45ec4a308bd22e60d78a1e8c2b185421548b78bfe0dfa459c3f7101d22c651f8a3701ee27ea456c6370b7a0862454c5c50c7e148244fc3b30b8d227630e85c091232f4c10b414b8296085a447c6370b7a085a446c43d08b122161f98564910311d428645fd8bfa159243ec1f1029a05ea43ccd3310ef3044068487383d62fda0aac15302aa1432437c83504a20182434c3290bd5219604981b500c5217e09380e890bb12643954857892a123c393461b8c36147a180c30105fa27fa42ac0370191185630a86468d6b00a435a485383e601e22c7c2c906fa163c01f484f814202944f7458f8b1e02f205ac0b501e12136225884b8a321432033c46509a2134c0334849865e11ac154484783820846049806284170844037820a8ba72f4c2e9484580ba0432421c43b08b121061b383a1070120fe1c783808cb3185432c483b8ab21532066c0a901d1031e066800b018d20e61b685c689cf0cf42734837812a0d7a41ac09500c520ce1b6838a905f141c22f45cb8b962f4c10c482b8c2210a22fec5fd0701209e31b8520904b14441ca481d8892111c00b481b86da0f82406c3eb1019205665e851c9027051c0cf480f997a1482406c36907ad0cae19585ea9007002c0b347f786360bd23f9c03702d915e6011807f0fe2096c61785788fe303f402547e58a2205b20cbc02105660aa40cb803e8fbf00b403044e383de0cdc27147db824a02bc07447d989aa0c623eac07100de13923e9c1ed0419169e02585a702711f4604180270612013a3e6c0e901da02dc1f047cb80620b6c02147c7841a1f1603b835c8f870b5c02347bd813608323dcc3c708251ed619a84188f6307b413887a28f5b0cd416b8360839707040e547a998da06f4083824f04211e9e1b483d28f47026c107479f81ee04da3cdc3230bd51e5e09580788f27189400880c28f1f09dc2a6478b80360b141848787807e1e0e674804c8f03002c020420983de08223bcc12f0ef11df62138344879304ac1e445a798e2169a118c33d0dcd08ae118822b0a191de60fd8bba8e1304ac11e4707842e05460a882468e070c2402646f5884e04e20e1c1c503861532139c2730a991bce2f58c208dcf07ec27346b586fa02f2329c03100811946237864f85120aa20e5c31100c5071e0e5854b038d19360fd82608c9717bc1a2411d823a17aa324c325068d190e3238615085119060538cb701a908f605380d4846b08d427f823c8b63) (ReplayFast.packedGroup 6 0x155c1dc852c9b9b0f3c53c4da9803a028c07a808501c636a401f44e185fa13826cfc099025e367a3c3c2c906061e1a42bc421022e215a5e9c0af17a5163e00e858e98230a24157837d053d096e042825b003a30426e5c3f30c2d37260428137191600fa6e3c2b316d1371612780e89b87142427d823a9a2716f468984ec9b83134c6dfcbc108c936f628c848a9b7705540d24bb580462ed26dcc05d0fb1130626384c09b6f156c21b4db589aa31da012c08100491fc603f87f0983f134c60f4563858a158a32cc03117b5155621486590aa936ce103820500f115961f68564808700bc0214db1876610d26d7c0bb043136b60e881cf040a06926cbcb1d13a6365c4f34dab8122018a6d4cc2b0ae1369e127810c9b4b0ffc21a4717825e0982389c71307e20fdc38b4da38a32121a6d0c36d06e203c260fc44902c611825ecc10d021202a442a433f88220cfa57ac07505ea000a557c027183d190e2028642955b095c5ec8216836306640d84a2786de0e2a510c545021922e657988b91559285e50b8af5144e06b455a4a17942e06a40d78a20942f285c0d58aae8b2f095c12443878b3e000c1c385969adf039c6b74d9d83d2068266fc54d19be04226a8c06d1aa11c0e01387029b37142422f4d99824e03c2401c011100534be17b844708c90e1e0b78386982f0054008853501e2305c03a88f391e6000a178c29105e1345e68b823a95f7141c2324af986da34ba3b1c409080a1d8a4d4caf913520acc57d4b1f937e2c2c0c18ae295df07dc0bd4aed95da279a4f4cb1f15de060c4f4426984ae09a26cbc2b113b136461b980e71b22364e6a083e69b230f8c07380169b1f0dac1b3874c9b1b03941f14d778a3235f428649259aee264c4928aa29a470ea46914d8b8476361e059850c9b0b01bc03682609b070adc16889b89afb084c6c14d779afa35da6c1c215002d36060fc817a9aff04ac1304d7d831205f44cf4d7b93862c3c0c18ae69af32e1c00b80bf07110c5e02e83169647142c11b4a8d96462c2c1328a8c848f095c1234699880a102434c471d87421c726bbcad3124a26aa6bac12d046935c628b8d70815702ac056850c9ae3085411b44039ada2b4c0c389aa87a7100c1e94cb187da32c26b7c37307c535b60c2818f133d22ce1d288b28caf195c2a8468f874a1a3a343c6870d2d35ae1d28694977b0c2c2a64433907210ca343c3a30d0d117622e8216974f10245d3443386a2171c1b784390a860c4c5de84329acf058467744c3832a0b8c2614d65896212026b1c33b00f1124624887748e7b1d2c1f687328e6b1cf41f583ed0e691cf63a683f70e790d561aa834d00f130762258c1c9ac302343ee4d5f999e0d126aec08f068d0f561ea85ba9ab70cd420947618ec20fac3a84bcf979e08326acc4cb098e1bea260c43d0981351e1f886ee92730fc46a3474987e20fa43a4488d927222326abc33b0e5e0be264ac34b1929355608381091aa700cc064468187461a025c8cb910a41354603a835a90570cf420943d387d220ac1e94d4f86720bd2303c33305e90f5630383d48e470034391471d874e1c726a6c4451a93134422f4d2b9a560f9a6a3c3e90e95351603884189a87185c32a85509a830ce41794d3f87ee1d0269ec3f30e6533f622284629097035c67e471b8a22111442547138e260fcc38d4d3b8b8a085a69cc4d1001e01646564d3587e20fac3b1472380220322390c72107420ea434b47219a6a1c843914d3787d21d3269ac75307561c6a391c3a30e4534c606a8234980300540078447180134be1e185c69a570ce420c4d298b8e150c4174d2387561a02656ccad063102f605e8c0f0271347e26484cb0dd9346e25085329a270d9467f426784ce154a685c15b042d340e1b285c69a03134445e4b8f880a0ea45c74cff99360e2a67ec0b9020d10ae1d0842a99f71114246846299e313442324cef911e147a676c519089a143236ecced0ec60fbc36e4ced87d20fd436b48d18a0e13f40bb848a85770b3416382bb16b922de1b680370715186e263861b11a1133e30e84ce86d30fac1b4461f91a222dc30f4369853a0da2674c4d90aa1339e27784f3090133965008ce18732282266cc4050aa131e631184729777110426c8c789203146411d472f85222402363cbbb0a711af666c872f0d7a0fcc363472f87ea0fec3974cd987ee0fc41fc86c0889f0a4c227484382be210a420c33305e510ae202842b10811dae1d0876a99ab101430a40b7852202dc00b4ccd8666171c661c36f06da0be265ec33306c132ee03882f8996f04d434f4cb3970e171a5f1cbe30a4532c6204856c995f19642144cad85f20ccc18d4ca9849a20ea653c96908cd32960088013034a01dc17c4c7580e601d463a4ca383e632860938260905718244154c9d8026003c0644c9b8172086264ac35300f1324e28785570a99042e05c80d70215323e14982f8991b11043f58c6a97ab095c28f8bd5048d31d60d2801505f1195e63a86568e430ebc3904bd997b2154a644c125015e03aa5c2c15908c917e65c285f91081321e2958984990b13643954c8189b21db2406c4d90eb10dfe244863686d30da440685f906fd2fd626c8bf498fb023c3ee403d893600f263dc00f02d920ee287883a98f30a9c2394c7782ca119263ac6390a3d31be37180bb0eb531ae31b851e8cc3))) (q (q (ReplayFast.packedGroup 6 0x282c087807500da099426e8421827a1074210836105aa281a26ec14313da27c4042812d1412159c4fa81e3021e1694141ce850bd5050e0a1828313de04a467241438ace27d4087807500e616745df8c0902fe060c4f989f90f7a06cc4f889f7010a050c0b984dd08d22eb45064d2783661ef243cc08513e121262b3818713e9194e04589f08acf396c43c856700da194c23d8a0d140201b44f88e61011a3a0c4fe812f19c1194e0678a0b109227e40c5865313e5159e03680730ace05ea43cc07312e221e45fb89f31cd6349c4f6487990f2282c23d8a0d1a4e27b4095812d13fa153c5044d279d0e28240978d2713e13a1e1cc8a0090f327ec11389ed10f227c2742c32d1401349e43c8a0b12e202144fe8d27141a2804741c10f03ce0cbc1cc8a090252213c620487992e202140878a0107322824094884f10f13a060d9820c90f321e44ff4e599caa27f2716ce591091295e0ec81e713f2283404d83371b29212604b804113da282c0078019006238b474089ff14162814161809714020c8414488490bc6176c15082fb14ae35046704e818f8639fe5038393140139f64398e6b13e539ee144808d064217cc2e7860f055211a443e89f703c2361c2c544e1851613826c3c1131cf502c60588d869cf727b408a822f13f939e604d8a051cf228044f8809712e2044c04d8a0500f60ae41cc8d2d141215bc2b985eb1cde07844fe8231141939e61908a009cef025c03c4e758366082a739c0f301d139c608a81d90bd539be0ef8c609cdb0cdc21684189cd705fc734c9fb044e27d2724c02113fd2126154884908d211bc50689f50ace3602655ce5d1c9232ac4fc4e499c92282404b8c150082281c00583931a1a27b2724c38f182a281a655c31f011a05347248a09022e32aa724ce49022604444f68e6790de27ba724c14d063e023467a88110bd617bc733808d1c92281a733c2db1402399c20e804713fe01b403887b9179905360e981d503ae076c4fb89f5029a2832733c5ef1cba0c84180c301068939964f98e63831627e2730ca0505b2011a72fc08f0691397615689fe9cb727b472cc22713f5395e19c82909cab08844fd4e4f830a05f40c18a0b13e625c4727860d1409393e238832f011e15ac505818312e22f1c50389f11c920ad472785f29ca70acc4ff4e51844627ea727c60f175f394415447dd90fa27da2b5c1db011e0c8415b818513f627d411089f113fa04542b58849050e0a345d787dd1406108c17d8e4e8ad727ec4f8818513ea08844fe8115011e076c190856a9ca30a244ff4e4f9a822822440c18101b627ca2e5c5cb049111e623c88809c9b0944028810c976339345d889d29c9b0ab415989de916303ec458466b810a04da32ec66b0176197252bce4d14ae0c0c5024e4d86120bf45014e4b85122122724c321084e0ad41a44e47814231026eac50f0a260efa6bdc0330195333e17e8dd48b630cbc62e84710b61250e4118943127d2b1e6678346954321f443981ce933b143c12187989337266c5638ae702fe270a4cdc99b030e06044c9499b954606344cf4403880635ea4c8c7c31251263e0c08187133524a6494899d1542263c494899d15422642722c09900852676494818b031a06044ce498f830a263a721c36b0735390612780c69c7f0ae415689d49c7b0b0c5b74e3b812e011a398c3f907f61cc271cc4e50e5138de417889e9c6b0ecc1c64e3387660e22718c4831bfd2eae26a8baa9c5f13fc284848097d3123415f8be89543061c0c7818d154125664ac8a2c987b13fc61e4e2d93e611544ff4e2b81ee04e2714c60f0551389e1db838c9c4b126c0af8e2386fe147a5e0cbc119e138860e7880703a1378e1f38de307c1387e24d89989c3b0bac20683e098ef134c63b4e1b839e024c0304e198892058c6784e118a22384270ac7b71c2a256a70bc50f0d51385615c89469c27022404388e88def057c0ad86f69c2306f40b44e0f8a22143c2584def861a02546f7495798e22462433c39f10da255c4334e0d8bc217624abc421084e255a705c0890ac530460148c1092870e4c1c88942849706641254e098a262eaa148c29107b20be2055c0ab002d2f8e05c8be29c0f144c610c237047604ac6c580d497c708641cf8be295af0f9c61083e095531434114848a9333057c6774929955224a44cc4aa99552060c0bf8ab895532aa40c48ad69c07152c0844dab8a6a153205ec0a1022602f2639c02d1b5520d601a8834941f0cf463940fb9c0603ec5074e0589a2119a701c0fd141d2c8e27e8b229c0338045638b0f02fa2b9a700ce01031606045694e01956606145514a7787f2185a508c557076a14b2507ca1101ea283a07dc0fb14ed37fe6ff849709361dc26ffc77309261dd26fec49d0ee537ee00d804a9bf302ac0614df782921fca052c0a501c537d612781089be7044c6e4414d829a11ec0bd4df1878e03aa6f7c33306b937b607685809bd70a3419382a89bd3006c01f4de780da01d41ae4de5876a2f726f1c12901d115fe2ef857e8f8702643e14de1806205b40b38ddf89a6117a6eec09905b20d84489835906660c626edc55708711bd604686f488c3111425084609993025c6644dd9805e03226ebc1ef1a962eb260ccc1910e611923bec2b50ef9375618f83469ba7141c1f183e7052635026e8c25f04f520de18688369b9f) (ReplayFast.packedGroup 6 0x282c4f8810f06032a840f78c41140a01e4501814306420adc19e828d14120aa4211860f0be60c02503c22d141a07e46c08bf7001a27cc020814d1416025c73149ef8586333a148c03119ed08b60a68a0b045a11ac500422d845a2814500832f029a282c4ff82b105120aa42f38c09052227d404c814d141605cc0c2818113ee27e44f9844b83d23a02148c44b14020cbc0a68a0b13fe0ac414482a90bd227c443e89f703c2361c2c5865313f221cc148444b829a135c04f848513de00c40a280170896146424049ef89ae05342428a0b13e638b4731456b83b63182148c14d141608b45028099021e27dc7328d9506662342116ca01029a282c2b589f91c7628040a68a0b0ad627e415b814313e227fc32782910c1e28242f9822d199e280a0a6ca0113e2158c4f68c43140a050c63f89f9029a0e4c50382db0642044c630860f13de2f1c4fa817d13e531fe6558c7f141932ae6218a0513e2043c6208a011956280a63fce3b13fe310c50289f114020a446558d0f1411310e16c884898830cec0f78e768c9f0c84156864e93df0c84023804500de27fc00682ad0512332a427c9f106420cf45048e5d0846397a002c9fb13de27e40f58d87010a089c00289ed140a3104621884f079a3392620c09b021e0c746ca49ef9b0e02144f78e49007e31044ff49ef84ca27ba620c2b3140127be04f810f0aea16ac122866b8cd639cc4f74c2f940a24be4fd8005844e08844f6800513f915864fb81151cdd104e497809912e215844fc8a0b066e104c0378d24925f15844fc8337021e30bc4fa8183125e25c2617c1f900f1158650583370f821efc04d81ef09c615841ae8bad93f6026c3d1878f09aa08322b0c47b13ea2eb44b882ab13fe00844fd89f1010a218c2b0817f13e5158e04f856290d3045c4344aa181362a825dfc31d021e10642168e7e8827060c4fa409f8026280461789ef013e0c74196832719da282204fcc7f141228045df89ed021e0e4c503809f0286194c6708a0513f201dc21681ef03d2104c5068c4113ed33b650183dd05f1310661789ef07ba234625e8a02813f2efc4f688d1013e27c40898c4099c3043c03d814300f20cd45024c7f977e3a1c4f64c2f98fe27d45df89ed185e27e40be89f314020e4c0c18185140e25c45e38a0a985f33b45068bbf13da046450088d1013e043c0f78c2f19c201e404d8a0506423102670cced141a2efc4f68a01067a3382676cced13f2194c7274ced99da349a727ca01065e2efc4f6811911a2027c6204d2794020cbc5df89ed0232234404f8c4114022efc4f6810f00f6050c03c8a05066a338263fce5518fd343e1168a0298ff27f41228cc513ed31561b8838a977f2efc62a8a0d015e27bc0fd89fd03ea31fa62ac0af13de2efc62a89f919db07b44fe81e918ff09144fb4c559cd2393c50047b18f6227ea5dfcbbf1ca227f25dfc0af13de00445df4c53821e06140c389f91cee25c25dfc245177d30e60c18970985f043c03d814300f20cdc5024bbf834a27da468c8d103a600440d289f703be3962468c9f503ba27dc0e98c528fbb045c6874415895237fc50540d1842623446764005823e050c5df856f0ae6178461780d1000a280419084151cde11a43ee4bbf82860a0a5d7c9fd023e27b408d8e668ac7043c06a45618ade17842b882ab140227fc144856313ee158404f8baf03de28341978c54975f158c4fb87b113fa15d42d5810f0f46098c4f88245022a27bc73981368ac707a4693429194020aac148847113ea39ec315429194020a2419082ab0552183c2f9862a845b27fc500828906420aac0a1810f0672158c50689f1045a025c73b8d95100e07b44fa89f713fa11c408a8e291cdd08b619c8563141a28044ff810f0f821efc4b88baf08d211c44fa887303d636544f9803910fa05ec4fb80111cf20a4411689ec975f0c840a181968ac728044ff89f1021e0ce40f78e7712e20c840a1856308d2065a2b1c321028630e411889f713fa04540ef8c610ae6158a5d6c2d90136011a550c1ef18fd24be0be818513e61834505488193e2218e042803e8b13162408b89f08b130784197886302861624604839913da39f462e89f490c7043c3e0839913da035410a80b31cd61c6c62489f290c311a443089f503d6083c106824d1542134c254824113f521862348471141a0cf45d648498132011a328cc0902e5159e63085730507158c4ff4143811a27c2087ca01028628142b389f5021e01d40398321109227b409589fd13e2078c0468c610c1e0a0c4b882b90ca228344978bae8ca3050c502828312e20ae42b389f5109227b44f8808d0642043c09589fd03c631842b9860f08e22182141c28302862814190884913da043c2b389f513e2023409589fd03c63184307812d141219441c78a069093050c50283210ace27d408789f1011a0e64504812f025227f442781e31881194615582db141619444ff442190c627da0a1c56713ea050c4b884211416212444089f89093108450585670b3b06144fa44dd85b201d40368073041a1e8c1b082e51bcd10860a1897105b20a0e0368046828728040a189fd025e2824095839913d9050e4248a0b0ace27d4087807500da01cc0f1814313da04b450489f1010a13744fc859d050616942104283821e0a0a2cec2630f4513760a189ed13e202140968a091092)) (q (ReplayFast.packedGroup 6 0xd82447c88f0a3902ae01780aa95ef02ec33344ad895a2bda5d8c32518f92ebe1058b08975b07546304b9b81360d82537c38f072229ba5b7c05d09aa32b2061c37101852d762e3850719e125b6251896c962313243994b0195862c2c0be8ae287ab111418b40dd81ba0f5410c41f78ac207dc4fc4af7813e2d221e8c07f07a12bc61f983fb0db525ee520897b031e28f2567c509113922360af888c810302041e841e3898e1a920efc1e303be2b4255cc6a30cf604d433346e38ede2fc43714ab182b23192134c0f504d113fe27f84f70a0a142c6dd439b86d610241cd49fd822227f2555c1111b511ec601087b0954f04bc7364a57856e38fa0d8c4cb036128ce1928d5c940300445004a2989a20c6a219c3b308652536193894c9447156c21a420981360822506c07d1bd120de199883694170b5c7224a09824a2ffa503c4f90a02121c26f4a05842a362a501c24d1b592236263888c8c3f131c30f4a0180163642343c6910d0d27fe01b8bda93fb01fc71541ab835637ea0fac1f5102527ee1588e4a93f313f461d4415882a2ec415e8b9a882b10544fc82c90582275a4fccb5d059e273a20ac41516bd18463088b3493ef13441a8831293eb0b644a94555880a15524f9c451095102760a3882080a3014404e49f1876e20e24f6cbb3066a01b420c49eb82ee055a4ecc2410895269e2228cf0931f2f640e849418a22250220ac41516dd25c65808a3303562c423bac4d90ee90bb626882ed063124be19b83608e3b11340d2469187560e9433f46818e3a1a0434848d1900630da44ec239047607dc0a7488195a2091456c44578876115a43cc15f02950d1e19083468aff009c14f857f00992186447852090bb07c424148579b420412427c2d506b11f061d980c88f7f044c09c4049809206ac45c429183660a423d8c2c910ae322c431479b8dea303c35a458f8146163a24cc1090066041a24ac45f088e32b2075c0a901d512460198060813f027c2488499092a1dc2248c4910ee51d4e2078d8c85cb13bc27c82e488b7057c22d821a8e4b00c4022466b903a118a329c65315e22b3c0bf89ea8ca7263c4d3818d155519165538187132d115e14e84568b3b111425184628b130944083445b913a116a2b5c013001e030a2b3c3331815050e0a18a29143206a4511427d8a86152c13e456386a20c6a2b0c4fd0a1608e2225c55b049e09fa20acbb1058a2762209c4d506b90c5e2698464861704bc20c43019a6a34dc3a94283812a017a116c4d5062d07c628484fb046d0776045856a829b093c140414382862bdc0d68ab8828706bc0d58ab0821f02343cd409f8e4a21743964005800a05344b8809f13ea075c0f181dd02fe27e44fe89f713e627ec1388e74813f00140a68971021e39544fe8a57185d00160028a010ac627b4190832d02862812002c00513ea395404f40058ac627b4002807b029a25c40c189f9013628144f881130bd615bc002807b029a0a0c4b8409f93fa07c44fa856313da047c002807b0bd631842d28c3f045a158c4f6811f000a05344b8809f021e281404d89f113f21914132866a845b0534497897083e3158c4f689fd023e001403d814d12e2060c4fc809b0ace28120a1cbbf1411048e2168bb2800b048c00289f5029a30e2002c14d12e2050c0f889f703ee00120a1c1230ca605344b8810f028628146228a0314020c9c146818f0312104c4f989fb141a2fdc110822703b611a44fe89ed023e31843078e530551050e091814d12e2050c0c78a0a8287048c0a68971021e28040a1846908f628340ed89fb0442089c4fe89ed0a9e047c504800714060ce403c4143824605344b88bf7031227ca091c9f9060208b43e087bf140216240918413141a050c225835d175a07a44fb841506162342225c9ff051205344b889ff00420aac19782a90bd215dc440442186ba0b941b04143940205344b889ff05662804116812313fe0a242098a0d065e0c040a689710552183c3d8820f13fa27c40f480850ac1048e5008a050642050c2c4810f1b2a27d4210844b13ee083c09181ed141a27f45d7859c8897043c40344218b12043c6ca89f514020c042258a0d08420c840a189fb04e227f45d78e6f192e05ca225c321029a25c40a1817f13e627ec13889f113fa045422589f70b3b39bc64b8c5c8b1301dc1068077029a25c42c4820f036e06fc4fb89f302fe27d44fd8271000b27c400289fc8b1301dc10784158f821efc3c789fa86030c044fa8469140211c426f8a0c860311a41168a0b03d621cc43e8301140a1e8c106824d039e134c255841505aa2f72180c469045a282c43e89f709be2834500814d12e216244308a08845b0c04234822c860305344b8810f030e27d46ca831d10f227fc0cb8a00829f053c0bd422d829a25c40c3818d13ea21cc4f9414d860211a4503814d181227e20a6ca07045a28340a68a0b021e213c502833700f207e42ce484f940e0c042348a01045a28340a68a0b021e0c8415b8c4103f201e419d884f140617cc1468e28940f0534505809713f202645028a01056e0c841808469140e397c2f9860f0c9e27fa503c099140a01c44f8810f083a108c20c8a08860305345058a0713ea0c04037807118a50c06500814d1416281c4fa846f045a28344f8810f18820c044fc4c4193ea05340c28a0a981328041168a0d029a) (ReplayFast.packedGroup 6 0x25144ae89bc909b13445f3475f93862d1415c8b3a8e7f142414a473d8942230a36bc3f907d61b5a39cc3430e8d1cc64c68c8713151ae6398873c8d43030441943fb8d720fec5dd86a08da721345e046c38ebe1ce41f4873e87f70fb41fd8bbb0da51a8635086c28d9f0fcc1f683fb0d9d21362688a27195a00d461c8e1900be01c404a82f906c51ab622084d919d20e3c23946ab8d560fec1f686ac8d571aac1f786e88ebb213460e8d768b2f295c64581e91b7509a62cb8269043113ae1a88952870713ac1c1474f9226267a3a4c74f0e920fac3ae4dbf8a9636fa716c75d07de1b62715c3ab0e3138a628d84ae9a0710f468184ec9c3b13444b4c9691c09364e1b68d931849377e16a84b09b5b244c6d4c8dd021932de06080bf10391b9657b86948d83066437246bf89921a3233bc6c10d7d198e3318cb70ced1e1e03e878690bb07ac42e4c2f811e30ba0d5c07d03551df6046877c9403156c21c483d80262802223c4471a912066088883d0226301440c4d9183a2336c0e74bb18a7e00b4017810c96b3076c5d84787804e1e1a24ac4d1092901260fe804896a7022c738410f822e043a3bec3210ef9130e64584c31b7127360078d908d132d644e682b316a503366d482f300ea03346d644859042121214cc29b05321a226e5c0590071371e029810c8da30fa41fa86d09b070e7c21c8bfe8e9f1d243a74d259a4a005a490cda7015237d239dc5430a8a0722398c3eb124108460de82108d93132439d46c187d21b0234fc6c90e621a7a6aec535128134fe1fd86de9a7b34f436583f50ea134f61f883f90db53136626873307f61b2a5f4c0370719275e2028dc68d931cc4364475f87da0fcc3af49cf89aa2f9a36ac9cf0d8a0fb436a49cf87f60fbc39d49a597d226944e782c313ad33ee6c189bd057e2cd2626c3f907ee1b125d4c25112812e9e43e8dde9167125c3ac4861816608e2395c035006e0432394c4c90e8919ae05f80c10cd514862ad8ba88997132c338449f893e34f43a8449f87e234fa139cd5d091a148445982730e5638dc71a83b30a860b8421c8357188d09ce6ae88b30a422184269848d04e638d467e8c4d0e5109ce6ae88b310c2134c26884450a3233ec5f9880304e60d941b6849f0e3e2e9c38c492187ee1cea459c8b3092e1a9a459cd5d10c21314268869511661a32430ce1d1ab91ca628c89208a431ca424b876d07521ca424b876d1aba123429086371b9605644304dcb9c0a119c3a284c51b9519966a48bc5025713ec28485010a0e144444e80a701aa01cc09586649bbf05ec0f581c89b0f152c2a1827e8f7b07ac3de472b893e125c39547299aba123428c844508c6377c3948d87091a0b7a6efc031008230ec3ea84829b0f3574222848d1bbe146c1e18d5d088a14642468d8719f6121c626838c9b0f3574222848d1b0e056422f8d491c5213140a54d8799f63572139c511091a117c29e8d8684db09b41394e29893e1c4a272c17909c938362228519090e05e471c4729891a35747148e0d1a020d7c3ea87289c530cdc3944e1d888a123422f4e0d891a35341ac4dfd8faa24ba350c3ef07f61ce2332c44902f607c209ac665026a1a826fdc72508cd1a7e1fb86c2875b1a7c1d6869282d70054007816a9bd315840a74dc788121d726d6cc25067236a61b68ad69a8b01b46a24d958a2614d41b6850c88ff11fc16f4d9180b632b21f3c12907cd36361b785c69b17072460481cc9b0f27fc1c54d81972a10e26aec49b0d4934de1d486a281bb0fbc06e440f887210d42078b949a6b0e94349485d8a3207b40f7885c8ba7085c2e98cdc9a5302e46ac884518690bbe20683e11c3a36dc17788409a4f05dc6d14d25817e30e238ac25717211aee12f80788d731c5435c86ba807b10f401e4d0f84a233de02e810894cb156c0a64619839a0524604415582aa068a2fbc5131751130630c85f709811c561f783fb0e291ae61f686b88f8b01bc3e247d38fa609fa530ca6514c206244c04ced81e237d2645c2511915136e26d81c899cb21bc0834ce18a0e122a33ec29d0cf9332e6db8aa118bd32ae6f38436992713546544c8b89aa01740e74c7f849a0a1263ec09b1b2902c605880d498cb0a2414f45fd86ce17f262fc55b049e0a12541ca83158a108c5604c5d82fa1e32629c8390835310628884d311cd29ce1dc8bdc94e3041c0e5810487230e445394a5784a2017426a81d093bb09442698c92934306244d044ff872229c2027c04f13c6371c5b941f383e613fa027c04f14ae27725e2c4d117892f2e25383b71a5214b253ac4fd076e2f2a52fc10d0a960c6a51ac545020d1c9e51a849b093e1c9a51acdfd0e59285653a8a9f146a15e452f41a98352285261fc2b11c792dde5b58b77055a2df261dc47f0e4921a61568b5487b30c2401382ad0512193c70682a085e30f6419c82f086d3108c43442e785ce0da2380c2010e0130e65c3838a96ab0a2461b439198720e641c88b5498732d5c1c98b5a986f0cbc62f42a386fa00a415147dd811a1f7223fc031008201bc5fb8145186e11ec23f8de0986f00c4020806f17ee05145ed816c985f0c941a44c0f806205b2605c7a300ee2e6a604c03502d92ffe5c5876f07421d6a5f8c6b102de08da578caf10d8a0fd43a04bdb89461ca24f7c08f13dd21a618f808d10d2192a5dfc06d00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x134c2888521070f140418b42bb84960aec13bc0cd0496134c1c38b8b049609dc06684d3070e09cc1e2824f04f235741bcc5230c6e17ec24f881516221ca44a586c906f232321c3c24f0a2214844d1865c84ef033412584d3049e07240e8851b14ca21f40cd83bf17fe24f2125c0cd04e6146c344824f0a3a18dc66b88850d7220f46aa80d704de092c377426f87ee1a32066c0650b3a09dc12e8511070e09c413780cd09a60c5c2338c190a0e140428484fb1b761b0a066c847019a09cc1e142bb89a6093415d81c88d57141c2808ace84ef0e1c4238277073e20e413983c309a60c5c103850708920e242488a0287871aac635438784e61b5c635427784e601942ce83c30a4618dc36b8af104ee2214269838708cd09de13985230c6e1b5c13b827912460c5c2808940924709cc1e189228daf211c1398511019a1aac269824d03a2072418b85070a0213ec6dd806f09223702355c6d70dd61aaa467c8cf08c90e1e2698387062d211e1e18b8b0d411b5e68f8616878701942ad86d7073e258436b839f0ab601944e9889f1072141c18b884700ca0f0c4e9cd6b0daf156c03286a107661b5c4b0c25d04be360236bc0650d42227c2838317076620e42ad86d7108f362468e841b1b611b5e03286a10787227c28384650a960f0a361cd1700161b5a350c273189a1b0c40a43c38ab60a0215dc31708923142032c3ab0a36285c28d82bb0d42274c1e18064901f030408643c395f20f0c0498063001a203a1e1cd1d1bea03c4008800b00260f0c6bc46a180ca0aec2ad824f0a2238ec35084d311ce35746978713800609c420046a180ca36243e38db70d420f2c4b046a1857601944e9855b049e09cc28886a11b56211c3898da693a7146c50b8d1f04e6274c24f881493a7019428d87c70ab60f0421c42bb87f6111418b82ba8d872c4455a866685771b0c15d49619a12106a1fdc51b142e258468f82730a3a18f431180cd07f5258628d8a170575221668f8814878b11942338387983207c215dcd1f04e6313440a40658576111418b806505760f141c3851b088a1444653853d02aa084c407c3c309330e340608cb2870f093c28c84450a22317c532821d04be08840b78d9512fe31cc1c3853d02ae1c6c6d08498878b0194127851b194e150c14280650a360aec653880f0a860f141278281044224f46398da8901f14f41278c5f14ca087412f871b172e355407883db0782288a032c2bb088a0c5c03286c384e61b0c389c0b912951b0e68f827310661af636a8814870f156c288854d134634bc1c340659a3e019435e880e80cb031c28882bb0a36156c361853d19fa05541e080650872310c4424213842627aa0aac5190d622e8467081548d87258415d466b97ea1b0a15dc7130a360aec25789d30a0e19ac1c547138a36285c38949239a3e2a92389c2730a3a18f43118d1f07f60aec066c0cd10650fee1fd8cbe8cbb34bc00142bb8a360aec257892285771974139851b078a0d6468f84af05761c4c40a4a45895e1b9452d4a1789a6329a32ec2730a36197462f8a6504ba088425783c1144628046cf8aec92ff2484676465d8a3625fc06384d30a7a156c1398511095e274c28384fb02aa0f0452d8065142e19724bfce2908cd221650b865d149625fc0c48a448dd7056c67746e98dd60fcc1f486e88df30c5c65b8dc08de3347c37c88850dd91bae37885650dd51b265888c130d912ad605d894a954b2bc440a40cd8ad603321fac3f50c2d0eae1d5868489b704a403c417590fa05d426d49d594460b546db47158e2a1c124e9c4af08c5268e2ad8daa8c8b19140c6818113450f7e3d183df04591dae6a386f88eaf325418d471198ce274a0abc1570a1919ce4ea88dc82af055c5c343a9875219ca380c19b01b60732032c06508711306380871088b3130422c4211806a0842369c76b0ead19be41986d287530ea433749d593aa0102546c07501d11b463688e2c946f003402f49e7994204224f1c30b1519277e6868caa92731c5c6558260853b0a743a347418ed213343a0446d88da1a12141ccad00660a0c02f831300e2323a38ac80d0e291d8649c87609393133429c49c787ee1d0a242ccc509091d4e3a980788d1335ac354467f8d1219fc4e382bf16a119fe16582b1139119f633f867d0d0527561ab843893a7152c18d8319177e02646224985997a0c6233cc9850cf22a1a3a6c80d07e2320239fc50b0e7d0aee4e982bb0e9a2da415a8b6293a72ddc61f8b65056e2d7a3a6c2c1055e2dca36bce1b03911b3636b874d07de1b3239bc5570a6119e61598a8887eb0fbc1fa8736826b04d433c48cd8eea23324e8cd2b07c50a7614e875a934b1dd43b18b808fef36ec0e345818a6a14f43fb8002859b12c416642d39b122e6a168c111022616046028584859b1c9c25b42c7934a0b4416982c7059a27424aecd97163a2ee44ae49a585a2269416482c113c526964ea82cf16d12656222812a85a30b444ca82c3058a279a4cac9df05962df2236c46d0d4511be4ca899e88db0d0c346446b88d611b42378b3c88d72b742358ae893432d1459783091461265656e82b915c10b465b58b6505a2274a49ec9a1127a26540c18ab493432b544d08aa49317021409e404f934a013a4aecb1d146d251619a84348f8f026c3e348c38b6a168415685ac8ebf33ec3af46118c22) (q (ReplayFast.packedGroup 6 0x185c0788a091b3201cc036812919221b0c21082e5089614142f283d1047d1c66128805d0ea61dd2223c50309f2140428287188493111c1288767108a02a467b410b84ae017451685d10b7a335c10c810b049128b666e81fd19ee295c06b8ab08f7b325411643838bfe0e0a2cac0850de50f461ff82210ab6093c1208a651b6e36b43de84b1034e25040698587000634841688cdb0b2a181c6f782fb0b42160c01383d08e331444232853d0a191476624872b0a3a1c640b6451d8a3a05a227fc47b03f22fda1c8c39109fd285e2028caf19b1280e40e8d488e430f1c20844ad8e420eec25649ff8e56059a37ec15f0df927ce20a86848dfb056c37e49eb8a2a346a4f4c159042d279e678806482a3054410c49df82b23872442c515110921862de8dae85ff08040ad81b183620bfc685470d90c21c324e9c15f0d49005e0b28163002d27460f08b54931f0c9c630457d855a15f42ee860f0512193c150846913e526262a1831a930f173c1a34985821a04240548dd8930715142a1820b19a6201c0e74977937627041e78982928b2bac58d818313c920d64a282b1059626220e5c55b1049071601a81cb106a071421743d9818e28fa18fc31f05fa18b20aec64f0bc631c43e8815d07b10d1e156834692c301b40204951929619a410086709297080433d439194de0e424a2ca93057e261a209c20b0f46026c209493d80ee352a209c07708251cde28b8736927328b44bb82b3145505560aa8abc818303046e540639782018a01cc0391871248e16d85c68d2313f4348490195ba0cb457248cf84e62e4a44fc4a91bfe12da442c4a10a5d218610086fa90af1e8c465484b90de380a3a2c7530e8a227a423c251131d20f61db8bdc8eeb134c6c8476f88221dd43b189e88ecf307c00b81651c091b5e1268dd104f6309c12e86d68ea7134c224816308c91d162838c77170d1ce629a8c928e5b218428647298a2e155c29746e98a2e1ba238fc85707151c6660b8d548e2b134466f46838a321a0a37ccb991b411bc63b783f10eb51ba62ab8c4e8daf015403c46cf8e160fc438246c99a2e2fec5fb823900e60352361c98506b11b0623b8dc28d7b145c2878de904691ab611e8ce48d4302c45e880d48ad715ac513469f8a86152c14246918a0e142c610468b8ede1ce439646839a32240233ec913028219de04c831a846f314466282368187171c061838c8aff01f42bf466b86a62f9231cc56513fd188e5f58aa119e608b230bc2d512a517ee0538d548acb005463d45618432212c124451d83862f621fdc129195505d60328e1f0e86387c0328d3f04e605d213ac2750c690fd61398cbe849720e4419839f04950a5e3458693052e1a0a14cc2990cf90fce1d9855b025e10e41a78c528427113410943d594ea2f2a1e2c53d06310f0e08680a91b3109d621e8d1283ef0ebc55a410784e6387c0328743020e0fcc0bac06503ed041e08380650ed1041e13a851f0c6e335c2de817500ca146c1e1855b049a086405c8da7020e066c06b824904a629940e08e090a0638cc16643c39c3e019461a8743197e0fdc3aa42bb85de1d4a13ac0651c3e1d0c69f81f7986a32fa0bace1f00ca1bec13986ea82ab264c1598abe825707ec140406580c60f5403240d384a23572032c0630b3a018c03280d3088a146c121812b073e348c2e385030a1611942a181548257018c069851b00ca090c68f844504e6148c31b86390b7a04ac0ba84650a7a150c0aa850b19fd055628c84450e36381c1b88179127208e44ef80d4825709cc29186370b7a034c1b68cfe81a7018c2ce80650a36018c13986910a4618d45c684450a22090c44286b90a6a05542328543093e0f0457f82bb0d820fdc33a40638256018c37c80d280c7018c69b81f684df056c55941f780c609d20bac8151a161ba2031c12b00ca146c0698175076638d444f80c1017e090c283831708ca150c2a5826f0ac207dc6c2806313cd09be686843482eb034c09586f901a609cc28f863d0c72188c1d581751066092e05c88a882eb347c1e285650e3e2eec3b340d39ad604ac03285110a3609bc2698251062e142427d844902ea090c1e181f11a2e034c125417582ea2e9a137c06504e61c5468f826f10290f1638c8bbb0e890e264a2843886f3090c5a4412b86f209cc1fa839f07f6147c31b812b107232fc36783c482570e7c032851b098a11942838389048604aa1fdc3f5073e0de413983fb1072118e36a8cbe87f713141fd8afb113d0fee2648e2a87eb0de413985230c6e0fd41fd80650a36131468f8465048626546e043fb95e2185a1fac27306f20fec1d9889f1072141c18b8d1f0d790f161fa86768787090c35543a988320c2c6ba437984e6147c31b863d0c6a188c5c686a106f22c4430b86ad0d3d0de61d286a0857736944a8424b98a2338c0e440cd80ee2f5a032c0650b3a033412586f900ca092c13982bb04a6097412f83a906f2221428e866b0c6e0db44e88cd701ae09221bcc51b06f10ea62ad83b31b010aee032824b019a09cc28d82bb1b12347413b846307520de4032824b057636240668d1d04ee118c1d4827584e6147431b863904e90ea61d98c5313a90de637583a88577092c066824f119e09de2838cb7071509d62de8d0b0de1092e066824b07862e2c066824b04ee0aec1e1824f04ea357413983788787) (ReplayFast.packedGroup 6 0xf2a04ec07b00da2464026894d021501ae0128adb0122267c56e80e700f6008404e803f0ade15dc2b985cf00362b84542809315a60c84073807b114a229c667834915be107420b8a7902222d4c0ee8bad15b22ba40358ad0813b024400d80e700ab0b7c3424025804a006c5708ae508462a12012cae500aa286c542801b15c2039c3ee80d100362b84191811d133e025c56981d515a206ac2f88c7100362b840cc8025013a2a8a08ec01b15c20c8c073807b023a17cc0d2411d81ce0472068cae901a22b4c04b899f150a039c00d8ae10c5617cc08ec5731419034600d8ae10646039c03d81db185e17bc2f5811d0242034202acadd15ca039c00d8ae101262b4c542805503622ba40ed87dc83632b7c1468a8501262b4c048899f00362b8457280e709ae2b6c010831f05fa17cc1b48d6d031217740ea8459054101560498ad300362b8419180e71cbe2a1400d8ae1021e024c569807103b607545748ad100aa0bcc00a882080ab024c56981d515a2076c574809100aa07d4492410f821e17ba0d5c0e70036397c57041a5868a06661848ada8217291c0d88ade81cf006c5708add055a2b6a035c1f31cae11e4274401b80f6025404c8a1b133e006c03580af918e00fa035c099118e15c46388099133e2a1404a8a1b01362b4c037806b148e03f45da87f10356039c551406b82162b8c2b88c71015e2ba404c899f012a286c00d8a8501362b4c03d806d034a2b741c78ae50362012c0358198836303cc07b8a790152300a0d2cadf15ba042c571856f0bc202bc5748a8501362b4c1938deb16a60e3c2348ad904622b92085ca85015e2ba40b0809b15a6025450d8099133e06940858a46834b15c463880fd176a1fc40ccc1ab1546069c0fa8ad082c3045c08a8ae5154e2b62085cadd0aea16ac0578ae9150a025450d809b15a601ec036810b064e240456f842d154e105c56c8a7904ca1e7a085c56f16a62b645538ae5073208f453140af815e2b8c0858ae5085a3512085ca85022e025450d80990662026c56989090ae6231c506899e815f2b6c04d8ad303b602644cf80951436006c542807b0592218c2b780af15ca0cc408b85ea815f01ec04d8099012a286c5428adb133e006c1648863124a15c46388ad300de02bc53c80f70356012c073cad1034e204a057c57118e215bc56d809b15a6076c04c899f012a286c00d8a8500f6039c5a985eb15b2044c53180af02160c0c56f814987ba2822085c04d01e6217a073c32f15b9034653c80b790de298a040c80b10121532033c08100ce0bfc3674081893e0204085876101ce34f429a8d0100ce069c2688511016e146c12783bb0cfa052406889fe829337f44f9410b934e039a040c0b71c3e0202073c0b700ce039c3b684970dd5039e3a680b707e222cc5c740b7816e1bc469e87610a6a14441278559072a127a05bc0811a7a1d841278535016e20ec37840b78de2019c0b08199016e094c38340b7816e07f4120827c816f019c0b081b080cf06940338301021634f424f876b016e387c3a440679a7a042c24f876b00ba135403384f5108e017426a824f040e081467b8bd901ca08b41758e2080cf34f40858535093e1dac02e84d5016e093c0dc80670a0e142427d8597029208dc46582051bea08b4073872b0eba113a033cd3d02161dac24f84d500ba14d40dc8067016e06940d9807700ea0bac3de84ad0a3235920d9cd3d02161dac24f84d500ba14d40d981b98f1e211a0d9c4d5049e33dc36b80e51b6506963b5849f02161ce43b0410b82161daa0b2c52b162d042e085849e82c704b43da410b9a7a1b3c06fc251021502063aa83f10ed1019e03381ef0c45019e52b809d1195005e28084d308be02d417d84d3034e005c662844702c606cc0dc8c5110420c6c44b860d0b5a16846f6859f0b0617b41978027051e020200bc5011b6a14fc05a84d3002e019c0e740178a7e02d4269801702ca07343ec831b0666026c30680791bda166c0f680de82cb02d426985011b6a005c02a8165034a010412441a5862631b40f4890f11b215ec0d288e511d6216c40c88e1114611c40468868834b243c0d28041052b0b442c341e983f6358a0d2c2fb0082230c5ac85b482cb316c30681650005005e269853500ea005c00988f305f20c4c30681659932166c2d784bd0bd9005e2808db5016a14fc00b816518da07a40d2825f050107a6280850318b60a520d2cc6d00ea01b403981a503d21e5c4b082499bda037c2cd41e983d201b402085ad0bca0e642c241e98a6a10420d2c06d00e60bec20e8439086e1f2c38b85ad0b3e12fc46185b50b0e04c41908b530c95059629f80b505f6134c0e6831b196a18342f685830b5a16846f6859b065e009c0f086330b0d02d6288825100ba02dc4228cf7015202d45d580d30e2a366460b807300ea16040d28856816b21141288cf7015202dc02e8165049214ec422825119ee02a402e851103d2005c1768db90e5e31d405a41e9908a094467b80a903d234e440e831683d3295c0f4825119ee092429d80b70a220f7c6dd424989f6092418b422d845a0f341f04249849221141288cf70152017400b82ed1b7231d40784249908a094467b80a9016e01740b2cc8b1196005c66982ed01e102de38c824912a618346dc833302c60594288805d04a2134c4228cf7015202dc00b82ed122e))) (q (q (ReplayFast.packedGroup 6 0x945238ae306fa00a4160802d006a267c5518e0b0ae2176c0af82a4823304640078d4082332b6c1788339004a291c08e8a790146008c50d8ae300362294453806101e61ad42c680e105ea374c1e380e30232046c531822b15b1047657181b1023a052457240d18bba17cc3be40c595c600945238adb071a0df436540bd823a2b92011cae3004a291c0118a8500fe03f408e8ae5018a29e456d837d0292298c05e841d082d0316542811d15ca009452380fd009a2b8c0d8812d018a164406840c58b520312035c025148e04940358a8482430b24342411d95c603fe1c78adc81d70d0c342404d95c22b6c0128a4700462b741908309055a0132073c3330036039c4cf82d706b9039e1998025148e006c04280e70aea16ac07580f301fa286c030800f05e503ae199801b06be10742168139022e2b92073c085004a291c00e8333003600fc155835c81a3009452380f501462b8c35a8ada818b006c6228333018a2b4c40381ed11010316088801b188a03145748add02220cbc0ee40c583de07ec56980af15b102de2c78ada815f022c3ff40a5873202da041c025148e04b40948a63150a29e407a87be80f7382c2d1831e804b009456e40278042218a012c0af15c606ac01280af0b8e02b4571838f1a1a2b92012c027004a286c06881d514c500960578ae303560094041807b15c20d440578ae315b60abc0138c29014a267c56f807d064e065c23480e6804b02bc5718adb055e009c00d84911436031456f830301a2298c614899f0f0e28342b7838f0bae2b944a68a85025a0092068c0af07262b8a062c01b004e124450d80af15c606ac052c0af15c62b6c0138c29133e0e3c5728bd3014901ee56d801b064201ec08e40af8036311c4cf8add015e2b84190807b15b502be56d8083150a10b457281170036311c4cf808512022b7420e82b3004200fc2ba8573073216ac531898b0e122b6412c8c6080f7009c041841d0332382c2d1862c804f020c20e80f3004e286c01980ff150a29e40888adb00f62b8404681390b5215cc70580d1133d01ee56d802714362a1407f8a790222020c079841d00f6267c0108085027216a42b980ae80f7282c57180271436040c04188a5114e2b7403d8311018901ee5058ae3004e286c081803301062294453807b01de0316217838f15c901ee00d88a5114e0e3c57281c5066a0d7416c8e00804f2b6c0d280f30106107400d802715c6031453180eb1416010c5708add05560c8403d40eb81e610744cf8a850f7e16a42b988c71419031604180f3083a006c0538d0d15ca311c4cf8a85022e04e42d48573118a2832013c01b004e0474052ca79010610741648a0d0aea16ac4fe8a84804f03cc00d8a8515ba0abc01382fb06120c0c5708adf188e267c3d88ae507ba181a013c027003606e2041c01b01d60aac0528adb0106048407980c505f60c3450d80270373042c08e41ab8726298a0d2c07f1509042e506807d0f050316052810b010702940758083003606940538c4703562b8c16a81e9037203120f4cadb0036311c4cf802115be03ac15580f303d2286c506807d06061e0a0f4c1a5014e34345728adf01fe29e41f283cf0d3907560538d7a8357006c0d28c47133e2b6c56f828b014a03ac1558add064e06ac50d8a0d060615bc1c785d715ca0ba419a812d0f7106ae56f80eb014a2b741938adb00360694623899f00420aac0d580f301fe2a1453c808510c61ec4088856f15ca17ac19a812d03a601e20d5c03301062edc0d2c0a501d6298c0d282d503562b8a0d2ca6315be06940d88ae2837300dc4cd41a5814a03ac56e83271416267c5738adb05560e6457281a501e62a140d9c02115ba02140898df31a66065c2b7846b0bd62a9c12a8ad8834b02940758add064e282c57382ab034a15bc2f08deb08d211ac5538ad9150a2d4c2718ad28363298c0d5c39315b906964cf8a0d0806266c6368a1a821f18ac08b808d0be617d408785730b562834696898b143607fc5518c6d15a50296570801b023a0294090419980360bec18484911435029656d8e0b0aee173c2ba85ab0ade0384542808d01d60aac04180b901e61e2c50d80ff14f2044409c842315ca345453180a50d2a333c2fc41218106031a075c0eb01061a0457140eb81060ef2073cc8509be2ba2041c0e715c20dd400d8adb01d60bec041811d988e267a07bc48f0d51020e07b80210106382a07bc2ad15b903ae56d80e715c20dd407b82ab15ba0a2408e8121133e00840758e0a8243006c623411d95b62b7400d830506120bf41838a1b0066124454280f301fe29e408e8041133d0476088808d1c1615bc2ba80e10b5604e42118ae51a2a298c1cb8ba5014903de073846d15c103ae32d857081cf03ac0738385023a03dc40d40e781ce042e00d810a823b104434c8ae482170ccc1af40f787ce1ed2073c0e715c620e407b40e785f60dd456d8a0b133e039c54240f795ba0e4c1c78a6315ca04b46ad40eb914a229c34885c681cf231c0428021007e020e56e85710bb63192026c083158e0132068c01b0081027600d878115b629e452380f51a1a2b9404e82ab05ae2b84480808d084601ec0cd8a1a813b006c023407b8612357c381406b955629e2012c0f7078e03ac53c401b804a006c570807b15ba01ac50d8a8515b60c2401383470be22044638809d078e) (ReplayFast.packedGroup 6 0xe8466a85fd0c86191c6a1856d022a0234302832503ce391c1ce4069873e20e2030c0d5129d013625a802984ae233a013c169004e1bec1218028804f01344cc8026809b09cc013402984161c341374027841613040b486fd04862aca012c3bf17fe2592011ca43149206244be401b8a96150c3e9869e80132a1456e8adb00462b7c004801b15c2108c03d80268037002408b802315be00945238adb0052006c026806105560b5c4cf8add010a00fc2b9898e80c32b6c0118adf004a291c0348a1b06062464638806080d3013456e80691866231a034c01b004a291c56d80290012045c0118adf018a263c2b9803f004f009c4cf40618036008c56f80090652045c0628cf4809b2b8c07f80088037006c4cf8add004f0024012838f014a0e6404e8ae2803701a456d802315be0024194804d05562b740cb838f07322b8c53182d50036009c5738ad3154211aa026c03b118e1a12013c02315be04946e6806a8037006c0ec81db15b20f24574400980462b7c004832715b9002656d800915c6009c1578adc804f009c574808315b204540048ae315ca0094523801b009a267c00e8085017a077c62c812914f203d405b404d804e2ba40418ad900122b8c572802315be0094523801b114a229c030804d03b2077c5698c59052204a45518a79014603d406884dd15ce2b6c22a828b0d6a0a8c2ef859281a300945238ae5004e2ba400d808315b2018402681df18b204a453c80f5014604540048ae315c21e6c56d406195ca00245718025148e023403f808b15c2286c569802d154223fc077812915ce1ea4551846715b611541c6837d0d2501360138ae901062b6408a800915c60094523801b18c233d42f585dd18e216940268a1b005a0344079806105f62b746088ada81a3045467a8c710bd616940268a1b18c2177405786f515a62b8447f8ae701a22b6a026c115004a291c07e804d0fe202bc09b81a715a6098c1044027804e2b6a05ecc2d10c5009e0118adf00122b8c0418ad9022a079c013899f004a291c05e80e1143601fc181895719e903861558912817b0024571808315b204540f38027133e02f4046807f01162b8450d8ad311fe2b9c06885d90bc227ec56e40d180462b7c1458025148e0df401482a3053e115417d8211154502f60118adf022a079c013899f05160094523837d0052318419585dd0b4a0a7c17d8303143600b43ef80f3015e2b4c43280bc804f0b240428c2d004d020e572801b01061de4574408395ca04bc00d8083066a214c0118adf017b12f4568408380122b8c570802315be00945238add15b60bf406882fd1821002657280090106038402680bd08dd038657280090036048a041c08315c901360128a4701fa0132062c07f010a1d3c50d40838036020c19a8009018a0d82041c02315be2b74193828d00122b6c06280830be22b840468cce818b2b6c004802315be2b741938025148e10742168ae1011a0bf403d8345133e17c46388919017b244c50d40839022008c56f801b01062b8419a835b05f61c84174408390221c845e64009801200945238adb00520aac0118adf15ba0a34193841d085a0ee4570808d05fa01ec1a2899f0be60b6c30785dd15ce193c07b82a080130aac0118adf15ba0c9c0128a4700362b6c004833505ae0b544cf8ae7010a065c699846b0ade05842f581d300f204a40968a7914c603d40d9400995b6008c56f8add15c2023417e800905b6267c70589870aed002656d802315be2b8417e808d05562b74573800914f204a41a385f30be2183c408864f179a11ac1e3882a8013008c56f8ae105fa02340128a4700520a3400d80a301ea013450d800913de19240418ad315d22a8c0f7877909c22b642ec82450aba2b4409f81b5033d002607a811101460bf40468029051a17cc2f885f50bba002461585ab054210fc071836b08a604e42128ba28107008c56f82fd003627bc3248ad315d207bc66040238106286c5428025148e03f40268adb0052008c07382fb0f86267c463810a81072b745428083061a2b8417d8adb01c229e4088810f0232031405e801b03a601e40978ad903be076456981b5146e067a08cca8501c229e408880c5017a020c1868ae105f62b6c00d8953021e074c03c812f15b2079c0ef8ba115d1043e15683211ac1038605e80c502520f7420d40c581060c345708a85011a00945238ae5018a045c211813901ea029453c40bd81060c345708a85011a0094523833905d62b940628117084604e407980f514f20e646448a6281072a1456d80bd15c202340418339021d020e56e8119004a020c4cf87df18e616241ee8d4e810702f4570832115b60a2408c83ff150a02340128a4700520b8c70581970ade0384041841d084a105c53c80a3022203d4071855d17060dac2218630810702f45708adb1c1615d42d5832102322a140468025148e006c041807903a6046c53c83dd05e9046e08880f50b29046654280bd15c2023456d810f95ca045c21180c5027203cc3ef899f058a043a062cadd15b616a42b98e0b133e2b945428023004a02941cc809d813a298a05eca8501ce008a02fc3c705f1008e05e8025148e047453c802301ea2a12011c0231436046402f805d0189017e01280231436046456d801b148e047453c80a305f60c34570811b00be03cc57186b50b26177c6088adc8237)) (q (ReplayFast.packedGroup 6 0x9444c801d01c70624478402b8a22143c254402180421e84015878881c300740c381850f29033e2a081fb025e064a012c0250a1e0c9a012c0e301c205c406782e1004a20c411381e28447362c0b441e3803a06464788183117500964a3839912d610b401240cf81c6038400e851109e613bc2a485410a1e0b5425481910486033c0f482810916097412f819385ca103c6b940cf819e250c1cc839312c506462888513034a03840c887e7003a1fd411381830fdd064628780e101c60b5400e85490a82090c0c88223050106462878513105a207c1be80690d2d05c607185110f4a1edc16a8c490f5e0e4c3bf838f1a1a1eca071c6851c1e038a070c8fb003a144428788d70f32038448584a908d223f40b88183001105c600e88d7010e13fc486832f032d038600e818f11ad00760b880e1003a14442878e3b0e4e1eda070c171032500ee01d819101c1064e00e86850a1e144c34383c112620b2c4b240218042007c44340e381c606460c88be10f49064615882bf0f4105c600e8e0e827b1e740cb8910824b0eb43694085923e0884483401d8a92144c04281bb010a049409e80f3091a0aac0fe84ef09ee143c0f1824304c609c412d88510f12220c08a81911b9205c400e823f03261fb212dc51113a5078e28889d310fd04f62a485131c222f62042c125010a144c06386e50a82143c289877b012e24746218d831009021628980c7055615242a0850f0a8e096c20e83290fd2078c4008085004200fc121857504c609c42d5813d022a1ff2194c5130dc9096e289850f0d52031c28883bf17fe201470f88ee83271524289886f0bf5009628785130049049670b8329024a385c28782ab048609c413980ff10e218dc31e85bd0b66096c0c9821884b7144411380d51176002c6248bc9113205fc3db41258a26385c15585490a82151c1948273024a031c3728080832707f427784f7106208fc12d81710325049607f863d0b6618dc2de827310e2334c13881fd09de13dc2a48513065635540928831047e05c410c825b03250cae13985111892274c44c432984e6242a193c2730d510c7e2438dfe862f143c3a341918d52064407f430790aa0432181c4af00f5084600b855b01a62ea45328211054503de07b86d885d30ebc174429184e6132c40a41a987820de2027c291009d012645c804903522892180c24f078637d20f7c6f7042d04ae0f7812a85ff0bc4257414986da2fcc4018149151a364a17ec27713cd02be08a81d9183602ba179c2bd0d090bc617684d1088a03fc31b85bd170a085a176c0ff0c6e16f44f48064802f005c62042eb8dca0862174c3b10ea10b9619e830a858f16742518bdb058e0cdc70642c7888a128c23f8da2856b29ec579824516050abe28c8da309ca1202152c07117f21602151c4d3002e1972150c82509550a7e442854308c10a46295861082cb059458c4249843614dc2e0861d049106b639a84eb0d99039e07389b0809322e402481ad15650a3e149848a851b0ad4342428b855e1a1213ec27318dd09d60fb8c0e84df066c1268e3b0e4a1a7c0e84265882a0b74342414997e6200c0a44259866a136a12ac55b1bea0fec4bf42498926210a11bc063071908c61568684845b097435d422b969e29b45188b0f15222cbc4d08b450226076c55742098c3207220ffc4d5139907de68381d083eb36cc34f41f384e61b8a0f4ccc70509078e3fc87fb0a99077e0a28c0883ab1a9c24986a481470b1c342409d813a028c4b981871425028e0c680a283a7257434241c5818e06ee0cd8984837301bc68841b582b6057c37d41b391ba0e320d8cdad0b9106ae1d18684834b312442a414985e6378a05bc75f0d0901a669b839f1ad601a4094815904e6147c31b85bd0756315c71a40698d4a131c1fa8d6b00d206ac05b81a5029210cc1d54149816e0e7c139814902520e340ac80b91c4505260a483ed0e8505260a481ab84e602dc28f839f0355052605b82730d36147c31b85bd073e04a40ac8c57071902de34783ed07d61ccc0a481a5073e146c69a868709a202da0a4c27302920dec30d41498d7210f40a4853704e606c428f8b9f0c6e056431384c2836309cc6b386ee8293387c0a441ab9a0618d20a4c1ab073e0e940d883ef0e960fbc36a81490ec906c636586d502921b7a0d5c3ab073e20e470f8c4d074a06ac69a8d010eb106ae13984d9088203fc32b863d071e31e20d2c39f00ce09cc28f8637071a16f464d419983122afa0b0c3a70c8505263378b5d006e030a01ec1e3007a1a9209fc241080104e61fc80bb026f057c10d845b0706170a094cb5d00c9048e1268017109902f641a80bc823b02941c5411b8c26085a057c115015d042e27d810a82330fac3d340ed889a349a041c4f101da14f429f853b182e27fc0de8cdf024e14d465c816d01062bd2088cd4d0cc9043e0178672821713cc35540178a76005a07fc2730a3d03de0fb875081eb244c33b804681df29442958a5881cf26ac29589b281c71edc070c947056624d2068c04f0d0903163088684817b2a6c54b82b31319018e03183b70d51018e1cf80630d4a02f44134063873e09cc44788a902b202e42ce8062817b0e7c13982750a4502de1a8831b03360b72052c4fd0a160dc436440a3830225d204eca19143a05fc4bc40838376005c4a0407b84ee3522035c40506ce) (ReplayFast.packedGroup 6 0x2722015c29b0d090086139812917c62f0200ecb2d13820acc59c40078a26001c2878688800f1444287801d096200740408021000e144427984ef0a1e0b6c254848b044e241a00ec01d010a00ac4768965010e021401589650042001c28884f309de143c61d8e308057001c28884f30a92151c0158de100aa05a2015c00705ae023c010802a811f001c0cd8899126a256c00e88f10a92151c18d81d10fc20c240d786ec810b143c28983c10a22143c04f40818a22143c0408085011e027e3938964811f383c042c2ab004202044b3801d11da076c41680070a2213cc277850f013e0b6449f893112aa023c254846909162d5408f8084813f020428789650a2237fc010801d11da259400384f309de120c61d80878316224a040c0810042001c288850f010e339c067809f0556375420e8dff004200744b7883111e2256c4a388710226076c617808f0642173c2c5409f8042339c288850f0d0a027c4ad8947055a24d2067c099085a1eb2043c00705b6383a040c00701021f0c4168963073224fa040c0070a22143c04080cf010e0084288850f128e339c6ff40cf927e0206040850f0a260efc2a08436810f0b6c2584081905a0e644b14055828e1c02010c0211c2d00ee1398656804309cc01083ff09ae195a010c0210a26001c2a481ba804300ec0038021010e015416c82d70102033c4b58965071e251a067c5130a1e09f2040c5110a92150428785130a8e2014040849b0249015601d850f0a260efc02a40898cc21d4202ac03b0a26135c00e80550112033c476886b12c62554047832310da1d4405d80af1721033e289837d10ce1d42044c0870a26144428788051c4a049202ac93110ce0152043c513018d01562898b88804300ec289868505d200845fe89310a260ba4288895510da0b0c3a8829b01ed008601080068077001c2a084370f8610d2010c099125d007e1608684800f01540108007003e00ec04380890f561e343c881d7011e14440b481a708d226741318173192e16dc1014089830622d423488ab1c1615bc2f0864f115d021e02a801d000e008400f88e91182228446f8469003a238c32786510bcd0156003801f003a1444287805502d2051c67c81a70fca006404388e911421f3c46f80e10fa20c24478857d11c5021e02a81470fca00642888169034e33e4003801f0a1e021c0c78183116a1f2445588bb0fa20c242be88ae810f007c02a8cf9028e1f9400c851102d2069c003850f0f561e343bb87a101c21f4418487b70afa1e9202ac007007700ec02a817d0f1101560c48c5c807700743ca81dd10f50086003801d0a22143c2548dff03221eda003c01d0a22143c00384a91bfe21f43db88f10042007428885490a8e051411140078a22001c0b4803b036a1e2201dc50f0a22001c0b48087007611a400f805508f612c406782ab011224ea067c01d003e384c23480cf0312226a067c3250312222c0cb8886800f069c043803b08d2007c288850f000e1edc23d84b10f761eac0ed82ab0f4a023c3d082dd0c9e2d541cf85e70c1e15a42f98203146630bc2648305080e04cc30a4007810e00ec00f85110a1e001c49d894708f612c44a482ab031223f444581df0442089c49387d7122a208c184811f16b1001e01d801f000e11ec02ace1500a9001e0d3808708d2007c28884f309de143c24084b10556022400389370c9e178c63887d103121f8c0ef889a800f0c8400e801f1c26021c2348007032e23ea003c3210442089c0038197103d001e190813d03b6047c2a78b59186e2d54003893305f60a1c6a0892a81130074709895f125a076c5aa89030442089c48d811f1051021e01d8469003e007447888e90f2a11ec04488e311ea0ae446b8221044e236c40b81e7023e2d5446f403b803e00742888547010e23a406781df11be0c6c01d87ce819f00740438795031a21ea043c18f003e1eac288854703161e240ef831b0eee1e8401dc30904e60c5a012c37d06f616fa00fc025003e07e4648401f803e1234015c51109e613bc28784811bfd009600f848d0a2213cc277850f063d007e01d801f05aa05c2010c1891131007e012801f03f6224a00fc0e30076007c012802b0042021c15581930ade1784067801d031207760bf88a0810f009401d801f01c600ac010808683270074431885903122142043c2ab032615bc04382ab10c600740c48858832717840c980cf8556222c4438289071e0aa444a832f019e226a0c9c01d0312238c1c9822f102d00ae01d82e108d200aa071c0250f1200743ca8c5d003e08843cc403b8d0a144428780e3096200ea071c5110a1e12c43db401f803e038c3db82d51c1d038e00f801d0326077416a80e283bb383c485801d0a9215042878d048327007c01285110a1e377c44c401f832611a4012801d03c60aac00f887b0f1222644458021110e0a24043856f0bc20aa4197889b08f605f60c18874810f007443d8087007d007e0f182ab032611a400e801f0f2a1edc3ce87a50f420a240be878d08f61eec19782a90c1e00743ca823f03ba1e1211fc1150f09007e00e801f0312238a00fc19303c60074170801f0312237a00fc01f055611a400e8289031205fc450847b11ea0cbc15485e90aee218c42c41fb803a1ebc0c488ec83c7144428781e3096225920f1c685143e1a1416482bd124d064e01581718f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x6f462f859f0abe09740274051803a0e1c62040418ab6007406980b51882134c539804112da019446682a2808300743a28c4102b6066c0de8052803b156c00e8041033624846d3810f005e1f02020c04114ca018400e80cf07e60274083807f00a102762ad824f029501460308051081a0074539804114ca02741f9855b1b0612340678773035a363c14e861f0eb502760208a6500c2007403f82df003901460208051045a299203fc33506ae08b2030c01d008229946db8357069e08b2029cc5f14ca156c127858705a2167c2af812b009f283c6488db68083007453980cf040a010427c8501113e012c6db89d519221202025c5351a9e1c4a020c205040e093c02981c10212010450082591445010600e8207040a093c02981c10212010434e80d7037e29cc067839f0766041c3b9875b05ce1d1a020c0e505762e541ed8db6803b093c6d6801d009609041278dad003a156c02781e9059a01042588928809f00741278dad03820b3407c404b98be10040e08052803b093c067855b02120fec00e855b049e0184490810917da369c47b8da105de07d46d98a65044a09740948110803b033c2ad824f02120fec6d389211b5a1a1420e80f304c60324006817317ba013c216804b03d2276462882411b662a844d489390cf20074464831d03c201fc08b813a8097033c1278dad1b4e32740b98bdd0ab604241fd8685009e2104216814b00c2012c62f81551996232400481b702fe26a425e89ba8097033c1278dad1b4e05cc5ee855b02120fec4908685009e032400c814b034e03cc29580bd132202746d98aa104e201fc18e86530cfe012c0f3811518d105ce067824f0ab6052c08386a882e3004461c416b88ee11f400a4167965a2c9c1e78a7c82b709445ec415789aa03d20a7c3b50dc905361788302800f001c104414b800e14720a1c007177904f6003872c8267001c3504131800e053a094c0070c710496003872e8223001c3fb40f9800e1482058c007016103de0038dba81db001c44e40e3800e37da060c007175502ae0038658814b001c5024061800e337a02dc0070861014e00388e68083001c0e14027800e153200ac0070a19004e00a804100a6004c4f8802680a7010402940138082004c029c3d50486014a009c01500260d44020841101f1010600a801306a220f40208063107205a435489d308221a640348aca80b3087c61e40418026016402088b7006a2fa416a849480b32d7416a8e048083001c00983530082014c1a5822d09a220f400a835102ce200c5f98145140623cc16a8c0710721aa420880690d322512029cd010026044416a85c7014a2d7200ac01306a20d2c1ba82fb0556014c00a87c3076e0b54121811100b203cc02e805b1bfe270c5978b3b14620a242bf405b81da02ac24288ca80b3090c088806101da02ac060805b061a2e1c61c8ad700b10306076824302221f6424281c70c52330c1c540ab90ba1e8a030c2431bfe2ae4548405988221a6454781f31699005641c80151b1a2dba029c4d5049a018c2e38503139e014c02e849903ee09e437c8df480a7018c41c801583fe030a009c01309aa0c6c0cd806305b9004e00980631071004e0038013002a0494055843300a63404268836305f201dc03a806100b22fdc060838b0a061a444a7826d0485030617c81591b1202e43b7837f01fd01662688cf1178209dc141405380260054092843300a60be416f8077095205a407181a10182084c6924053824a02ac2198313062a150c07b8129067e009c0b480e300a601641168b87042636740a640e39ab2038c1fa86fd029504a603185c681ef005409280f68027004c016c4d11801004e0038a27005a0dbc0078015024a02ac155801306260a4c16f84a908d2146414781790d6204a410f82270a1a327c444859b0b4217b409889d10b5904a6003851908022aa40138df904f619ac1064013805a0dbc00a81250a7a0c3c00980f789520b7a009c007001e004c39f875c805b001c1b7800f0026005409280ab063628a418a853d05260b7c254851909162aa43ae821f1b0e009a00ac125015610cc0cd831b14520c54262854b05c603dc17c8015001e05ac020806f033e066c18a82f9001e01045e18a270c820dbc4918bc9191e28a41578dff028608ac01689a481ef066c34e8071008200bc1c58365101e038c07b41259c4e234c1b78125005e066c0208cbb062904961db82dc81f305a4105869913a6254455b40ab846e001c07c84df1a02146423a8ba102d2084c03185c71b1a0b7428180aa81f303e416f802f0faa010207cc007071613f4281850b1aae0c540cd82de81ef0fd43b18ba481c71b7470f86d080c308f462a80d4805b33ac07f86370b7a066c0408107005a0104037806d0eae152c003819b008201bc03687570a7a02644c480e300c207a4140821d044a05bc0ab850719fd00b6003819b0102041c071806104e60034007802f005a0e3471a883307162f0416b82db082213f4283850b062a355c17c848100ee01d4350819f02861a6450a4061979209c466880f91a3a002c030838a81c7066c26a87d906360b5c666402d8a6a14f40078bb1005a32b40ba40e1822e1bca067c0070ab6093426a8bab00ba343c4d189cd182e05b46c8409f8a2e14ba047c3b90e6d021e0ad85d2810b02d4176408182b209cc67740559a76) (ReplayFast.packedGroup 6 0x37d2001c017031e093c2ac8003003637d20c7c0170ab2093c13f828503da035c1298bdd117e0b6c2008191041a06740e0818e833b32a400b4191802e1564127827f050a035c1298093031f06440864049802e1564127827f050a07b41298049031e035c10681910339063e00b824f0ab209fc14281ed00922f3a091ca4f0462294208ec107149d01fe3e380c48093005c2ac8003018101064be813b149d00e6701831106b100de00b8bdd076e06dc01b80390a7e012400b8039036e2f7401b8bc7076e23746df4039802e2f740db8037182a14ac2ac8284806f005c0db8bdd0a560edc062801717ba06dc29580370072047400b8bdd036e14ac1db84011bca00dc01c855909560d646df884c806f005c5ee81b70a560edc062801717ba0e140db8039031e0edc6f2855909560d640208123006e01fa0c7c017031e22fa0d1c1150b59063e00b824f17ba0edc6f285590a5600e40de818f05420d620c7c01717ba0edc1278dad0345059e0c78166837f2ecc06241bd802e093c5ee83b71b5a10020dbc8bf002d065e55c83d880b7104c02d4195936a2aec0c48b02831f25dc09e819681bb005c1ea835881872dc45bd82f313c100ce00b83b51bca155c0db8ddb086a0ffc0be818f00e60e3406185c7017200dc019836509fa14c44e281c7032a054406e82570cbd06ee46a8016836f005c2ab83b50b8e00f45ce81b1802e155c6ed8de7031d046e08d8428835f1c845a141ad937e2cac09e8b368353041c721404f807a013a0d0c07317bd05be1b384ec8297095c29c85c50b9a1582048c4d3105d00e604884a1094a2f746f2852b009206a44278bbf19260b4c0b4827b0072052c01e81a1124900e65ee852b1bca12940d48091109e324c1698559094201240b4869f050a093c0d68095063201c42b5827b177e05bc1098039070a23e460641ad977e05a41b083330f9a012c4bb89d302ce04f455f41a9894a1284048804917ba068e29580c4834308a40b5419d849e371a024cbdd0a5637942ac8849033609bc46e8047182a1c94022869f04f601b40388285001a002c2fb8dc507160674458803d00921abc11987b91505024625281a10802212404880468343140c29585c6833f362c0a2873a832f2ce453f83cf1665064e0c989b702762c920c9c231025626e20b9c1731499054e5f881530345064605c85ca831f10d41c480f882fb00f42e34175815e0a5a0b0c16114a905ce4be813d149d05865268115149d05560b081550dc9058605c8017049e369c2ad8a731b5a0904200801b850a009c04981c1003505566f28016829b03fc50b414b866a1ee201fc2ab007d052615b8684827b0acc342413b85721a12095c2c50d0904a615f868482331274342411785861a1208ac2b10d0904461658684821f0b3c3424107854e1a1207fc3a70d0903e61e3841a81e30f1c17a40e5878e0bda06dc3c701e103661f2869c81a70dcc34e40cf8a6a1a72064c53f0361024604882a480d70fc403540bd842a04f2057c451053102761d08a1681171a1424e888c810b066c02388dd00da1c7a041ca890a562a62040c0bd0d0901a617081d280cb05843424017802e1aa2030c3e30d3901766b7869c809b13643b8403d86da1a7201dc08b015d00a6489862f04e9008637f82010e1d005e01e80170042020417e4021802e00f4139809d00c1005e07f8637002e16f41754017807a005c0338069010a0a4200bc2730a3e18dc2de82190052005c01d803d01721b9433780208053005c13984cb197d008629b8273007a0194626814908c5005e01e8021002e0bb2010c03b00520084139851f0c6e335c2de8daf009a1ada010c03d007609cc28f863f0baa18dc66b85bd004100a601e803b04e6147c31f85d50c6e335c2de80290043017401082690e09017601086ca805309cc65f851f0c6e29dc35b88ad00522f541bb84bb0fd500ee064803d016a020c34e805d019e27dc68082e3081200ea067c273007a146c4ef8cee81930bb401e409d82b233ba01dc2730a3e18dc304803b02322032041c081010600f4268856303363404125853508ca027407c82730dca22b204ec03d0892146c1058243124a042c3588aef10de254415a4083807a092c28d82ff007a134429a82730a3601a40d481cb01f2390401e82730a360bc41e08a4480ff1e4c1c5404d809a091a030c51b00c205d2010c21702b20082030c4d1002625a202ec51b00260532010c02100c9014e05c805190661a72027c3e10d39012e612869c808333c45e085c70a562652001c0030a7a093c02081d10336000c29e824f00820724662866d0b3d0106001824f0082007402e819b0096179429a8698808314f46c88c170211000e00180db0a6a14ec127828103360c02001c4010a6a093c1318041009e12fc001805300a21a14030856711850186029824f0a7a07dc3f9810c80a7093c0de80830211014629a81a70b3e0764618805105ea353c18e80d90b71014629a801300ba232c6528306809f010400e827104420a542cf855f141e179429a8a07091a22344eb404182b202d4020804f000609c411082950b3e157c26f84a3140d013e15585350a7a0bd417b833b0b5a01dc45e82870bda308c5fb859b0b621662020c01d06b216d410b85c50c7e090407f868a803b156c00e8c41016a034c02082550422244c2c382d100a2)) (q (ReplayFast.packedGroup 6 0x3ec04782d9004a0052017c01f006206040a04025803e03ec0478031011214ec04a801d021e023408589f9014a248c0128b39072629aa012c099083e1d44070837d004a05943a0802f13ea032a070c38f164902360878009012a0074320838d02561d440b2837d01762c945988a87165a0cb40f2808d01c10596529838f149d051e04a810f0751050607d808f003e026401880890a8a14ec2a1810f0dce0ff45918006803f025400f412b884e107c547410f821e04ac0de81c31ad104ae0a080fb011215142a1808f012a04ac0cf414181f6023c04a8140821f03ec04a8089011e00742a18545021e050643e80a1003d043e0e781cd187606f40e18c7d10e60054050810e825b03f400f412b8132007a090c185169a0b640c189c081b3029469840ab969a02640b481cb02be2b1204bc30b025a1062018c0a10261007e00e801f051a00c44f6801480630a2c1c78b2c803f00c400e8b25003e212400a403182420072014c199160d007600e80ef026202240508543006200a400a8ddd035900a607780890a8a150c09880a1035e04ac585891300522b0c0e8815f039500c600e8131014203bc04481c3033a00540b280970c5e244c0e9401d803a2d1c6a281a101b207145a5803115fe02ac0ed84bd167d00c6585887d0012050458f8b01030a00c40a38b49013205b20edc33913c502ae00e8b47038a2d2c26c80aa825b04b40c7401d83b600720a0cb1f02822c020edc4df09b22d2a0ecc0fb011d07160d084e682cb043c095cb2b025626fa090c16513720484592416585160bcc4db414f84ae02ca075c6db01d61b12073c14f038a0594073410f821e0a344dc4165827a05920e2c28b024226ba0a7c9ad16260bcc58a40c38186053c4ed828d13c9053e087813b16e9016e2a281c48007000c02d4017829e005a010c0030041027e04f8016826b000c09a40e781ce005a0ebc29f002d033600180cc83ab000c651416582ca005a0e9c0031305072e001870c8393000c25c41c3800624f20e0c00312a106f60018cd2836f1ba400b41af93d6005a0cec0031815065e39480168323221400b418f8d7a005a0c6c0030cc5062e1ea8016830f277400b41818006375a0b3ca11002d05866e7801682b3000c6c24155800632820a9cd71002d04fe00187a2826f000c32641318c76005a091c3b9002d047e29680168227149c00b40fd8aae005a07dc517002d03be28a801681db000c38240e38006098206cc003041d034e00186748167000c33d40ab80061c3a053c4a1002d028625280168137000c1054099894e005a048c52b002d023e2998016811314c400b407d800619a202ec0030e1500fe2928016806b14a400b401b876a005a00cc0031571005600b801b002a2b0400c84a713a500665a28003002a2b040c5818d03022c244de8cc90011005600a80170036129423f801700361294163856518922d1428a89050012121c0c38507015626f200ac05d10de005c00d8015168a129c53480170a2e1594624815900ba035c00d89050d92142c6be80ab01c6006401a89bd14a2320c517807d0142047c43b803e802b005c02e8905091a145c04f809910de07542a1810b0122366c00a405d802e2a0400d89050136145c047821501662c2407780d901f6034c0d080ed1686012c02e80a7080a022452840fb802e000c10a80110a2e05ec11d8d7f1ae103be00b801b094a0b1c5a28c4903162b02059c003002e145c10a890519a6338c5908239017a35c412280b303d62bf438e81308137006c04780d90006006c04780991516026c55c408f811e005a04dc01704a235541db817c805300a40b4401b80362d0459a828b1651006e077809b003503be1de809b802e0ed404d805101b310240d7409b91ba031204ac737002d006e00b8099012a294400d87368133000c4a88bae812b005c0638557120a2ea40608251038a2ca40ba83b904c9006e00b83b9012a2c2471d801a812b000c20e894b018a244c0228047145e2a2c005801900da03f42d380d5022629a200dc003002e02e41de820b012a005c2ab85b50dca2ea400d4095908a053a041c017073e0204246852b01061cc409e8a8680c3000c00b820b160a14ac58a403791ba0142016c0030dca065a001c0170482000c01b86e5002e02641b38bdd073e00dc0168067070218042e28218805b005c0018037018e2f741cf8a7300c20254020802d01dd026601b8694812b1f0c0918a4c812700ac09b4061800600dc0aa80c702c100b600b8003006e2f740168155018e1f0c0b9402d802e0d640018559005a02641b0807701260a1403088be812709343884061802e02641b0833306b223fc1e28c9305a500b600b8359005a0b4c12684d5027e20ea016c017005a1cf401b806706822f741cf855918fe09ec0b482530092155437b402d802e145c00b8093177e0d6400185590a5e12ac26883190d860ccc04d84e918fe00b40a9805f012a1194283810b0fb61ed40304095802e09ec001855918fe00dc468880317f605cc074800901f61acc4ac897108e21b82049cbbf000620dc04a8bb30f9a01fe0b380d880932afc55e813d13250076202876c8007005c001803717ba012400e83bc8093005c2ac824f04fe0a140f68bef002e000c024824f0ab201fc142401b82ea2ca2001c0170006063c127855904fe0a140f6820d0126) (ReplayFast.packedGroup 6 0x45c0a48b6080132db41188b78800310740068011003e1c8400080090812006454e8a9f022e2a52004c39f06820fa41b5814d00ca12cc1e94001803e0fa40068011083a021400480010042008c1868105070a005a011c33301e1005e199872101f601ec1868d0f021205a44e9853f002e049460640178e42005c20486451599008601080230715008606b82e306ca0dbc1eb80210c16274c44840018012107400f800100460e2c5df8da0804702fc0114001801e1074004801f001a02143908001004e09442a58011004a0e2c283845f02d2274c2048acd132e04445644025801e1074004801f010a1c84000802702060092013c039004d009620e80091c060c641ac4023977e036a004c00d010a0022010c01100f6039200fc00d003e00dc004c0110011007e20e89ed0096107402880a9003e2efc074401f809e012c067841d001e04040a18358801b10740d9800d0682067407f817d083a1c841f4840913ca2c6c0c4811a801b05f420e87210366003200dc7210812272c5ad82f316ad004e007801b0871003e00f85430026003c07a801500d1007e00f86a5002a03f42a1800f031637ec06e80a2803f057c34684cd001e0e342e380b9007a0fb4363400381ce000a00ec0590005005e10f8002802b044c00140118122000a007c0350005003620480c2801712dc0d185a080130b7c0024007948225ec51e8c3b030a28ea002c00304ca02440684003801e065c0038123000600140048c15178e247400681d700da035401280070246065c48e8913017206dc0d3806702ae393405788ee8013001400180b9001e06dc0cb8007024603f4200800b0956005c360800900ea070c008801f003a0d3400a802913261b9406081b4802f21bc06a81bd004a02e40db80228013002c00180b9001e06dc0048073037a008400b81550047162437240178016000c00781b7000e08d401181df02b6005a011c00f0016000c05c81b7003a21143724021837a009200ec1b7000e048c0ba805e8013001c0078123032e002c255801d02f2002463e80c4803f001c0918197095605e40db816903be069c062835502ea019a004c00b000602e403c80091c9a009200ecdbd026e08d2008c0fb00ea033406c400b801e10040cb800702460e7c0048187013607044d5803100c100260078003036e1b92002c0030172003c0db8007024603f40058045080200140c880090216064c43780150dca10b4082807f061a29c2004c01101f6029457780bc800b001c0918c49001601144e980488007003c0cb8007024600bc255800511ba10040018215015a05ac3414003800e003c0db802f004200140d280c70246237420080fd04a2009c0798d531096031421680031aaa00740e381d5032900160038123032e12ac234801f1486002448987c3000a293c526815d002900265218007024625f4011817f038606f40048c7d00820052017c021001e06dc003812301fa064400684011752031c0b94021801e06dc003812301fa026c01d802f032200340108723132a18942328925018a13443e2817a8077114404440218136001c0918a49023a0082017c0070246026c0e58a4911ba26ac0188b04805304ec014400f805e003c01d80070032020a01dc047005f00bc00784010086016c01d80c5177e00fc0378477013e1514356406f81f602c201fc0fb00e100ee02d806f005e003c0218401000e01dc01f80a70112030401d40898136009203bc0fb00ed016e037802f008603ec050805b10de01de717823880b7010c050809f000e018c017854501f6355402d8215047101be037802f001e10040218c9117d605e403b406f805e03ec03781f1046a003c2008beb016101be021800f08f601ba03bc0fb046a01c60f880b080df0b7c05b402f808600bc050806f001e0b7a037c043005e028404f8545058e03340ac835f00de01cc09381091a1e0724012406f800e038c09b817918c500be016800f018900b60dc8bbf01c5003e021800f005a244c00387c311ba005452f846c805b001c03180a1005e027a007c007005a001c00783bc80bf017c024406794ce29345158579150d017e4db81891609016e2a285fb1469011e003802d80c600b2006c047008a01bc036800d001605ec06a80e30469010e003805b077a1a8c3538107080a2ce43908d4500a2010c0df405b8d46001c0318067005a312c34a809d00d60d0426589530d7d00ee1ac80c4806304f4583402f8336016c510400f800e018c48988dd008e01143e1803700da01c4005800f002a37c445880eb00be0c52012c16913a60704559401f8e4a05ca00ec0070246020c00e801f160e2ce4205803a803f04f45828b2d065a00ea00ec98113820e644dc4007812a007c0178025000e00740ec809905b205a40da8abf07260e3c5308163158900be003809a804b00940778131014204b40444025803e001c07d808f0132123404a809b002a0094017803101562c32018c0fb011214ec04a81a1012d00be0038169003a107c37b838f157d009607d808f013201d403b80890a760334099818e800f009406680fb011200940e18077011e007c04c85450a76150c0878b2301ee001a012c02f037a043c0128265027e07b411a815301a900be012810f001200bc5838183137100be0878009012a007400f802504ca051c1c78121161900960178147003e))) (q (q (ReplayFast.packedGroup 4 0x1a8c34a80190dca10aa003c0010d2a1a940af80070d1a0fdc02a40078d4a057c05980070382174a003c00701be02ca003c0030cce0fe405d86a510c2174400080b30006031c07d815f000a058400c826b147207f400340058232024a001c6950003003c07d800100c6047c246818b111a1a92000c01300020014001800b001a16ec301800f01f6047c1cf800902ce1c8442484090736005c0b486f7159a04a44cb401780f60372009c0050006004a006c0fb02ce08640f780b9178a0372005c00901f6000c0b3800500160034009c0fb02ce212400c8080801b09444228589021a354402b817101b5002e07d8003001e047c004800501720e1410c85bb0c062124040800b001e03ec08f839f02ce00340608358801b003420481a90269000e00885c700260014008848d0012212400b8721066a03e40de80330382000a00bc0050022003c21a8bbf0372038c283850301f602c40a78390802700140088009109200040078013086a00b400d825700b9004e1b8800f0e420cd407c812f1a1a06c44a7849902ee05145ae81ba8013004c00080fb02ce002402e804b01ae095c02985ca801303ec0b389ed000b002401b8004802700f400885c68013004c3908409001200440d98264801b007438d808b031900260048b7f16ce04545b840098012) (ReplayFast.packedGroup 3 0x1a5405d8009000e004423484d90356137c52e401389b202cc0e0825704cd003e000800f01da13640af8aac801f003c26c815f042e2ab42e084cf00f9003e009800f0172211426c815f0926085c55685c101a6187422b4015802a001a009caf7001f003c249815f091210ec10d85c30bfe195431084d90aa211cc1b3883e801f057c124400d8956001a005c0a1000d002604c8007800202cc34a8257000e08640a885bb171a05bc25d8552800f00040598009000e002c12b80b90dca21140c3868d019e1324658400b8ce2002c059400981660024338800b8382021a004c001000e1a8c34a8009016a1afc03540098002)) (q (ReplayFast.packedGroup 2 0xac0af80050a6e1172002c0051a5221e2000c6a500021a54003848d005604e433340098166002400b8013001e1b7c2348251000e003426f804d0022005406089f50bd9004661a814b138e00043aa4009802200240d580028023004c00b8015000e0044004866701922ea200bc001001e03cc06386a50002) (ReplayFast.packedGroup 0 0x400580028003000400380a70007002435340018d4a000c0008007091a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25708 : (runProg 6 (evenMask 217) (s25708,get4 s25708 0) p25708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z4823 u12 12) u56 56) u76 76) u93 93) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120) u127 127)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25708 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6138 u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1193 20),(R Z6894 u99 99),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u43 Z2402 43),Z3715⟩,⟨⟨(R u7 Z337 7),(R Z6364 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1656 u80 80),(R Z7357 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2660 u99 99),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨Z684,(R Z6548 u28 28),Z684,Z684⟩,⟨Z1928,(R Z7651 u28 28),Z1928,Z1928⟩,(R u121 Z2958 121),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u20 Z974 20),(R Z6754 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2159 u58 58),Z7852,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3382,Z5964⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6204 u98 98),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1372 91),Z6978,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2461,Z3786⟩,⟨⟨(R u1 Z389 1),Z6406,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1735,Z7490,Z1735,Z1735⟩,Z2694,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z6592,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1984 7),(R Z7736 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z5690 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6814,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R u43 Z2243 43),Z3443,(R Z5998 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6260,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1427 91),(R Z7080 u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨Z484,Z6450,Z484,Z484⟩,⟨Z1829,(R Z7526 u28 28),Z1829,Z1829⟩,(R (R u53 Z2741 53) u61 61),Z5005⟩,⟨⟨(R u1 Z817 1),(R Z6640 u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z7759 u28 28),Z2030,Z2030⟩,(R u126 Z3200 126),(R (R Z5735 u56 56) u120 120)⟩,⟨⟨Z1118,(R Z6845 u28 28),Z1118,Z1118⟩,(R (R Z2292 u76 76) u107 107),Z3568,Z6032⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6320 u80 80) u98 98),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7205 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2608,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u29 Z618 29),(R Z6504 u98 98),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R Z1868 u98 98) u99 99),(R Z7592 u28 28),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),Z6688,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2081 u120 120),(R (R Z7800 u98 98) u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3319,(R (R Z5820 u56 56) u120 120)⟩,⟨⟨(R u7 Z1145 7),Z6875,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2342 u110 110),Z3642,Z6094⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6162,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1229 u84 84),Z6898,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u63 (R u43 Z2413 43) 63),Z3735⟩,⟨⟨(R u7 Z341 7),(R Z6372 u98 98),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2664 u99 99),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z6560 u28 28),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1937,(R Z7692 u28 28),Z1937,Z1937⟩,(R u121 Z2962 121),(R (R Z5629 u56 56) u120 120)⟩,⟨⟨(R u20 Z982 20),(R (R Z6786 u80 80) u99 99),(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2186 u98 98),Z3388,Z5974⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6214,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1378 91),Z6990,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2475 u64 64),Z3823⟩,⟨⟨(R u65 Z418 65),Z6416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1788 u3 3),Z7499,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2714 u84 84) u120 120),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z746 71),(R (R Z6604 u98 98) u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1992 7),(R (R Z7743 u28 28) u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3116,Z5696⟩,⟨⟨Z1077,(R Z6819 u28 28),Z1077,Z1077⟩,(R u43 Z2248 43),Z3471,Z6008⟩⟩,⟨⟨⟨Z247,Z6276,Z247,Z247⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z7118 u28 28),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6464 u98 98),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1833,(R Z7543 u98 98),Z1833,Z1833⟩,(R u62 (R u53 Z2780 53) 62),Z5016⟩,⟨⟨(R u65 Z845 65),(R Z6650 u99 99),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2055 u56 56),(R Z7764 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3206 126),Z5762⟩,⟨⟨Z1124,(R Z6849 u99 99),Z1124,Z1124⟩,Z2297,Z3591,Z6050⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6332 u80 80),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7252 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2613,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6514,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R Z1893 u5 5),(R Z7596 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R Z2877 u117 117) u127 127),Z5260⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6700,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z7810 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R (R Z5840 u56 56) u120 120)⟩,⟨⟨(R u71 Z1158 71),Z6882,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2351 62),Z3651,(R Z6110 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6180,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6936 u28 28) u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R Z2448 u107 107) u127 127),Z3759⟩,⟨⟨(R u71 Z361 71),Z6384,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1703 65),(R (R Z7451 u28 28) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2669,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6570 u98 98),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1966,(R Z7696 u28 28),Z1966,Z1966⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6795,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u43 Z2196 43),Z3415,Z5982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6226,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1386 91),(R Z6999 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2497,Z3837⟩,⟨⟨(R u65 Z427 65),(R Z6424 u99 99),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1821,Z7510,Z1821,Z1821⟩,(R (R Z2718 u84 84) u120 120),Z4931⟩,⟨⟨(R Z754 u80 80),(R Z6614 u98 98),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u7 Z1997 7),(R (R Z7747 u28 28) u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3120,Z5712⟩,⟨⟨(R Z1098 u30 30),Z6835,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2259,Z3505,Z6016⟩⟩,⟨⟨⟨Z287,(R Z6294 u80 80),Z287,Z287⟩,⟨(R u126 Z1546 126),(R Z7132 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2560,Z3880⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z6484,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨Z1837,(R Z7568 u28 28),Z1837,Z1837⟩,(R u126 Z2815 126),Z5030⟩,⟨⟨(R u65 Z853 65),Z6664,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2067,(R (R Z7769 u98 98) u99 99),Z2067,Z2067⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨Z1128,(R Z6858 u98 98),Z1128,Z1128⟩,Z2313,Z3615,(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6342 u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1637,Z7261,Z1637,Z1637⟩,Z2632,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6526,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R Z1919 u69 69),Z7632,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2950 121),Z5285⟩,⟨⟨Z917,Z6713,Z917,Z917⟩,⟨(R u121 Z2119 121),(R Z7824 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352,(R (R Z5854 u56 56) u120 120)⟩,⟨⟨(R u71 Z1167 71),(R Z6886 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2360 62),Z3690,Z6120⟩⟩⟩,⟨⟨⟨⟨Z35,Z6192,Z35,Z35⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6957,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R (R Z2452 u107 107) u127 127),Z3775⟩,⟨⟨(R u71 Z367 71),Z6394,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1724,(R (R Z7470 u80 80) u99 99),Z1724,Z1724⟩,Z2680,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z6580,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z7716 u99 99),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z5660 u56 56) u120 120)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z6804,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,(R u43 Z2207 43),Z3425,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z6244,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u91 Z1390 91),(R Z7068 u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2506 u80 80) u110 110),Z3860⟩,⟨⟨Z440,Z6440,Z440,Z440⟩,⟨Z1825,Z7520,Z1825,Z1825⟩,(R u53 Z2731 53),Z4991⟩,⟨⟨(R Z780 u12 12),(R Z6632 u99 99),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2018 71),(R (R Z7751 u28 28) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5727⟩,⟨⟨Z1108,(R (R Z6841 u28 28) u99 99),Z1108,Z1108⟩,Z2285,Z3550,Z6024⟩⟩,⟨⟨⟨Z291,(R Z6306 u80 80),Z291,Z291⟩,⟨(R u63 Z1562 63),Z7163,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R Z2582 u58 58),Z3885⟩,⟨⟨(R u29 Z605 29),(R Z6496 u28 28),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1863,(R Z7588 u28 28),Z1863,Z1863⟩,(R u63 (R u53 Z2836 53) 63),Z5036⟩,⟨⟨Z864,Z6680,Z864,Z864⟩,⟨(R Z2077 u120 120),(R Z7780 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3303 126),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R u7 Z1137 7),(R Z6865 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2332,Z3632,(R Z6076 u99 99)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6356,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1650,(R Z7322 u28 28),Z1650,Z1650⟩,Z2644,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z656,(R Z6536 u28 28),Z656,Z656⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7644 u28 28) u98 98),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2954 121),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),Z6729,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2145,(R Z7830 u99 99),Z2145,Z2145⟩,Z3372,Z5956⟩,⟨⟨(R u71 Z1174 71),Z6890,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2367 62),Z3707,(R Z6130 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6148,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1206 u56 56),Z6895,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u63 Z2404 63),Z3716⟩,⟨⟨(R u7 Z338 7),Z6366,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1657 u80 80),(R (R Z7401 u28 28) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2661,(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z695,(R Z6550 u28 28),Z695,Z695⟩,⟨Z1931,(R Z7688 u28 28),Z1931,Z1931⟩,(R u121 Z2959 121),Z5601⟩,⟨⟨(R u20 Z976 20),(R Z6769 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2161 u58 58),Z3384,Z5968⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6206 u99 99),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1373 91),Z6980,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2463,Z3789⟩,⟨⟨(R u1 Z392 1),Z6408,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1736,(R Z7491 u28 28),Z1736,Z1736⟩,Z2695,(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z725 7),Z6596,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1986 7),(R Z7737 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5691⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6815,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u43 Z2244 43),Z3445,(R Z6000 u98 98)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6264 u98 98),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7085 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u57 Z2522 57),Z3868⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6452,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1830,(R Z7527 u28 28),Z1830,Z1830⟩,(R (R u53 Z2744 53) u61 61),Z5007⟩,⟨⟨(R u1 Z823 1),(R Z6642 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2041,(R Z7760 u28 28),Z2041,Z2041⟩,(R u126 Z3201 126),(R (R Z5740 u56 56) u120 120)⟩,⟨⟨Z1119,(R Z6846 u28 28),Z1119,Z1119⟩,(R (R Z2293 u76 76) u107 107),Z3569,Z6040⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6324 u80 80) u99 99),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1606,(R Z7217 u28 28),Z1606,Z1606⟩,(R Z2610 u98 98),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z621 u5 5),(R Z6506 u99 99),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1871,(R Z7593 u28 28),Z1871,Z1871⟩,(R (R Z2874 u117 117) u120 120),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨Z897,Z6690,Z897,Z897⟩,⟨(R Z2082 u120 120),(R (R Z7801 u98 98) u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3320,Z5821⟩,⟨⟨(R u7 Z1146 7),Z6876,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2344 u110 110),Z3644,Z6098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6164,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6899,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u63 (R u43 Z2418 43) 63),Z3737⟩,⟨⟨(R u7 Z342 7),(R Z6374 u99 99),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1666 1),(R (R Z7448 u28 28) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2665 u99 99),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R Z703 u110 110),(R Z6562 u28 28),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1953,(R Z7693 u28 28),Z1953,Z1953⟩,(R u121 Z2963 121),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R u20 Z983 20),(R Z6789 u80 80),(R u20 Z983 20),(R u20 Z983 20)⟩,(R (R Z2187 u98 98) u110 110),Z3390,Z5976⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6216,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1379 91),(R (R Z6993 u28 28) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2477 u64 64),Z3830⟩,⟨⟨(R u65 Z421 65),(R Z6418 u98 98),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1818,Z7500,Z1818,Z1818⟩,(R (R Z2715 u84 84) u120 120),Z4926⟩,⟨⟨(R u71 Z748 71),(R Z6606 u98 98),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1993 7),(R (R Z7744 u28 28) u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3117,(R (R Z5699 u56 56) u120 120)⟩,⟨⟨Z1079,(R Z6829 u28 28),Z1079,Z1079⟩,(R u43 Z2250 43),Z3472,Z6010⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6284,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z7124,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨(R Z491 u90 90),(R Z6468 u99 99),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1834,Z7561,Z1834,Z1834⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z6652 u99 99),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2057,(R Z7765 u28 28),Z2057,Z2057⟩,(R u126 Z3208 126),(R (R Z5765 u56 56) u120 120)⟩,⟨⟨Z1125,Z6853,Z1125,Z1125⟩,Z2304,Z3593,Z6052⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6334 u80 80),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7254 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2619,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z647 u69 69),Z6516,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1899,Z7627,Z1899,Z1899⟩,(R u57 Z2945 57),Z5261⟩,⟨⟨(R Z913 u84 84),Z6702,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7813 u98 98),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3328,Z5841⟩,⟨⟨(R u71 Z1161 71),Z6883,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2354 62),Z3661,(R Z6112 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6946,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2449 u107 107),Z3760⟩,⟨⟨(R u71 Z363 71),Z6386,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z7461 u80 80) u98 98) u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u20 Z2670 20),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z6572 u98 98),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z7705 u98 98) u99 99),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,(R u126 (R u121 Z2997 121) 126),Z5653⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z6796 u28 28),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,(R u43 Z2198 43),Z3420,Z5984⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1387 91),(R Z7000 u28 28),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2502 u80 80) u110 110),Z3854⟩,⟨⟨(R u65 Z428 65),Z6428,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1822,(R Z7512 u28 28),Z1822,Z1822⟩,(R u53 Z2722 53),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z768,(R Z6618 u98 98),Z768,Z768⟩,⟨(R u71 Z2007 71),(R (R Z7748 u28 28) u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3121,(R (R Z5714 u56 56) u120 120)⟩,⟨⟨Z1103,Z6837,Z1103,Z1103⟩,Z2279,Z3512,Z6018⟩⟩,⟨⟨⟨Z288,(R Z6296 u80 80),Z288,Z288⟩,⟨Z1553,(R Z7134 u28 28),Z1553,Z1553⟩,Z2572,Z3881⟩,⟨⟨(R u91 Z531 91),Z6488,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1838,(R Z7578 u28 28),Z1838,Z1838⟩,(R u126 Z2816 126),Z5031⟩,⟨⟨(R u65 Z854 65),Z6672,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2069,(R Z7774 u98 98),Z2069,Z2069⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5772⟩,⟨⟨Z1129,(R Z6859 u98 98),Z1129,Z1129⟩,(R Z2316 u61 61),Z3616,Z6068⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6348 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1639,Z7262,Z1639,Z1639⟩,(R Z2634 u59 59),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z652,Z6528,Z652,Z652⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7633 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2951 121),Z5287⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6717,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u121 Z2128 121),(R Z7825 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353,(R (R Z5860 u56 56) u120 120)⟩,⟨⟨(R u71 Z1169 71),Z6887,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2362 62),Z3691,Z6124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6196 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6961 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2453 u107 107) u127 127),Z3776⟩,⟨⟨(R u71 Z370 71),Z6398,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1726,(R (R Z7472 u80 80) u99 99),Z1726,Z1726⟩,(R u20 Z2681 20),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z6582,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1976 u98 98) u110 110),Z7727,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,Z3071,Z5665⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z6805,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,(R (R u43 Z2210 43) u59 59),Z3427,(R Z5992 u28 28)⟩⟩,⟨⟨⟨Z141,Z6248,Z141,Z141⟩,⟨(R u91 Z1391 91),(R Z7069 u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨(R u26 Z459 26),Z6442,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1826,(R Z7522 u28 28),Z1826,Z1826⟩,(R u53 Z2732 53),Z4994⟩,⟨⟨Z782,(R Z6634 u99 99),Z782,Z782⟩,⟨(R u71 Z2019 71),(R (R Z7752 u28 28) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3195 126),(R (R Z5729 u56 56) u120 120)⟩,⟨⟨Z1113,(R Z6842 u28 28),Z1113,Z1113⟩,(R Z2289 u107 107),Z3563,Z6026⟩⟩,⟨⟨⟨Z292,(R Z6308 u80 80),Z292,Z292⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7168,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2584 u58 58),Z3886⟩,⟨⟨Z606,Z6498,Z606,Z606⟩,⟨Z1864,(R (R Z7589 u28 28) u98 98),Z1864,Z1864⟩,(R u63 (R u53 Z2839 53) 63),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6682,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z2078,Z7791,Z2078,Z2078⟩,(R u126 Z3306 126),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R u7 Z1139 7),(R Z6866 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2334,Z3633,Z6080⟩⟩,⟨⟨⟨Z334,Z6358,Z334,Z334⟩,⟨(R Z1653 u80 80),(R Z7343 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2646,(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z657,(R (R Z6538 u28 28) u98 98),Z657,Z657⟩,⟨Z1924,(R (R Z7645 u28 28) u99 99),Z1924,Z1924⟩,(R u121 Z2955 121),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6733 u80 80),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2147,Z7843,Z2147,Z2147⟩,Z3373,Z5958⟩,⟨⟨(R u71 Z1175 71),(R Z6891 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2368 62),Z3708,(R Z6132 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6154,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1210,Z6896,Z1210,Z1210⟩,(R u63 (R u43 Z2407 43) 63),Z3722⟩,⟨⟨(R u7 Z339 7),Z6368,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1658 u80 80),(R (R Z7413 u28 28) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2662 u99 99),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z6552 u28 28),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1935,(R (R Z7689 u28 28) u98 98),Z1935,Z1935⟩,(R u121 Z2960 121),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),(R (R Z6783 u28 28) u80 80),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2166,Z3385,(R Z5970 u80 80)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6208 u99 99),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1374 91),(R Z6982 u28 28),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2469,Z3801⟩,⟨⟨(R u1 Z398 1),(R Z6410 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1738,Z7497,Z1738,Z1738⟩,Z2700,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z742 71),Z6600,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1987 7),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3114,Z5693⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6816,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R u43 Z2245 43),Z3469,(R Z6002 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z6268 u99 99),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u29 Z1461 29),Z7091,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u121 Z2535 121),Z3873⟩,⟨⟨(R Z488 u76 76),(R Z6456 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1831,(R Z7528 u28 28),Z1831,Z1831⟩,Z2772,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z6644 u99 99),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2052,(R Z7761 u28 28),Z2052,Z2052⟩,(R u126 Z3203 126),(R (R Z5744 u56 56) u120 120)⟩,⟨⟨Z1121,(R Z6847 u28 28),Z1121,Z1121⟩,(R Z2294 u76 76),Z3570,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6328 u80 80),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1614,(R Z7238 u28 28),Z1614,Z1614⟩,(R Z2611 u98 98),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z629,(R Z6508 u99 99),Z629,Z629⟩,⟨Z1876,(R Z7594 u28 28),Z1876,Z1876⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z5237⟩,⟨⟨Z909,Z6694,Z909,Z909⟩,⟨Z2083,(R Z7808 u98 98),Z2083,Z2083⟩,Z3321,(R (R Z5825 u56 56) u120 120)⟩,⟨⟨(R u7 Z1148 7),Z6878,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2345 u110 110),Z3645,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6900,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2429,Z3742⟩,⟨⟨(R u7 Z343 7),(R Z6376 u99 99),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),(R (R Z7449 u28 28) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2666,(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z6566 u28 28),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1954,(R Z7694 u28 28),Z1954,Z1954⟩,(R u121 Z2964 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),(R Z6791 u80 80),(R u20 Z986 20),(R u20 Z986 20)⟩,(R (R Z2188 u98 98) u110 110),Z3412,Z5978⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6218,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1381 91),(R (R Z6994 u28 28) u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2485,Z3833⟩,⟨⟨(R u65 Z422 65),(R Z6420 u98 98),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1819,(R Z7502 u28 28),Z1819,Z1819⟩,(R Z2716 u84 84),Z4929⟩,⟨⟨(R u71 Z749 71),(R Z6610 u98 98),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1995 7),(R (R Z7745 u28 28) u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3118,(R (R Z5705 u56 56) u120 120)⟩,⟨⟨Z1082,(R Z6831 u98 98),Z1082,Z1082⟩,Z2254,Z3501,Z6012⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6288,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u126 Z1541 126),(R (R Z7129 u28 28) u98 98),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2548 121),Z3878⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6472,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1835,Z7564,Z1835,Z1835⟩,(R u62 Z2789 62),Z5019⟩,⟨⟨(R u65 Z849 65),Z6656,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2058,(R Z7766 u28 28),Z2058,Z2058⟩,(R u126 (R Z3210 u110 110) 126),Z5766⟩,⟨⟨Z1126,Z6854,Z1126,Z1126⟩,Z2306,Z3596,Z6056⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6338 u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1633,(R Z7255 u28 28),Z1633,Z1633⟩,Z2620,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6518,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1902,Z7628,Z1902,Z1902⟩,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6708,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z7815 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3341,(R (R Z5844 u56 56) u120 120)⟩,⟨⟨(R u71 Z1163 71),Z6884,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2356 62),Z3663,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6188,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6949 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2450 u107 107) u127 127),Z3762⟩,⟨⟨(R u71 Z364 71),Z6390,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R Z7465 u80 80) u98 98),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,Z2674,(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z6574 u99 99),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7708 u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u121 Z3046 121),Z5655⟩,⟨⟨Z1023,Z6802,Z1023,Z1023⟩,(R u43 Z2200 43),Z3422,Z5986⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6236 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1388 91),Z7034,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2503 u80 80) u110 110),Z3858⟩,⟨⟨(R u65 Z430 65),Z6430,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1823,Z7518,Z1823,Z1823⟩,(R u53 Z2723 53),Z4983⟩,⟨⟨Z774,(R Z6622 u98 98),Z774,Z774⟩,⟨(R u71 Z2012 71),(R (R Z7749 u28 28) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z3156 121) 126),Z5715⟩,⟨⟨Z1105,(R Z6839 u28 28),Z1105,Z1105⟩,Z2280,Z3531,Z6020⟩⟩,⟨⟨⟨Z289,(R Z6300 u80 80),Z289,Z289⟩,⟨(R u29 Z1555 29),(R Z7135 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2576,Z3882⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6492,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1861,Z7584,Z1861,Z1861⟩,(R u126 Z2818 126),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),Z6674,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2071,(R Z7778 u99 99),Z2071,Z2071⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨(R u7 Z1132 7),(R Z6861 u98 98),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2318 u61 61),Z3619,(R Z6072 u98 98)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6350,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1641,Z7290,Z1641,Z1641⟩,Z2640,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z653,Z6530,Z653,Z653⟩,⟨(R (R Z1921 u69 69) u117 117),Z7639,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u121 Z2952 121),(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R u91 Z954 91),Z6718,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2136,(R Z7827 u99 99),Z2136,Z2136⟩,Z3355,(R (R Z5866 u56 56) u120 120)⟩,⟨⟨(R u71 Z1171 71),Z6888,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2364 62),Z3692,Z6126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6200,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1368 91),Z6969,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2454,Z3780⟩,⟨⟨(R Z386 u80 80),Z6400,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1729,(R Z7480 u80 80),Z1729,Z1729⟩,(R u20 Z2682 20),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z720 7),Z6584,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1977,Z7728,Z1977,Z1977⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5669 u56 56) u120 120)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6807,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R (R u43 Z2212 43) u59 59),Z3428,Z5994⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6252,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u91 Z1392 91),(R Z7071 u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3862⟩,⟨⟨(R Z462 u12 12),Z6444,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1827,(R (R Z7523 u28 28) u98 98),Z1827,Z1827⟩,(R u53 Z2735 53),Z5002⟩,⟨⟨(R Z783 u12 12),(R Z6636 u99 99),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2023 71),(R (R Z7753 u28 28) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3197 126),Z5730⟩,⟨⟨Z1114,(R Z6843 u28 28),Z1114,Z1114⟩,(R (R Z2290 u76 76) u107 107),Z3564,Z6028⟩⟩,⟨⟨⟨Z293,(R (R Z6312 u28 28) u80 80),Z293,Z293⟩,⟨(R u91 Z1584 91),Z7169,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2586 u58 58),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u29 Z609 29),Z6500,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R Z1866 u98 98) u99 99),(R (R Z7590 u28 28) u99 99),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,(R u63 Z2842 63),Z5040⟩,⟨⟨(R u20 Z877 20),Z6684,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z2079 u120 120),(R (R Z7798 u98 98) u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3317,Z5817⟩,⟨⟨(R u7 Z1141 7),(R Z6867 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2336,Z3635,Z6084⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6360,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1654,(R (R Z7354 u28 28) u98 98),Z1654,Z1654⟩,Z2648,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z663,(R (R Z6542 u28 28) u99 99),Z663,Z663⟩,⟨Z1925,(R Z7647 u28 28),Z1925,Z1925⟩,(R u121 Z2956 121),Z5301⟩,⟨⟨(R u20 Z971 20),(R Z6738 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2151,Z7844,Z2151,Z2151⟩,Z3375,Z5960⟩,⟨⟨Z1182,Z6892,Z1182,Z1182⟩,Z2370,Z3710,Z6134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6160,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1222,Z6897,Z1222,Z1222⟩,(R u63 Z2411 63),Z3733⟩,⟨⟨(R u7 Z340 7),(R Z6370 u98 98),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1659,(R (R (R Z7445 u28 28) u80 80) u98 98),Z1659,Z1659⟩,(R Z2663 u99 99),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z6554 u28 28),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1936,(R (R Z7690 u28 28) u99 99),Z1936,Z1936⟩,(R u121 Z2961 121),Z5625⟩,⟨⟨(R u20 Z980 20),(R (R Z6785 u80 80) u98 98),(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R Z2183 u98 98) u110 110),Z3386,(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1375 91),Z6988,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2472,Z3803⟩,⟨⟨(R u65 Z415 65),(R Z6412 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u43 Z1773 43),Z7498,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2706,(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R Z6602 u98 98) u99 99),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1990 7),(R (R Z7742 u28 28) u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3115,(R (R Z5695 u56 56) u120 120)⟩,⟨⟨Z1076,Z6817,Z1076,Z1076⟩,(R u43 Z2247 43),Z3470,(R Z6004 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6272,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z7097 u28 28),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2541 121),Z3874⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6460,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1832,(R Z7529 u28 28),Z1832,Z1832⟩,(R u62 (R u53 Z2777 53) 62),Z5014⟩,⟨⟨(R u65 Z843 65),(R Z6646 u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2053 u56 56),(R Z7763 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3204 126),(R (R Z5750 u56 56) u120 120)⟩,⟨⟨Z1123,(R Z6848 u98 98),Z1123,Z1123⟩,Z2295,Z3589,Z6048⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6330 u80 80),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7249 u28 28) u98 98),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2612 u98 98),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z632,Z6512,Z632,Z632⟩,⟨(R u53 Z1879 53),(R Z7595 u28 28),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R Z2876 u120 120) u127 127),Z5239⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6698,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7809 u98 98),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3322,(R (R Z5829 u56 56) u120 120)⟩,⟨⟨(R u7 Z1149 7),Z6879,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2346 u110 110),Z3649,Z6102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6176 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6922 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2431,Z3756⟩,⟨⟨(R u7 Z344 7),Z6380,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1674 1),(R (R Z7450 u28 28) u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2668,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z705,(R Z6568 u28 28),Z705,Z705⟩,⟨Z1960,(R Z7695 u28 28),Z1960,Z1960⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R u20 Z989 20),Z6793,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u43 Z2194 43),Z3413,Z5980⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6224,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1384 91),(R Z6996 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2488,Z3835⟩,⟨⟨(R u65 Z424 65),(R Z6422 u99 99),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1820,Z7508,Z1820,Z1820⟩,(R (R Z2717 u84 84) u120 120),Z4930⟩,⟨⟨(R u71 Z751 71),(R Z6612 u98 98),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1996 7),(R (R Z7746 u28 28) u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3119,Z5710⟩,⟨⟨Z1088,(R Z6832 u99 99),Z1088,Z1088⟩,Z2256,Z3503,Z6014⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6292,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u126 Z1542 126),(R (R Z7130 u28 28) u99 99),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2556 u117 117),Z3879⟩,⟨⟨Z493,Z6476,Z493,Z493⟩,⟨Z1836,Z7566,Z1836,Z1836⟩,(R u62 Z2790 62),Z5029⟩,⟨⟨(R u65 Z851 65),Z6660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2061,(R Z7768 u28 28),Z2061,Z2061⟩,(R u63 Z3231 63),Z5768⟩,⟨⟨Z1127,(R (R Z6856 u98 98) u99 99),Z1127,Z1127⟩,Z2310,Z3613,Z6058⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6340 u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1634,(R Z7258 u99 99),Z1634,Z1634⟩,Z2623,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6524,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1908,Z7631,Z1908,Z1908⟩,(R u121 Z2949 121),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6710,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z7823 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351,(R (R Z5850 u56 56) u120 120)⟩,⟨⟨(R u71 Z1165 71),Z6885,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2358 62),Z3689,Z6118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6190,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6955,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R Z2451 u127 127),Z3763⟩,⟨⟨(R u71 Z366 71),Z6392,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1723,(R (R Z7466 u80 80) u98 98),Z1723,Z1723⟩,(R u20 Z2675 20),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z6576 u99 99),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1974 u110 110),(R Z7714 u99 99),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 (R u91 Z3048 91) 121),Z5656⟩,⟨⟨(R u53 Z1027 53),Z6803,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u43 Z2204 43),Z3424,Z5988⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6240,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1389 91),(R Z7058 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2504 u80 80) u110 110),Z3859⟩,⟨⟨(R u65 Z431 65),Z6432,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1824,Z7519,Z1824,Z1824⟩,(R u53 Z2729 53),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R Z779 u12 12),(R Z6626 u98 98),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u71 Z2013 71),(R (R Z7750 u28 28) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z3191 62),Z5725⟩,⟨⟨Z1106,(R (R Z6840 u28 28) u98 98),Z1106,Z1106⟩,Z2282,Z3547,Z6022⟩⟩,⟨⟨⟨Z290,(R Z6304 u80 80),Z290,Z290⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7158,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R Z2581 u58 58),Z3883⟩,⟨⟨Z599,(R Z6494 u28 28),Z599,Z599⟩,⟨Z1862,Z7586,Z1862,Z1862⟩,Z2825,Z5034⟩,⟨⟨Z859,Z6678,Z859,Z859⟩,⟨Z2074,(R Z7779 u99 99),Z2074,Z2074⟩,(R u126 Z3302 126),Z5777⟩,⟨⟨(R u7 Z1135 7),(R Z6864 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2320 u61 61),Z3620,(R Z6074 u99 99)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6352,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1643,(R (R Z7297 u28 28) u80 80),Z1643,Z1643⟩,Z2643,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z654,Z6532,Z654,Z654⟩,⟨(R (R Z1922 u69 69) u117 117),Z7641,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2953 121),Z5292⟩,⟨⟨(R u91 Z958 91),(R Z6721 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2143,(R Z7828 u99 99),Z2143,Z2143⟩,Z3359,Z5954⟩,⟨⟨(R u71 Z1172 71),Z6889,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2365 62),Z3696,Z6128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6202 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1369 91),(R Z6972 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2459,Z3782⟩,⟨⟨Z387,Z6404,Z387,Z387⟩,⟨Z1734,(R Z7486 u80 80),Z1734,Z1734⟩,(R u20 Z2686 20),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z6586,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1981 7),Z7731,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5684 u56 56) u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6808 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2242,Z3441,Z5996⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6256 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u91 Z1393 91),(R (R Z7072 u28 28) u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2516 57),Z3864⟩,⟨⟨Z473,Z6448,Z473,Z473⟩,⟨Z1828,(R (R Z7524 u28 28) u99 99),Z1828,Z1828⟩,(R u53 Z2738 53),Z5004⟩,⟨⟨Z811,(R Z6638 u99 99),Z811,Z811⟩,⟨(R Z2024 u99 99),(R Z7755 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 Z3199 126),Z5733⟩,⟨⟨Z1115,(R Z6844 u28 28),Z1115,Z1115⟩,(R (R Z2291 u76 76) u107 107),Z3566,Z6030⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6316 u80 80),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1585 91),Z7170,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2607 u98 98),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u29 Z615 29),(R Z6502 u98 98),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1867 u98 98) u99 99),(R Z7591 u28 28),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6686,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z2080 u120 120),(R (R Z7799 u98 98) u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3318,Z5818⟩,⟨⟨(R u7 Z1143 7),Z6874,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2339,Z3641,Z6092⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6362 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1655 u80 80),(R (R Z7355 u28 28) u99 99),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2652,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z683,(R (R Z6544 u28 28) u99 99),Z683,Z683⟩,⟨Z1926,(R Z7648 u28 28),Z1926,Z1926⟩,(R u121 Z2957 121),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),Z6744,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2157 u58 58),Z7846,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3380,Z5962⟩,⟨⟨(R u20 Z1187 20),(R Z6893 u98 98),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2401,Z3713,Z6136⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25708 ok25708)
