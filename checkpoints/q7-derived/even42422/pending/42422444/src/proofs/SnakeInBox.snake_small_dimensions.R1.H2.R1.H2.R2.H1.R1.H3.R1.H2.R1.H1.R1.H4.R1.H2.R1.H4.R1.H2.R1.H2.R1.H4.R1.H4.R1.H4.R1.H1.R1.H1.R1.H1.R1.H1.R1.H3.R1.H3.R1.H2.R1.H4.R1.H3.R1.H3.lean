import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s28297 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1572936) (lf 90117) (lf 90117)) (node (lf 16040452267) (lf 1035947767908483158) (lf 16040452267) (lf 16040452267)) (node (lf 1827034) (lf 7305604282303086018568) (lf 1827034) (lf 1827034)) (node (lf 3178821) (lf 7305793455477668479024) (lf 3178821) (lf 3178821))) (node (node (lf 221195) (lf 1026926279700283436) (lf 221195) (lf 221195)) (node (lf 103916399648923) (lf 1103509461450686476) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3187075)) (node (node (lf 221197) (lf 125351037157428) (lf 221197) (lf 221197)) (node (lf 56630687899719) (lf 1130512369127571492) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056437) (lf 7010501419716539875348) (lf 2056437) (lf 2056437)) (lf 1116987273641295883)) (node (node (lf 7046832137) (lf 981886979388653626) (lf 7046832137) (lf 7046832137)) (node (lf 119311307530437) (lf 1103490773510832196) (lf 119311307530437) (lf 119311307530437)) (node (lf 210014640652350) (lf 999900282681540634) (lf 210014640652350) (lf 210014640652350)) (lf 119856096297046))) (node (node (node (lf 1597575) (lf 119860995244116) (lf 1597575) (lf 1597575)) (node (lf 12550856883) (lf 137999045009434) (lf 12550856883) (lf 12550856883)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 999906881764573252) (lf 3424597) (lf 3424597))) (node (node (lf 1433759) (lf 1026915279752052780) (lf 1433759) (lf 1433759)) (node (lf 106115691405495) (lf 1130512368053829652) (lf 106115691405495) (lf 106115691405495)) (node (lf 136355080093924) (lf 6051225687487578062860) (lf 136355080093924) (lf 136355080093924)) (lf 1105931)) (node (node (lf 11208532131) (lf 8486340043499488362550) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1130512369261789222) (lf 48933166948361) (lf 48933166948361)) (node (lf 991349) (lf 8560054943508725055508) (lf 991349) (lf 991349)) (lf 136348502523956)) (node (node (lf 129205167022243) (lf 126456722931784) (lf 129205167022243) (lf 129205167022243)) (node (lf 65426780905495) (lf 1130531063375659082) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 909828290805055524) (lf 3195149) (lf 3195149)) (lf 1053967666459263076))) (node (node (node (lf 4630683653) (lf 136354743648356) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 1103478674856214536) (lf 101717107957927) (lf 101717107957927)) (node (lf 128108474425509) (lf 7231916385199915925512) (lf 128108474425509) (lf 128108474425509)) (node (lf 3514795) (lf 8560289157077627813956) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 981884780365135924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624304824) (lf 1130514567211335702) (lf 106115624304824) (lf 106115624304824)) (node (lf 1126030764498567338) (lf 7305658327697637818380) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 14228217940)) (node (node (lf 55528894341157) (lf 8043735279319965663286) (lf 55528894341157) (lf 55528894341157)) (node (lf 1810635) (lf 1130525563669954602) (lf 1810635) (lf 1810635)) (node (lf 7986798647) (lf 8191327227616722354196) (lf 7986798647) (lf 7986798647)) (lf 954865384912748602)) (node (node (lf 11068532859376786243596) (lf 1053967670016032868) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16644776148) (lf 7453115184498247565320) (lf 16644776148) (lf 16644776148)) (node (lf 3522845) (lf 8781650068370359042084) (lf 3522845) (lf 3522845)) (lf 126455380754476))) (node (node (node (lf 319495) (lf 864791195556429868) (lf 319495) (lf 319495)) (node (lf 12886417590) (lf 1130484879725854732) (lf 12886417590) (lf 12886417590)) (node (lf 108203214782563847118569510) (lf 8781505937789120135176) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3211631)) (node (node (lf 100066162565254) (lf 128655746220084) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235375299) (lf 1130525562596212762) (lf 15235375299) (lf 15235375299)) (node (lf 131407344877742) (lf 7231799298206673846292) (lf 131407344877742) (lf 131407344877742)) (lf 16643981323)) (node (node (lf 127005875298467) (lf 981890284366020666) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 134702926594110) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 8191147084731138834454) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 136352327884920)) (node (node (lf 3288719403) (lf 1053968763756265544) (lf 3288719403) (lf 3288719403)) (node (lf 120410684874907) (lf 6124994647185017716744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 8560172046994641551398) (lf 3424565) (lf 3424565)) (lf 116560447045686)))) (node (node (node (node (lf 286739) (lf 15302393956) (lf 286739) (lf 286739)) (node (lf 8781505959783715651750) (lf 1117018059967332438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967062686) (lf 6272631650169745866760) (lf 14967062686) (lf 14967062686)) (node (lf 3227975) (lf 8191246178216592326704) (lf 3227975) (lf 3227975))) (node (node (lf 1269899) (lf 954857684640268332) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 1130485979774369812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274597) (lf 828743704692031500) (lf 7047274597) (lf 7047274597)) (lf 3416479)) (node (node (lf 10671579287) (lf 1035947767908483124) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 1130525563267301412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056439) (lf 8560027921910960783380) (lf 2056439) (lf 2056439)) (lf 102263909990452)) (node (node (lf 58827831877675) (lf 8412697184591615311930) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307415701) (lf 1103509465208782916) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907)) (lf 128649974693899))) (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 138004682154094) (lf 12550824083) (lf 12550824083)) (node (lf 8634112179769926238370) (lf 7453232278088559411208) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490135) (lf 972886383511928902) (lf 3490135) (lf 3490135))) (node (node (lf 1812111379) (lf 8412697176895033917484) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 1103509461987557396) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030211084331) (lf 7231817308207136849932) (lf 61030211084331) (lf 61030211084331)) (lf 12214919222)) (node (node (lf 11476983971) (lf 105565330784310) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1103509463195516966) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 7453277320681902964756) (lf 2040053) (lf 2040053)) (lf 100064886849590)) (node (node (lf 8633913990596238000266) (lf 1026937276158738516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973401685) (lf 1130534362850115672) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 1071957877390688292) (lf 3260687) (lf 3260687)) (lf 1117019160754192486))) (node (node (node (lf 11074084997) (lf 819749693805723692) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 1130507969201946632) (lf 101717107859607) (lf 101717107859607)) (node (lf 1099005867797004452) (lf 8560081958509419560968) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457381) (lf 8781623065464292442182) (lf 3457381) (lf 3457381))) (node (node (lf 14228299922) (lf 102259413696564) (lf 14228299922) (lf 14228299922)) (node (lf 1597507) (lf 1130493676758532122) (lf 1597507) (lf 1597507)) (node (lf 7315693613) (lf 7969759128750899150860) (lf 7315693613) (lf 7315693613)) (lf 14630838362)) (node (node (lf 94569074278532) (lf 9150539923744552026166) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832722061) (lf 138001058758704) (lf 14832722061) (lf 14832722061)) (node (lf 136356019617974) (lf 6051225692985136201750) (lf 136356019617974) (lf 136356019617974)) (lf 981886982677020730)) (node (node (lf 103915460059301) (lf 1026937269984591944) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794139) (lf 5682263782215928414216) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 7969786164642314584102) (lf 3408169) (lf 3408169)) (lf 1572916))) (node (node (node (lf 1368199) (lf 8486322023603420708908) (lf 1368199) (lf 1368199)) (node (lf 16644571321) (lf 1130494775330652172) (lf 16644571321) (lf 16644571321)) (node (lf 131407277777063) (lf 8560172030501967134728) (lf 131407277777063) (lf 131407277777063)) (lf 3359091)) (node (node (lf 6107127827) (lf 119852807815220) (lf 6107127827) (lf 6107127827)) (node (lf 11953940559313576148996) (lf 1130494776941264932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908913) (lf 6125012668180596998164) (lf 1908913) (lf 1908913)) (lf 819749699509993516)) (node (node (lf 1035927981061849222) (lf 1116998273187381306) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698586323) (lf 134704671424600) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 8560289131788860375062) (lf 2056379) (lf 2056379)) (lf 136348770959432)) (node (node (lf 3154468903) (lf 1035944469373567060) (lf 3154468903) (lf 3154468903)) (node (lf 9224362949183415074970) (lf 7010438362724686807048) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3359031) (lf 8560181054193896308774) (lf 3359031) (lf 3359031)) (lf 126456051843126)))) (node (node (node (node (lf 1106053) (lf 14227767368) (lf 1106053) (lf 1106053)) (node (lf 12953460911) (lf 8634103167064992415834) (lf 12953460911) (lf 12953460911)) (node (lf 6913040483) (lf 7231862342004387381256) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 909831590682116158) (lf 3457353) (lf 3457353))) (node (node (lf 1206988890263601156) (lf 1035922479140896812) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953559227) (lf 1103473178103300116) (lf 12953559227) (lf 12953559227)) (node (lf 66527500738633) (lf 7453151215494289850380) (lf 66527500738633) (lf 66527500738633)) (lf 3539325)) (node (node (lf 14966579351) (lf 1053967664244621364) (lf 14966579351) (lf 14966579351)) (node (lf 126457193447558) (lf 1130534359360454692) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056419) (lf 828753600833699860) (lf 2056419) (lf 2056419)) (lf 116553870114827)) (node (node (lf 90068884532267569981440010) (lf 8486529196882861523002) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9002984002601856041108) (lf 1130525565549002822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3416479) (lf 7969759141945038684196) (lf 3416479) (lf 3416479)) (lf 136348770959446))) (node (node (node (lf 1089541) (lf 15704342614) (lf 1089541) (lf 1089541)) (node (lf 11363716796102272647188) (lf 1103464381204840456) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 57731139018789) (lf 8781397851398063046664) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473755) (lf 999917876880851032) (lf 3473755) (lf 3473755))) (node (node (lf 10134659219) (lf 8486529189186280128556) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299327646) (lf 1130494776001740822) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 13355938164705535475786) (lf 8559982881516640485388) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 12482723851)) (node (node (lf 15235113123) (lf 1053947878135644214) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 1130500274902138922) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 991351) (lf 855785094202769428) (lf 991351) (lf 991351)) (lf 981884783653765174)) (node (node (lf 26941055131661) (lf 119859653066838) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901719) (lf 1130534363923857512) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 8191237164420267802660) (lf 3211543) (lf 3211543)) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 954857684640104492) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322663) (lf 1130514566271811592) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029942616135) (lf 909828288926007304) (lf 61029942616135) (lf 61029942616135)) (lf 3424615)) (node (node (lf 1237015) (lf 1026922976333217844) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 1130500273828397082) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833871) (lf 7453376395475658784780) (lf 61030076833871) (lf 61030076833871)) (lf 15301959780)) (node (node (lf 1026915284114751620) (lf 8634058111277509328950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832672909) (lf 1103490772168654896) (lf 14832672909) (lf 14832672909)) (node (lf 1693419988264583256) (lf 6125057705276382412822) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1035930178205564986)) (node (node (lf 97318390243469) (lf 125351037157448) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558297154224275482) (lf 7010429355525432049672) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 891813892429758502) (lf 3260715) (lf 3260715)) (lf 14630469684))) (node (node (node (lf 1188989884648439812) (lf 7822257251347178405932) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 32439015923739) (lf 138001058463756) (lf 32439015923739) (lf 32439015923739)) (node (lf 127008828350631) (lf 8560181037701221892104) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 120409073901723) (lf 136347495497780) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369674949) (lf 1130500274499485732) (lf 15369674949) (lf 15369674949)) (node (lf 974947) (lf 7231817312605183361044) (lf 974947) (lf 974947)) (lf 105564660097068)) (node (node (lf 2617548809) (lf 1026922976333332538) (lf 2617548809) (lf 2617548809)) (node (lf 14698569875) (lf 138004682702958) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 828752501724708890) (lf 2007261) (lf 2007261)) (lf 1026937269984591883)) (node (node (lf 7449468967) (lf 8486484175180238897236) (lf 7449468967) (lf 7449468967)) (node (lf 1810645) (lf 7969669054559328321544) (lf 1810645) (lf 1810645)) (node (lf 3359035) (lf 855785095679164458) (lf 3359035) (lf 3359035)) (lf 12482838586)))) (node (node (node (node (lf 1597573) (lf 15435874376) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 9150639022727563657306) (lf 3691421747) (lf 3691421747)) (node (lf 15772459235) (lf 8191093033839028895752) (lf 15772459235) (lf 15772459235)) (node (lf 3293515) (lf 1071961177267748926) (lf 3293515) (lf 3293515))) (node (node (lf 1302667) (lf 8412670155297269645356) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 1103486372243030036) (lf 1564735) (lf 1564735)) (node (lf 15638257893) (lf 8781316788803793485836) (lf 15638257893) (lf 15638257893)) (lf 3441023)) (node (node (lf 2885984291) (lf 837769591081353270) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 138001058676774) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859763) (lf 7969741118750436147220) (lf 1859763) (lf 1859763)) (lf 125353386082356)) (node (node (lf 129204227498147) (lf 9150639005135377612858) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775720983) (lf 1130534361642156102) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 8560081973902582349860) (lf 3178761) (lf 3178761)) (lf 1035947770391609434))) (node (node (node (lf 4630585349) (lf 128657491050586) (lf 4630585349) (lf 4630585349)) (node (lf 34638307581975) (lf 1130493675550572552) (lf 34638307581975) (lf 34638307581975)) (node (lf 107598678058756990325784612) (lf 7305676339897124077576) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375457) (lf 1071984267011932264) (lf 3375457) (lf 3375457))) (node (node (lf 10403111059) (lf 837769590141796404) (lf 10403111059) (lf 10403111059)) (node (lf 106115691421873) (lf 138001058545686) (lf 106115691421873) (lf 106115691421873)) (node (lf 13355938164155175485482) (lf 8560027917512914272268) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1573003)) (node (node (lf 6778298403) (lf 1026920777310076982) (lf 6778298403) (lf 6778298403)) (node (lf 15772246211) (lf 1130511270018580522) (lf 15772246211) (lf 15772246211)) (node (lf 974951) (lf 7969885233938512265236) (lf 974951) (lf 974951)) (lf 1116992772475125814)) (node (node (lf 59926672416781) (lf 136352327729238) (lf 59926672416781) (lf 59926672416781)) (node (lf 66526426865737) (lf 6493884492663606050824) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 8191327236412815376420) (lf 3195163) (lf 3195163)) (lf 116559775957036))) (node (node (node (lf 7231862348606289805445) (lf 1035922479140732972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076626847213796245654) (lf 1103509461182251016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 1071957875511640072) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 10256777044238822162438) (lf 12885606452) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13624729795) (lf 1130511268944838682) (lf 13624729795) (lf 13624729795)) (node (lf 13503516619794991923246) (lf 8191327223218675843084) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 15704580202)) (node (node (lf 6912663591) (lf 8634112154473037873206) (lf 6912663591) (lf 6912663591)) (node (lf 7449731147) (lf 1130525564072607792) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 828753600967917590) (lf 136905775325369) (lf 136905775325369)) (lf 1116994971498381370)) (node (node (lf 846773498580123788) (lf 1053962166686400584) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510733373595) (lf 8559955857719852957704) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522861) (lf 1044936279760633894) (lf 3522861) (lf 3522861)) (lf 16643981364))) (node (node (node (lf 9195012228) (lf 105564659580972) (lf 9195012228) (lf 9195012228)) (node (lf 1414162721943142426) (lf 1130512367516958732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076870068535266394278) (lf 8781623031379431981064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251)) (node (node (lf 981886983952621706) (lf 1035944469373550644) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1026937276495052932) (lf 1130507971080994852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811059) (lf 8191048004439824875540) (lf 811059) (lf 811059)) (lf 1026915282100977708)) (node (node (lf 7046750217) (lf 954865381355978810) (lf 7046750217) (lf 7046750217)) (node (lf 12544308436063486623764) (lf 1130525565012131902) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986864191) (lf 7305658335394219212826) (lf 7986864191) (lf 7986864191)) (lf 1053958870366240852)) (node (node (lf 12819243183) (lf 8634103163766457532500) (lf 12819243183) (lf 12819243183)) (node (lf 6376054863) (lf 6272586614173472079880) (lf 6376054863) (lf 6376054863)) (node (lf 3522875) (lf 972878686393663536) (lf 3522875) (lf 3522875)) (lf 125356808634426))))) (node (node (node (node (node (lf 548869) (lf 14228652116) (lf 548869) (lf 548869)) (node (lf 12819226791) (lf 1053962166686400598) (lf 12819226791) (lf 12819226791)) (node (lf 14967062686) (lf 7453178234893030866952) (lf 14967062686) (lf 14967062686)) (node (lf 3195205) (lf 7969876242132420296752) (lf 3195205) (lf 3195205))) (node (node (lf 352267) (lf 1035933478955040812) (lf 352267) (lf 352267)) (node (lf 103916399583387) (lf 1130531059214909452) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908841) (lf 6124985642184786214924) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 1812111373) (lf 128649974693940) (lf 1812111373) (lf 1812111373)) (node (lf 98530627489893313900199942) (lf 1103492970386636836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007267) (lf 7231862348601457147924) (lf 2007267) (lf 2007267)) (lf 1116987274916986924)) (node (node (lf 1333122667527847972) (lf 1026922976333447226) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 119311307530389) (lf 1130512371275055172) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014640521278) (lf 8191327230915257237530) (lf 210014640521278) (lf 210014640521278)) (lf 125353654517846))) (node (node (node (lf 1204363) (lf 125358553464916) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 137999850315814) (lf 12282388643) (lf 12282388643)) (node (lf 15504007331) (lf 7010510420318724866056) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 1044942878038360132) (lf 3490133) (lf 3490133))) (node (node (lf 95668115947654) (lf 1035922479141011500) (lf 95668115947654) (lf 95668115947654)) (node (lf 106115691405487) (lf 1130514567077117972) (lf 106115691405487) (lf 106115691405487)) (node (lf 1925227) (lf 6125012663782550487052) (lf 1925227) (lf 1925227)) (lf 11543863340)) (node (node (lf 11476967587) (lf 8633913996089433210934) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 1130514568285077542) (lf 57729259970569) (lf 57729259970569)) (node (lf 958565) (lf 828759098391920660) (lf 958565) (lf 958565)) (lf 136347495333899)) (node (node (lf 6862972516324592599178) (lf 128655746220104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215151174) (lf 1130534361910591562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 972878685588357156) (lf 3162383) (lf 3162383)) (lf 1117018059967332363))) (node (node (node (lf 4630814725) (lf 128658296356966) (lf 4630814725) (lf 4630814725)) (node (lf 105015777091751) (lf 1130500272620437512) (lf 105015777091751) (lf 105015777091751)) (node (lf 125909316706469) (lf 7305703361494888349704) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 8781560015069509140550) (lf 3375461) (lf 3375461))) (node (node (lf 1220629) (lf 1026920777309929524) (lf 1220629) (lf 1220629)) (node (lf 106115624304816) (lf 1130525562327777302) (lf 106115624304816) (lf 106115624304816)) (node (lf 1126029114627145898) (lf 7453232280287582666764) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 1106006)) (node (node (lf 55528894275589) (lf 8412670160794827784246) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663117) (lf 1103509463463952426) (lf 1663117) (lf 1663117)) (node (lf 16712130791) (lf 8560262109091584475156) (lf 16712130791) (lf 16712130791)) (lf 102263910219834)) (node (node (lf 97318390292645) (lf 1117018064799334500) (lf 97318390292645) (lf 97318390292645)) (node (lf 16644776148) (lf 7969624018563054534664) (lf 16644776148) (lf 16644776148)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943)) (lf 136350985551916))) (node (node (node (lf 581639) (lf 7822239236948668891180) (lf 581639) (lf 581639)) (node (lf 136352328261814) (lf 1130485979237498892) (lf 136352328261814) (lf 136352328261814)) (node (lf 128108608643271) (lf 7305793433487435923464) (lf 128108608643271) (lf 128108608643271)) (lf 3285391)) (node (node (lf 819742003734659206) (lf 136352327729204) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 1130531060154433562) (lf 1613893) (lf 1613893)) (node (lf 1958121) (lf 8191029990041315360788) (lf 1958121) (lf 1958121)) (lf 16644137080)) (node (node (lf 127005875364007) (lf 1026926280639807546) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 138001461477438) (lf 5839167571) (lf 5839167571)) (node (lf 1121530463204868280) (lf 972878684648833046) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 9060401224)) (node (node (lf 3288719399) (lf 1117019159478976584) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675210) (lf 6272568599774962565128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473717) (lf 7453376409769309945894) (lf 3473717) (lf 3473717)) (lf 12214517814)))) (node (node (node (node (lf 548883) (lf 15436611686) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 1053968763756265558) (lf 1450033) (lf 1450033)) (node (lf 778329) (lf 6493992579054663139336) (lf 778329) (lf 778329)) (node (lf 3260743) (lf 8560181059691454447664) (lf 3260743) (lf 3260743))) (node (node (lf 1400971) (lf 94563771940908) (lf 1400971) (lf 1400971)) (node (lf 9224227824150619963546) (lf 1130488178797658132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500755017) (lf 7010429357724455305228) (lf 66527500755017) (lf 66527500755017)) (lf 3441021)) (node (node (lf 12819095707) (lf 1053962166686400564) (lf 12819095707) (lf 12819095707)) (node (lf 13356253318) (lf 1103509463061299236) (lf 13356253318) (lf 13356253318)) (node (lf 2023651) (lf 8781388850795878055956) (lf 2023651) (lf 2023651)) (lf 12886040628)) (node (node (lf 90067113590792198824411146) (lf 8486484160886587736122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510330671253) (lf 1130534361507938372) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619)) (lf 128652189450326))) (node (node (node (lf 1597587) (lf 14630469718) (lf 1597587) (lf 1597587)) (node (lf 837769598262853778) (lf 1130480481410842632) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1876069) (lf 7969741112153366380552) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 999907981276201030) (lf 3359067) (lf 3359067))) (node (node (lf 1812127763) (lf 8486484153190006341676) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309487) (lf 1130534358286712852) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930564976683) (lf 7305604284502109274124) (lf 59930564976683) (lf 59930564976683)) (lf 12214951990)) (node (node (lf 12013854883) (lf 981890284097585206) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1130531060959739942) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 7969786154746709934100) (lf 2007269) (lf 2007269)) (lf 954863182198259723)) (node (node (lf 8633913991695749628042) (lf 1035944475413495892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106603593) (lf 1130531064717836382) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 7969849213937586257956) (lf 3293455) (lf 3293455)) (lf 1117021358502264843))) (node (node (node (lf 13221568645) (lf 837764092583641132) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669479) (lf 1103489669972656136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1099004218327990436) (lf 855785093397463048) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506533) (lf 8560289158177139441734) (lf 3506533) (lf 3506533))) (node (node (lf 116558232961156) (lf 954865381221548084) (lf 116558232961156) (lf 116558232961156)) (node (lf 4765294659) (lf 1130494776270176282) (lf 4765294659) (lf 4765294659)) (node (lf 1639370194860933164) (lf 7305703363693911605260) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 14630469643)) (node (node (lf 125355869642914) (lf 1035927976699150390) (lf 125355869642914) (lf 125355869642914)) (node (lf 1810629) (lf 1130507971886301232) (lf 1810629) (lf 1810629)) (node (lf 2039929) (lf 6125012669280108625942) (lf 2039929) (lf 2039929)) (lf 1026922976333217803)) (node (node (lf 95119232770189) (lf 1053958868151468104) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909840411) (lf 6124985639985762959368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 8560081975002093977638) (lf 3457321) (lf 3457321)) (lf 589876))) (node (node (node (lf 1630343) (lf 8633895976193365557292) (lf 1630343) (lf 1630343)) (node (lf 1531963) (lf 1130496974353940492) (lf 1531963) (lf 1531963)) (node (lf 135805324288199) (lf 7453376393276635529224) (lf 135805324288199) (lf 135805324288199)) (lf 3391859)) (node (node (lf 6107389979) (lf 125351037042740) (lf 6107389979) (lf 6107389979)) (node (lf 14295802051) (lf 1103475378200330276) (lf 14295802051) (lf 14295802051)) (node (lf 15973810352) (lf 6272586620770541846548) (lf 15973810352) (lf 15973810352)) (lf 837764092583575563)) (node (node (lf 1035927981531652230) (lf 954865381221662778) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916739) (lf 138003608961118) (lf 14295916739) (lf 14295916739)) (node (lf 25502318700) (lf 6125057707475405668378) (lf 25502318700) (lf 25502318700)) (lf 116557292945492)) (node (node (lf 4228243499) (lf 1053958868151484500) (lf 4228243499) (lf 4228243499)) (node (lf 9224371956382669815962) (lf 7231799291609604079624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408183) (lf 8781559997477323096102) (lf 3408183) (lf 3408183)) (lf 128655075131446)))) (node (node (node (node (lf 1138821) (lf 704584) (lf 1138821) (lf 1138821)) (node (lf 12953460909) (lf 9150612001129799385178) (lf 12953460909) (lf 12953460909)) (node (lf 7181475939) (lf 7305649318299359805448) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 972881985465417790) (lf 3162443) (lf 3162443))) (node (node (lf 11610988677) (lf 1116987273641525292) (lf 11610988677) (lf 11610988677)) (node (lf 12685107373) (lf 1130494775867523092) (lf 12685107373) (lf 12685107373)) (node (lf 8121032805) (lf 7969660049559096819724) (lf 8121032805) (lf 8121032805)) (lf 3359103)) (node (node (lf 14966841503) (lf 1117018059967332404) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 1130496976098770982) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056403) (lf 7231871355800711905300) (lf 2056403) (lf 2056403)) (lf 116557561364532)) (node (node (lf 102816082665643) (lf 8634103149472806371386) (lf 102816082665643) (lf 102816082665643)) (node (lf 9003002017000365523092) (lf 1103509465343000646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 828759099465662500) (lf 3449251) (lf 3449251)) (lf 1026940568519524363))) (node (node (node (lf 872488965) (lf 16643981398) (lf 872488965) (lf 872488965)) (node (lf 1387172460461588500) (lf 1130485978969063432) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 59930162274341) (lf 6494019600652427411464) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490139) (lf 1044953873154637912) (lf 3490139) (lf 3490139))) (node (node (lf 10403094675) (lf 9150611975841031946284) (lf 10403094675) (lf 10403094675)) (node (lf 864796144299262110) (lf 1130496975025029142) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13355938164705535475754) (lf 828752500785184780) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 12483387450)) (node (node (lf 8338730055520019054755) (lf 1116998272918945846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328519692063694858) (lf 138001058709546) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121147495) (lf 972878684514615316) (lf 8121147495) (lf 8121147495)) (lf 1026920779927552054)) (node (node (lf 24741897609229) (lf 125357211287638) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882121) (lf 5460866824533992112136) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 7969885242734605287460) (lf 3227927) (lf 3227927)) (lf 102266124582956))) (node (node (node (lf 11074183301) (lf 94563771777068) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 1103500665089097736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029942616103) (lf 972878683709308936) (lf 61029942616103) (lf 61029942616103)) (lf 3457383)) (node (node (lf 1252030384766599174) (lf 1053944574500094004) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 13624713411) (lf 134702523695130) (lf 13624713411) (lf 13624713411)) (node (lf 7449960527) (lf 7969903243938975268876) (lf 7449960527) (lf 7449960527)) (lf 15436144742)) (node (node (lf 125355869642884) (lf 9150566945342316298294) (lf 125355869642884) (lf 125355869642884)) (node (lf 120959836651660) (lf 1130512369932877872) (lf 120959836651660) (lf 120959836651660)) (node (lf 1693419988130267224) (lf 6493992586751244533782) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1053944574500093963)) (node (node (lf 103915460010125) (lf 136347495612488) (lf 103915460010125) (lf 103915460010125)) (node (lf 1558297154224209946) (lf 7305577260705321746440) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251)) (lf 15301640244))) (node (node (node (lf 9195012228) (lf 8043618180232095678508) (lf 9195012228) (lf 9195012228)) (node (lf 1414164371814629418) (lf 1130507969470382092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805726941351) (lf 8781541966586139164680) (lf 135805726941351) (lf 135805726941351)) (lf 3375481)) (node (node (lf 120409073868947) (lf 116554004594740) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295801989) (lf 134702523777060) (lf 14295801989) (lf 14295801989)) (node (lf 974931) (lf 7305604288900155785236) (lf 974931) (lf 974931)) (lf 954857684640038919)) (node (node (lf 7046750245) (lf 1035930175722291258) (lf 7046750245) (lf 7046750245)) (node (lf 1744981) (lf 1130511271360757822) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 7305649328194964455450) (lf 2007229) (lf 2007229)) (lf 1026937272601968724)) (node (node (lf 7449600047) (lf 8634058127770183745620) (lf 7449600047) (lf 7449600047)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 1044936280029069354) (lf 3391803) (lf 3391803)) (lf 116560715481146)))) (node (node (node (node (lf 1138823) (lf 15704342600) (lf 1138823) (lf 1138823)) (node (lf 3959857203) (lf 8634112179761805312100) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 8560027915313891016712) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 891820490707484740) (lf 3342667) (lf 3342667))) (node (node (lf 1433739) (lf 8486457131592242069548) (lf 1433739) (lf 1433739)) (node (lf 4228341815) (lf 1130507970007253012) (lf 4228341815) (lf 4228341815)) (node (lf 136904835916005) (lf 6051207673089068548108) (lf 136904835916005) (lf 136904835916005)) (lf 3473791)) (node (node (lf 2886000675) (lf 7822257256844736544822) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 1130507971215212582) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 8560036929110215540756) (lf 1728691) (lf 1728691)) (lf 125351036878859)) (node (node (lf 129205167038635) (lf 116561118134344) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106488855) (lf 1103500669518282826) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 855785095276511268) (lf 3211529) (lf 3211529)) (lf 1053962166686400523))) (node (node (node (lf 1409392645) (lf 136354072559706) (lf 1409392645) (lf 1409392645)) (node (lf 65425170161687) (lf 1130494775062216712) (lf 65425170161687) (lf 65425170161687)) (node (lf 107598678076771388835266596) (lf 7453250292487068925960) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408225) (lf 7969885260326791331908) (lf 3408225) (lf 3408225))) (node (node (lf 14161207443) (lf 105565330522164) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389105) (lf 1130507970141470742) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411765419) (lf 8781388846397831544844) (lf 131407411765419) (lf 131407411765419)) (lf 1105992)) (node (node (lf 3557138469) (lf 1035927976699035702) (lf 3557138469) (lf 3557138469)) (node (lf 15772377291) (lf 1103490771766001706) (lf 15772377291) (lf 15772377291)) (node (lf 974935) (lf 8191246162823429537812) (lf 974935) (lf 974935)) (lf 105565599653946)) (node (node (lf 59926403915789) (lf 1026940574693621850) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901705) (lf 828739306377019400) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 8560262117887677497380) (lf 3244315) (lf 3244315)) (lf 11543429164))) (node (node (node (lf 1105927) (lf 1053936877918650412) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651826838) (lf 1130531058946473992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108203214782563847118798918) (lf 7453340364479616499720) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457387)) (node (node (lf 819742003734659206) (lf 119859653066804) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 1130512368456482842) (lf 14161600707) (lf 14161600707)) (node (lf 16040943847) (lf 8560262104693537964044) (lf 16040943847) (lf 16040943847)) (lf 15704342539)) (node (node (lf 88859811120685952352403462) (lf 105565599105082) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 1103509463866605616) (lf 6375989319) (lf 6375989319)) (node (lf 136904835801273) (lf 7231871356900223533078) (lf 136904835801273) (lf 136904835801273)) (lf 12886007880)) (node (node (lf 846771849111306380) (lf 1117012562409111624) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610245066955) (lf 8781316786604770230280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873)) (lf 102266795671606))) (node (node (node (lf 1122438) (lf 954868685662224428) (lf 1122438) (lf 1122438)) (node (lf 105016045559979) (lf 1130514566540247052) (lf 105016045559979) (lf 105016045559979)) (node (lf 8781695141208057757862) (lf 8560289124092278980616) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473785)) (node (node (lf 981886983751221386) (lf 1053958868151468084) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 1103489671851704356) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 8559982885914686996500) (lf 679987) (lf 679987)) (lf 1053936879865249836)) (node (node (lf 3288637449) (lf 8043735281518988918842) (lf 3288637449) (lf 3288637449)) (node (lf 12544308434414017740820) (lf 1103509464806129726) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986733119) (lf 828755800259641370) (lf 7986733119) (lf 7986733119)) (lf 1117009264881107028)) (node (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (node (lf 778327) (lf 6493947543058389352456) (lf 778327) (lf 778327)) (node (lf 3277119) (lf 999900284157935664) (lf 3277119) (lf 3277119)) (lf 126456320278586))))) (node (node (node (node (node (lf 155659) (lf 1572950) (lf 155659) (lf 155659)) (node (lf 16040452263) (lf 1035953265466703958) (lf 16040452263) (lf 16040452263)) (node (lf 14967062686) (lf 8191047997842755108872) (lf 14967062686) (lf 14967062686)) (node (lf 3162439) (lf 8560172052492199690288) (lf 3162439) (lf 3162439))) (node (node (lf 614411) (lf 1053947877464555564) (lf 614411) (lf 614411)) (node (lf 105015911211163) (lf 1130534357749841932) (lf 105015911211163) (lf 105015911211163)) (node (lf 66527500755045) (lf 6272559594774731063308) (lf 66527500755045) (lf 66527500755045)) (lf 3375485)) (node (node (lf 172045) (lf 136347495612468) (lf 172045) (lf 172045)) (node (lf 98531217785703672605851654) (lf 1130514568150859812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007251) (lf 7969732111551181389844) (lf 2007251) (lf 2007251)) (lf 100064886702132)) (node (node (lf 1333122666856742920) (lf 1035930175722405946) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 121510599237829) (lf 1103500669115629636) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 6494001601647080685604) (lf 3195139) (lf 3195139)) (lf 126452897726550))) (node (node (node (lf 1335435) (lf 126458065109076) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 138000118751274) (lf 12282388627) (lf 12282388627)) (node (lf 15772442819) (lf 7231871349203642138632) (lf 15772442819) (lf 15772442819)) (node (lf 3539285) (lf 1071964475802632260) (lf 3539285) (lf 3539285))) (node (node (lf 1204243) (lf 1053936877918928940) (lf 1204243) (lf 1204243)) (node (lf 106115691405471) (lf 1103503964429336596) (lf 106115691405471) (lf 106115691405471)) (node (lf 61030211084387) (lf 6272586616372495335436) (lf 61030211084387) (lf 61030211084387)) (lf 1105972)) (node (node (lf 12013838499) (lf 105565330669622) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 1103500667102363686) (lf 57730333745161) (lf 57730333745161)) (node (lf 958549) (lf 7231916391796985692180) (lf 958549) (lf 958549)) (lf 136348770959412)) (node (node (lf 8633859947400709554314) (lf 136352327729224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151126) (lf 1103503968992739416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 999900283352629284) (lf 3211535) (lf 3211535)) (lf 1117018061242564708))) (node (node (node (lf 9463472261) (lf 136354877866086) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091735) (lf 134702523547656) (lf 105015777091735) (lf 105015777091735)) (node (lf 128108474179749) (lf 7969786148149640167432) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391845) (lf 8191327255104513048646) (lf 3391845) (lf 3391845))) (node (node (lf 5704687637) (lf 1116992771199516724) (lf 5704687637) (lf 5704687637)) (node (lf 106115624272048) (lf 1130531059885998102) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315742821) (lf 828755799320117260) (lf 7315742821) (lf 7315742821)) (lf 704523)) (node (node (lf 125905692565667) (lf 8486457137089800208438) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832722117) (lf 1130531061228175402) (lf 14832722117) (lf 14832722117)) (node (lf 16712130743) (lf 8560289130689348747284) (lf 16712130743) (lf 16712130743)) (lf 981886982408585274)) (node (node (lf 103915728511147) (lf 1117019164310962278) (lf 103915728511147) (lf 103915728511147)) (node (lf 2031833) (lf 8190984947447971807240) (lf 2031833) (lf 2031833)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711)) (lf 12214255668))) (node (node (node (lf 1122439) (lf 8043600165833586163756) (lf 1122439) (lf 1122439)) (node (lf 16644513974) (lf 1130488178260787212) (lf 16644513974) (lf 16644513974)) (node (lf 128108608643239) (lf 7453367386077380771848) (lf 128108608643239) (lf 128108608643239)) (lf 3309935)) (node (node (lf 1269787) (lf 116553870278708) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 1130534358689366042) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040927409) (lf 8559964871516177481748) (lf 16040927409) (lf 16040927409)) (lf 94561490010123)) (node (node (lf 819750800901554310) (lf 1035933479894564922) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 138001998348358) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 8560172038198548529174) (lf 2056427) (lf 2056427)) (lf 136348502523976)) (node (node (lf 4228259887) (lf 981901273039814740) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029675162) (lf 6493929528659879837704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506485) (lf 7969885243834116915238) (lf 3506485) (lf 3506485)) (lf 119858981978166)))) (node (node (node (node (lf 548899) (lf 15705047146) (lf 548899) (lf 548899)) (node (lf 167129056133164) (lf 1117021358502264918) (lf 167129056133164) (lf 167129056133164)) (node (lf 23623090264) (lf 828752500516749320) (lf 23623090264) (lf 23623090264)) (node (lf 3293511) (lf 8191327243009885143088) (lf 3293511) (lf 3293511))) (node (node (lf 1663115) (lf 981879282807144492) (lf 1663115) (lf 1663115)) (node (lf 9224218816401005428890) (lf 1103472078591655956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8121032807) (lf 7231790286609372577804) (lf 8121032807) (lf 8121032807)) (lf 3473789)) (node (node (lf 14966579355) (lf 1117012562409111604) (lf 14966579355) (lf 14966579355)) (node (lf 126457193447558) (lf 1130531060825522212) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023635) (lf 6272640663966070390804) (lf 2023635) (lf 2023635)) (lf 9060286516)) (node (node (lf 90068884478223274941366282) (lf 8634058113476532584506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406084) (lf 1130514570432561222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 8560036937906308562980) (lf 3318163) (lf 3318163)) (lf 136348502523990))) (node (node (node (lf 1597603) (lf 15301640278) (lf 1597603) (lf 1597603)) (node (lf 1387172460461703204) (lf 1103463281693196296) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 59930162520101) (lf 8191102041038283653128) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391835) (lf 1044943977549987910) (lf 3391835) (lf 3391835))) (node (node (lf 3422773267) (lf 8634058105779951190060) (lf 3422773267) (lf 3422773267)) (node (lf 105015911309471) (lf 1130488178931875862) (lf 105015911309471) (lf 105015911309471)) (node (lf 61030076801099) (lf 7453178237092054122508) (lf 61030076801099) (lf 61030076801099)) (lf 12482723847)) (node (node (lf 15235080355) (lf 1026926280371372086) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 1103512761730449446) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 8560081965106489327636) (lf 2007253) (lf 2007253)) (lf 954863185889493046)) (node (node (lf 1417261) (lf 1053958873923010644) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 1130534363252768862) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 7305793448880598712356) (lf 3326223) (lf 3326223)) (lf 1117021359777448042))) (node (node (node (lf 10000375941) (lf 105564659417132) (lf 10000375941) (lf 10000375941)) (node (lf 105015642841255) (lf 1130511267736879112) (lf 105015642841255) (lf 105015642841255)) (node (lf 1099005867796758692) (lf 882806691161735176) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359079) (lf 8560289168072744091736) (lf 3359079) (lf 3359079))) (node (node (lf 116558232961156) (lf 102260353220660) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033730115) (lf 765696606900404250) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 855785093665898508) (lf 1957999) (lf 1957999)) (lf 14630871130)) (node (node (lf 1026915284114751620) (lf 8412697182392592056374) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613965) (lf 1103489672657010736) (lf 1613965) (lf 1613965)) (node (lf 13872496543863466164312) (lf 7231817313704694988822) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1026922978950807610)) (node (node (lf 103915460059277) (lf 1117009263874179144) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033349713947) (lf 6493920521460625080328) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179)) (lf 14227767348))) (node (node (node (lf 1122313) (lf 864793394579718188) (lf 1122313) (lf 1122313)) (node (lf 34638576115739) (lf 1130500272888872972) (lf 34638576115739) (lf 34638576115739)) (node (lf 128108608413863) (lf 7969885227341442498568) (lf 128108608413863) (lf 128108608413863)) (lf 3424627)) (node (node (lf 10404369013426299748362) (lf 126450682888244) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15369543875) (lf 1130496975964553252) (lf 15369543875) (lf 15369543875)) (node (lf 958563) (lf 6493947549655459119124) (lf 958563) (lf 958563)) (lf 837764098019508268)) (node (node (lf 8486322024707295297670) (lf 102260353335354) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916691) (lf 134705745166440) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 6272631660065350516762) (lf 2056413) (lf 2056413)) (lf 116557561380948)) (node (node (lf 7449468971) (lf 1117009263874195540) (lf 7449468971) (lf 7449468971)) (node (lf 14832853205) (lf 7305586267904576503816) (lf 14832853205) (lf 14832853205)) (node (lf 3424567) (lf 8191327237512327004198) (lf 3424567) (lf 3424567)) (lf 136351656640566)))) (node (node (node (node (lf 1204357) (lf 14630469704) (lf 1204357) (lf 1204357)) (node (lf 105564995961004) (lf 8634112174264247173210) (lf 105564995961004) (lf 105564995961004)) (node (lf 7181492323) (lf 7453223270889304653832) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 999903583229689918) (lf 3195211) (lf 3195211))) (node (node (lf 94567463469188) (lf 954857684774584364) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953559213) (lf 1130500273425743892) (lf 12953559213) (lf 12953559213)) (node (lf 7047258185) (lf 8191020978444014092300) (lf 7047258185) (lf 7047258185)) (lf 3383707)) (node (node (lf 999903581552459926) (lf 1117019159478976564) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259987013) (lf 1130500274633703462) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056371) (lf 7305658332095684329492) (lf 2056371) (lf 2056371)) (lf 9060401204)) (node (node (lf 129204361732267) (lf 9150611983537613340730) (lf 129204361732267) (lf 129204361732267)) (node (lf 9003002018649834291348) (lf 1130531063107223622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567)) (lf 1026940571136852058))) (node (node (node (lf 1409359877) (lf 125358956118106) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 1130488177992351752) (lf 1499191) (lf 1499191)) (node (lf 107598678076773038304280644) (lf 828755799051681800) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539291) (lf 1071975470918910040) (lf 3539291) (lf 3539291))) (node (node (lf 12013707411) (lf 9150620983040286703660) (lf 12013707411) (lf 12013707411)) (node (lf 864796144030826654) (lf 1130500273559961622) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13355938164705535279146) (lf 7969732107153134878732) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1572999)) (node (node (lf 1351717) (lf 954863182198407222) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1130507971483648042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 7305793440084505690132) (lf 8121147479) (lf 8121147479)) (lf 1035927979182309430)) (node (node (lf 59926403964965) (lf 126456722931798) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973385289) (lf 5534653800828964536328) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 8191246171619522560036) (lf 3277079) (lf 3277079)) (lf 12886310956))) (node (node (node (lf 13221666949) (lf 981879282806980652) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 1130522262853320712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903)) (lf 3359083)) (node (node (lf 1252047976952643590) (lf 12885491764) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 14161584323) (lf 138001058578458) (lf 14161584323) (lf 14161584323)) (node (lf 7449960495) (lf 8560199054298754662412) (lf 7449960495) (lf 7449960495)) (lf 15435874315)) (node (node (lf 1368103) (lf 8486529194683838267446) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1130514568956166192) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456473) (lf 828752501456273430) (lf 136905775456473) (lf 136905775456473)) (lf 1053944576715079738)) (node (node (lf 846773498580123812) (lf 1026940568519524424) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1558295504352788506) (lf 7453151213295266594824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391789) (lf 972878685722574886) (lf 3391789) (lf 3391789)) (lf 15435874356))) (node (node (node (lf 9195012228) (lf 8412553061706957799468) (lf 9195012228) (lf 9195012228)) (node (lf 1414164371814629402) (lf 1130511268005314572) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143297191) (lf 8191327221019652587528) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 837756402512576650) (lf 981901273039798324) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369543813) (lf 138001058660388) (lf 15369543813) (lf 15369543813)) (node (lf 974899) (lf 7453178241490100633620) (lf 974899) (lf 974899)) (lf 954857688331354156)) (node (node (lf 3288653833) (lf 1053944574500208698) (lf 3288653833) (lf 3288653833)) (node (lf 48933972254741) (lf 1130512370872401982) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 8560027925209495666714) (lf 1810621) (lf 1810621)) (lf 1053958870097805396)) (node (node (lf 11879702699) (lf 9150566961834990714964) (lf 11879702699) (lf 11879702699)) (node (lf 6376087639) (lf 6051225685288554807304) (lf 6376087639) (lf 6376087639)) (node (lf 3440955) (lf 855785096081817648) (lf 3440955) (lf 3440955)) (lf 12482953274)))) (node (node (node (node (lf 1204359) (lf 16643981384) (lf 1204359) (lf 1204359)) (node (lf 3557187619) (lf 9150621013826612281444) (lf 3557187619) (lf 3557187619)) (node (lf 15369789603) (lf 6272640657369000624136) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 909834889216999492) (lf 3375445) (lf 3375445))) (node (node (lf 1302663) (lf 8634031084182186917932) (lf 1302663) (lf 1302663)) (node (lf 4228341807) (lf 1103489670777962516) (lf 4228341807) (lf 4228341807)) (node (lf 16712016103) (lf 7231799293808627335180) (lf 16712016103) (lf 16712016103)) (lf 3506559)) (node (node (lf 3422871587) (lf 8043618185729653817398) (lf 3422871587) (lf 3422871587)) (node (lf 57729259986953) (lf 1130511269750145062) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224480056518695862450) (lf 8781397857995132813332) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 128651921014836)) (node (node (lf 102816082649251) (lf 12885606472) (lf 102816082649251) (lf 102816082649251)) (node (lf 47834326425623) (lf 1130525565817438282) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 882806693040783396) (lf 3260681) (lf 3260681)) (lf 1053962168901124186))) (node (node (node (lf 2483134469) (lf 126459138850916) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578662) (lf 1103475376321282056) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 107598678076773038304034852) (lf 8191120055436793167880) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440993) (lf 8560181070686570725444) (lf 3440993) (lf 3440993))) (node (node (lf 12013756563) (lf 100060390408244) (lf 12013756563) (lf 12013756563)) (node (lf 106115557171377) (lf 1103489670912180246) (lf 106115557171377) (lf 106115557171377)) (node (lf 1126030764498763978) (lf 828753600296828940) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1138760)) (node (node (lf 6778363941) (lf 1053942375476953142) (lf 6778363941) (lf 6778363941)) (node (lf 1053962173196812426) (lf 1130512369530224682) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974903) (lf 8560181044298291658772) (lf 974903) (lf 974903)) (lf 102263910105146)) (node (node (lf 11068532859376786292772) (lf 1053962172457893978) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16644776148) (lf 7010393326728413020168) (lf 16644776148) (lf 16644776148)) (node (lf 3375389) (lf 8781623046772594769956) (lf 3375389) (lf 3375389)) (lf 119858310889516))) (node (node (node (lf 73735) (lf 1116987273641361452) (lf 73735) (lf 73735)) (node (lf 9076653868811560468630) (lf 1130534357481406472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563847118798886) (lf 7969849198544423469064) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506539)) (node (node (lf 86871553228934) (lf 125357211287604) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 1130514567479771162) (lf 15235342531) (lf 15235342531)) (node (lf 16040943791) (lf 8560289126291302236172) (lf 16040943791) (lf 16040943791)) (lf 15704612970)) (node (node (lf 100617059360931) (lf 954868686601748538) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 1130531061630828592) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521933528) (lf 8191102048734865047574) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 125357211607140)) (node (node (lf 846773498580074636) (lf 1035953265466703944) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610245066907) (lf 5682272789415183171592) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 7305793449980110340134) (lf 3375413) (lf 3375413)) (lf 12886392886))) (node (node (node (lf 1138699) (lf 105564659695660) (lf 1138699) (lf 1138699)) (node (lf 105016045559963) (lf 1103500665357533196) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076843046387410583718) (lf 5534689831825006821388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506553)) (node (node (lf 8043618172539877081226) (lf 1117009263874179124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 47833655337027) (lf 1130511269615927332) (lf 47833655337027) (lf 47833655337027)) (node (lf 13651122103079349665842) (lf 8781343814799604269076) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1053936877918584843)) (node (node (lf 7046832165) (lf 8412670162993851039802) (lf 7046832165) (lf 7046832165)) (node (lf 12544308436063486509076) (lf 1130531062570352702) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7449862207) (lf 882806692369694746) (lf 7449862207) (lf 7449862207)) (lf 1117009263874179083)) (node (node (lf 11745452199) (lf 9150639019429028773972) (lf 11745452199) (lf 11745452199)) (node (lf 778319) (lf 828747002958528520) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1044936280431722544) (lf 3350935) (lf 3350935)) (lf 128655343566906))))) (node (node (node (node (node (lf 548875) (lf 14631305306) (lf 548875) (lf 548875)) (node (lf 16040583343) (lf 1053967664244621398) (lf 16040583343) (lf 16040583343)) (node (lf 1826974) (lf 6125057697579801018376) (lf 1826974) (lf 1826974)) (node (lf 3211591) (lf 7969885249331675054128) (lf 3211591) (lf 3211591))) (node (node (lf 1155211) (lf 1116998272247857196) (lf 1155211) (lf 1155211)) (node (lf 9224227824150620029098) (lf 1103464382010146836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731273498697) (lf 6493920523659648335884) (lf 57731273498697) (lf 57731273498697)) (lf 3391869)) (node (node (lf 156132396138508) (lf 1026940568519524404) (lf 156132396138508) (lf 156132396138508)) (node (lf 98531217821735768226848774) (lf 1103503965503078436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007219) (lf 8191093040436098662420) (lf 2007219) (lf 2007219)) (lf 102258474123275)) (node (node (lf 1400875) (lf 1053944574500323386) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 1130525565414785092) (lf 121510599237781) (lf 121510599237781)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847)) (lf 128651921014870))) (node (node (node (lf 1597579) (lf 128657088397396) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 138001460928574) (lf 12550824099) (lf 12550824099)) (node (lf 15772442787) (lf 7305658325498614562824) (lf 15772442787) (lf 15772442787)) (node (lf 3359063) (lf 909835988728627270) (lf 3359063) (lf 3359063))) (node (node (lf 1543675923) (lf 1116987273641639980) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372719) (lf 1130525562193559572) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030211084363) (lf 828747003226963980) (lf 61030211084363) (lf 61030211084363)) (lf 1138740)) (node (node (lf 15235063971) (lf 954868686333313078) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098123534404) (lf 1130525563401519142) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 958517) (lf 7305703368091958116372) (lf 958517) (lf 958517)) (lf 837769595577647158)) (node (node (lf 8633913991695816810634) (lf 981901279884951636) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1777753) (lf 1103509466550960216) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1044936279626416164) (lf 3244303) (lf 3244303)) (lf 1053968765970890854))) (node (node (node (lf 10000343173) (lf 136355146301546) (lf 10000343173) (lf 10000343173)) (node (lf 135802505339063) (lf 138001058430984) (lf 135802505339063) (lf 135802505339063)) (node (lf 1099005867797004484) (lf 8191147077034557440008) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424613) (lf 8560262136579375169606) (lf 3424613) (lf 3424613))) (node (node (lf 10000416900) (lf 105565598990388) (lf 10000416900) (lf 10000416900)) (node (lf 106115490054320) (lf 1130534358420930582) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315742765) (lf 7453250294686092181516) (lf 7315742765) (lf 7315742765)) (lf 1138774)) (node (node (lf 125905692565637) (lf 8634031089679745056822) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713357) (lf 1130534359763107882) (lf 13624713357) (lf 13624713357)) (node (lf 16577781943) (lf 8781695095570539806740) (lf 16577781943) (lf 16577781943)) (lf 981886979388424203)) (node (node (lf 97318390292621) (lf 1117021363334217834) (lf 97318390292621) (lf 97318390292621)) (node (lf 16644776148) (lf 5534689829625983565832) (lf 16644776148) (lf 16644776148)) (node (lf 3309863) (lf 7305703377987562766374) (lf 3309863) (lf 3309863)) (lf 12482723892))) (node (node (node (lf 1237127) (lf 8412535047308448284716) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 1130493675819008012) (lf 136352328261814) (lf 136352328261814)) (node (lf 131407277777095) (lf 7969876220142187741192) (lf 131407277777095) (lf 131407277777095)) (lf 3482023)) (node (node (lf 3959644179) (lf 5771952180) (lf 3959644179) (lf 3959644179)) (node (lf 11953868501719538221060) (lf 1103473179177041956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958065) (lf 6051225691885624573972) (lf 1958065) (lf 1958065)) (lf 94567328546860)) (node (node (lf 1035923583015338118) (lf 1053947878404079674) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 138002266783818) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 8191327228716233981974) (lf 2056411) (lf 2056411)) (lf 136347495497739)) (node (node (lf 7449485359) (lf 1026937269984608340) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029609626) (lf 828744803935240200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522869) (lf 8191246172719034187814) (lf 3522869) (lf 3522869)) (lf 125356540198966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644571256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 8486529214475047567450) (lf 11879702701) (lf 11879702701)) (node (lf 1859683) (lf 7010501413119470108680) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 891817192172601406) (lf 3342663) (lf 3342663))) (node (node (lf 1155085) (lf 1026915279751938092) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 1130493676355878932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274569) (lf 7305577262904345001996) (lf 7047274569) (lf 7047274569)) (lf 3506557)) (node (node (lf 12819095703) (lf 1035953265466703924) (lf 12819095703) (lf 12819095703)) (node (lf 15436669062) (lf 1103512761596231716) (lf 15436669062) (lf 15436669062)) (node (lf 2023603) (lf 6494001592850987663380) (lf 2023603) (lf 2023603)) (lf 116557292929076)) (node (node (lf 90068884532267570048622602) (lf 9150566947541339553850) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406036) (lf 1103500669249847366) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935)) (lf 136347495612427))) (node (node (node (lf 7158066364012550996100) (lf 15435874390) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460461703188) (lf 1130484879457419272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 59930430971941) (lf 8560036922513145774088) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440987) (lf 1071965575314260038) (lf 3440987) (lf 3440987))) (node (node (lf 5570256915) (lf 9150566939844758159404) (lf 5570256915) (lf 5570256915)) (node (lf 864796144299327662) (lf 1130493676490096662) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61030076604459) (lf 7969687071156861091852) (lf 61030076604459) (lf 61030076604459)) (lf 12483354682)) (node (node (lf 12013887651) (lf 1035933479626129462) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 1130534359494672422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 8781442893991406600212) (lf 2023543) (lf 2023543)) (lf 100064886964278)) (node (node (lf 26941055131685) (lf 1117009268706312276) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973401673) (lf 1103512766159634536) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 7969876235535350530084) (lf 3162391) (lf 3162391)) (lf 11543150636))) (node (node (node (lf 11074117765) (lf 94562832252972) (lf 11074117765) (lf 11074117765)) (node (lf 105015642742935) (lf 1130512367248523272) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455)) (lf 3408231)) (node (node (lf 14228299908) (lf 981886979388424244) (lf 14228299908) (lf 14228299908)) (node (lf 5033746499) (lf 1130496975293464602) (lf 5033746499) (lf 5033746499)) (node (lf 7449960551) (lf 1071957875780075532) (lf 7449960551) (lf 7449960551)) (lf 15301927012)) (node (node (lf 125355399856260) (lf 8486484158687564480566) (lf 125355399856260) (lf 125355399856260)) (node (lf 1810573) (lf 1130511270421233712) (lf 1810573) (lf 1810573)) (node (lf 1693419988264583272) (lf 8559982887014198624278) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1035930177937129530)) (node (node (lf 103915728511141) (lf 119852807929928) (lf 103915728511141) (lf 103915728511141)) (node (lf 1558297154224275530) (lf 828743704423596040) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331)) (lf 704564))) (node (node (node (lf 4899020805) (lf 837764093523214380) (lf 4899020805) (lf 4899020805)) (node (lf 34638576050203) (lf 134702523580428) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143526567) (lf 8191246156226359771144) (lf 131407143526567) (lf 131407143526567)) (lf 3506547)) (node (node (lf 102815008776339) (lf 128649974579252) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377182403) (lf 1103478676735262756) (lf 125908377182403) (lf 125908377182403)) (node (lf 958547) (lf 828747003763834900) (lf 958547) (lf 958547)) (lf 105564659351559)) (node (node (lf 3288653861) (lf 981886979388538938) (lf 3288653861) (lf 3288653861)) (node (lf 14698569923) (lf 138004280049768) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 6493992588950267789338) (lf 2056381) (lf 2056381)) (lf 1026937272333533268)) (node (node (lf 4228243495) (lf 8412697198885266473044) (lf 4228243495) (lf 4228243495)) (node (lf 1810651) (lf 7453160220494521352200) (lf 1810651) (lf 1810651)) (node (lf 3522871) (lf 8560262118987189125158) (lf 3522871) (lf 3522871)) (lf 12886425658)))) (node (node (node (node (lf 1335429) (lf 15301640264) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 9150621008329054142554) (lf 1466419) (lf 1466419)) (node (lf 15504023779) (lf 7969732104954111623176) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 1044939579503476798) (lf 3244363) (lf 3244363))) (node (node (lf 1216014783430606854) (lf 8043735273822407524396) (lf 1216014783430606854) (lf 1216014783430606854)) (node (lf 105565801365676) (lf 134702523645972) (lf 105565801365676) (lf 105565801365676)) (node (lf 8121032777) (lf 8559955859918876213260) (lf 8121032777) (lf 8121032777)) (lf 3408255)) (node (node (lf 1335331) (lf 864793395250806838) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 134702523793446) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 7453232284685629177876) (lf 1859795) (lf 1859795)) (lf 119852807651339)) (node (node (lf 102815948431523) (lf 8634112156672061128762) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232775721031) (lf 1103512763877933126) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 7969786163542802956324) (lf 3383707) (lf 3383707)) (lf 1035947770123173978))) (node (node (node (lf 2483101701) (lf 126458467762266) (lf 2483101701) (lf 2483101701)) (node (lf 34638307680279) (lf 1103472077786349576) (lf 34638307680279) (lf 34638307680279)) (node (lf 107598678076773038304280612) (lf 7010528434717234380808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3318163) (lf 1071978769453793374) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 9150638997438796218412) (lf 14161191059) (lf 14161191059)) (node (lf 860289795624386718) (lf 134702523662358) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13355929156955920744490) (lf 8191093036038052151308) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1572875)) (node (node (lf 3557072931) (lf 981884780365283382) (lf 3557072931) (lf 3557072931)) (node (lf 14698504387) (lf 1103489672254357546) (lf 14698504387) (lf 14698504387)) (node (lf 8121147447) (lf 8191237155624174780436) (lf 8121147447) (lf 8121147447)) (lf 1053942377691824182)) (node (node (lf 26941055082509) (lf 128655746220118) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120901717) (lf 5682227753418909384712) (lf 8120901717) (lf 8120901717)) (node (lf 3326231) (lf 8560181053094384680996) (lf 3326231) (lf 3326231)) (lf 11543314476))) (node (node (node (lf 13221798021) (lf 1026915279751774252) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 1130525561388253192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 56631493189671) (lf 1044936277747367944) (lf 56631493189671) (lf 56631493189671)) (lf 3391851)) (node (node (lf 1252047979033059334) (lf 116561118134324) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 15235326147) (lf 1130507970409906202) (lf 15235326147) (lf 15235326147)) (node (lf 7449927759) (lf 8781559983183671934988) (lf 7449927759) (lf 7449927759)) (lf 15436177510)) (node (node (lf 3691372583) (lf 8634103147273783115830) (lf 3691372583) (lf 3691372583)) (node (lf 6375989323) (lf 1103500667773452336) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 6494001593950499291158) (lf 136905775456441) (lf 136905775456441)) (lf 1116994970222805003)) (node (node (lf 792728653582860428) (lf 1035947767908483144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765570287405265141786) (lf 7969660047360073564168) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457325) (lf 999900283486847014) (lf 3457325) (lf 3457325)) (lf 15704342580))) (node (node (node (lf 9195012228) (lf 8633913990591875072044) (lf 9195012228) (lf 9195012228)) (node (lf 1414164371814563866) (lf 1103490769752735756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076870068535266394310) (lf 8560262102494514708488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424633)) (node (node (lf 981871590588432522) (lf 1026937269984591924) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 1103486373316771876) (lf 125908377182341) (lf 125908377182341)) (node (lf 811091) (lf 7969687075554907602964) (lf 811091) (lf 811091)) (lf 94563771711499)) (node (node (lf 7046832167) (lf 1116994970222919738) (lf 7046832167) (lf 7046832167)) (node (lf 12544308436063486623812) (lf 1130514569895690302) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 137455329837244) (lf 828753601236353050) (lf 137455329837244) (lf 137455329837244)) (lf 1053958868151468043)) (node (node (lf 11879702695) (lf 8486529211176512684116) (lf 11879702695) (lf 11879702695)) (node (lf 778331) (lf 6125012661583527231496) (lf 778331) (lf 778331)) (node (lf 3506491) (lf 891813893100847152) (lf 3506491) (lf 3506491)) (lf 119859250413626)))) (node (node (node (node (lf 1335431) (lf 14227783764) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 9150639028225121796196) (lf 3959873587) (lf 3959873587)) (node (lf 15772475619) (lf 6494001586253917896712) (lf 15772475619) (lf 15772475619)) (node (lf 3391829) (lf 972885284000301124) (lf 3391829) (lf 3391829))) (node (node (lf 1433735) (lf 9150539918246993887276) (lf 1433735) (lf 1433735)) (node (lf 1432179320012849198) (lf 1103490770289606676) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 16712016101) (lf 8559964867118130970636) (lf 16712016101) (lf 16712016101)) (lf 3539327)) (node (node (lf 6644097059) (lf 8412553067204515938358) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745221) (lf 1103490771497566246) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007157) (lf 6494019607249497178132) (lf 2007157) (lf 2007157)) (lf 128652189450292)) (node (node (lf 129205167055019) (lf 125357211287624) (lf 129205167055019) (lf 129205167055019)) (node (lf 52232641372183) (lf 1103509465611436106) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 891813892295540772) (lf 3178765) (lf 3178765)) (lf 1117012563684425818))) (node (node (node (lf 4630618117) (lf 128658162139236) (lf 4630618117) (lf 4630618117)) (node (lf 11437512780695877238806) (lf 1130496974085505032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 128108474425541) (lf 828759097586614280) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490145) (lf 8560262135479863541828) (lf 3490145) (lf 3490145))) (node (node (lf 14161240211) (lf 954863182198259764) (lf 14161240211) (lf 14161240211)) (node (lf 869299194305118384) (lf 1130512368188047382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1126030764498763946) (lf 7231871351402665394188) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 14227767307)) (node (node (lf 6778429477) (lf 1116992771199664182) (lf 6778429477) (lf 6778429477)) (node (lf 1663173) (lf 1130514568553513002) (lf 1663173) (lf 1663173)) (node (lf 7986798679) (lf 8560199058696801173524) (lf 7986798679) (lf 7986798679)) (lf 954865381221548043)) (node (node (lf 11068532857727317475340) (lf 1035953271506518116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1777876) (lf 7305541231908302716936) (lf 1777876) (lf 1777876)) (node (lf 3391773) (lf 8560289139485441769508) (lf 3391773) (lf 3391773)) (lf 125355869110316))) (node (node (node (lf 188423) (lf 6863008545114027376684) (lf 188423) (lf 188423)) (node (lf 136902151184567) (lf 1103463281961631756) (lf 136902151184567) (lf 136902151184567)) (node (lf 108203214755541699262988326) (lf 8191210127429340741640) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195245)) (node (node (lf 100065692762246) (lf 126456722931764) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161633475) (lf 999883787524096026) (lf 14161633475) (lf 14161633475)) (node (lf 16040911023) (lf 5682272796012252938260) (lf 16040911023) (lf 16040911023)) (lf 16644104312)) (node (node (lf 127005338427555) (lf 105565599219770) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449862223) (lf 1130534360165761072) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521933496) (lf 7231916392896497319958) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 126456723234918)) (node (node (lf 1433647) (lf 1117018059967332424) (lf 1433647) (lf 1433647)) (node (lf 122610245001371) (lf 6051207670890045292552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 7969876236634862157862) (lf 3391797) (lf 3391797)) (lf 12214403126))) (node (node (node (lf 106507) (lf 981890283426496556) (lf 106507) (lf 106507)) (node (lf 103916399648939) (lf 1130525561656688652) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076870068535266164902) (lf 5682263784414951669772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539321)) (node (node (lf 221205) (lf 119852807929908) (lf 221205) (lf 221205)) (node (lf 47834058006599) (lf 1103490771363348516) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023669) (lf 828752501322055700) (lf 2023669) (lf 2023669)) (lf 1116987274648551468)) (node (node (lf 7046733833) (lf 8634031091878768312378) (lf 7046733833) (lf 7046733833)) (node (lf 121510599237843) (lf 1130534361105285182) (lf 121510599237843) (lf 121510599237843)) (node (lf 210014640652382) (lf 891813891624452122) (lf 210014640652382) (lf 210014640652382)) (lf 1117009265149542484)) (node (node (lf 12819226795) (lf 1026940568519524438) (lf 12819226795) (lf 12819226795)) (node (lf 6376087639) (lf 7010456377123196321800) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 1071957878195994672) (lf 3547567) (lf 3547567)) (lf 136351925076026))))))
set_option maxRecDepth 524288 in
private def p28297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c78c8f171e2a06bc0d88a669e2f017c78b8b049e3329ac778c101159d2dc608780991dde3bc455945eb840601a45b881211e32080c03c856f0ad23cac089810f02160b1c15782350bd53cbe79880969e5b3cb404b45eb810e17ac7978b489e6316cc33885a69e5f3c9c78ecab900be079c56a8f1d01563cb62d48e8301a52dbe5b78a469e57080c043806901452dbe0c08b6e9e53025c2d5820d0bb716342ed4f278102020c5674f258242013c0a44b718406021c0348b7101453c8e26788589e17021c76e45af8d0216ba5b8cb710ade080c04385eb03aa01a40858f2302ca090c7758f0a9e472b24547c08701fe02540268a8e9e4301a40394ee3812e3b8c2cc4f1f873e036278ecab916d6017c1af80969e37080c0348f198486059278bc17b035e3c540398a509e2b07b40418359095e3c4e0c685cd0b0e3c462d280969e172d240bd8a469de300a477d802d0ace1594089810f067a2ad45578aad15822b0c0d784af079622b257ecafd14720c5c5804b71802e15bc10180870bd6075404a45eb8ad2159478840798ade15a42b280791de2021c2f58f0b04062dc40ea8f11825206aa5b8cf0b1e1e2dc2021c11901060d341a18b8b1746010c166800e9e1f15a415d8243055d3c2e2f58b111de22cbc0b88a5d1da7011473b45eb9de201e40e88b5f009e17ac59781751da517ae0348203024217ac0b24ef1950a3bc40858f0a9de301e478481f90ad23bc41594f0d8d0616e2785c10115c93c262b785690aca07640ee808b03fe3c12783c1dd1e0b048c0d546058d021812781c6830b4901e603c8b709dbf3b7c080808715093c062b78569055e0adc0fc82c69df31454284806700d2096476640799df201e45af82bb042901e67778b4700f206bc58881b1150a3bfe0278efd810e025277dc10b1d953be603c8eef168e026c0fc8b5f035e06c45888a851def013c04a4ef58b6a198c2e24ee18b5e1a042cc40799dee2dc415d8b5f1dc201e42b4814b162205bc5978ef504860ada77bcee10ad20acc77ac079040607e45978b5f02de052c5884ef38d2a19a2778c2bb16e13bbe2b485651dd3022c7744eed811a0cf2770c09902163b82775c04500e5195e34486569dcb15a42b38ee49dd307fc0d3414b8296005c0a94ee78ad2159c158c08901f101e61588ecd00f13b9605c80fc9dc71a042d14ee195ca3b7e07f810115562a1476ec04d01293b6e2b3856506b60d5c76ccb991d222e8a766c569013a027c15b40799d9a080c0fc8b2f00f22d7a76bc48309d501e60ba807914b93b361588569055e01e452e8b7105762d7c0ba817b165e22d658886ff824205922c9c17516bd0ac61588a5d00ca01e2158c5930a1214041588bb10abe090c0bc8b2e8b2f0e2406542b18b260ac42ad8b708b27165c76c8565116e0a6437f8a5d093222d420a85391d9a19442c986990b013b362418ecd08b91bfe37f80799dae01e276cc48305620e9c14c8ba89daf144428080490096112a766c17509d22d7a5d4c5310b0239942a6459785620e9c2b385110a020a6422484471d9a2ea444685310b021a4c2cb86391dab0fdc2064ba980ae3b4c5d885110a120c745cc8ba91cf13b362888bb10a12224c24788b5175317ac23c42b18a2214242808ba905623b3422484470aba2ec402b8893064a3b4e73b8a5c9d9b0ac42b2849f1d9a22da768c019005a0522766c48305622ea44498499116a14e420a8ecd0d32164c328845b06360c4c52e8b8b1d9f012c73b4ecd85321602342c6930b2e0e66342856a85630ac41cc4ecb8ad2159c734c08901f90e662f58ba90a22142414c8ac71cd22ec423c85671d960e645d6811308113b2e24688a29cd328a424185ef8a6239a22f5c24316e10ac61228b70855f0ac405082ae8b2b16542f7459184ea17c42f985970b22177433985eb045a153c0b9823c9d673acc2f84ec9825604b428e4ec78a66122c2a64ec58a62160a761c6751d831a242ef4ebf8a7e0c041d14ebd8a8a14a412f85609d5714a47554ebb824e00ba75cc113080d3ade29e85828bd31a542f44eb5881a187c344863a9d671a542ee4e7f845e17862b58e7f0bc1154629085509d630fbc2bb4e49875e0c04724466d8cda13f2310c6790c413abe31986410bed3ab630e862b8d2a18aa755c49d0ab93aa61d1861d0c4f1a543134ea78cf21782752c21101453a8e014802b08513a86098820103493a7e0fe81a49d3b153474dc40d0cee19e431e4e998a56111a74bc52507560d8c1bb4e9585123a2c045812303fe0692749c1230392068a748c08d05b20cf2747c0b1018d3a360638029029d0a362b4829305193a2e2b4828c9d1304442014e87852a15da742c60b1d07198c2da446b861a118e231846b0a393a062b586471cff19e43454127824a049c28e4e7d80d60c2a69dc08d0aca0cf2671cd4119c60e6c69d45638a52158a73dca510796295a73cc06b05a20c3273bc06500e939d62b5862b1ce71a543424e718402069a737c129034539b6290854f086e19d4322c6890c8906f60de856b0bae199c3464e6b8a361434084810b04ad39a62a78e678b0239963398e638d2a1a4a730c0bf01ed397e29084970776154a72ec5210a6e154272dc36b06da00ba72cc12903fa05b272bc3f51cab0d9c1e74e5387620eec4ce4e5193720ebc4d2454d8a421532727c301064d) (ReplayFast.packedGroup 6 0x28847c4c55b0789288636d8ad102f62b240c08ae3026e2a2c0298175159604840a784450ada1404289838d019d1b6e09b8a8b1eb228d436d8f890db604dc5458a2101f2145428485650ad23eb412b825d04be1ff442387d7043608bc2f385ff0cfe0c340bf8ac900a604847d9c21302913eb609b8a8b01623ecc56581711f593ece07c824915a93ec603582d106153ebe2748ae29f5b2b247d4c053018d3d6e56481d183a20852421c08703a23bda09bc1370db715944064137826e161c51a45df825207f40d5413781f22b5412f80c3144215942b487fd0db61f5c42381370d1219d4186848d030205fc0bc884315a22b24565816104263ea40a441378436017451080f9046a177c2f9822d04ea09e409b813b02e20a740c68acb0b9e09243388aad0b663d6a7d5cacb02ea2b427d4c0c30ada14042b2851300ae0e4c7d3c7d71f4b03144134fa383ee05927d0c54f1f3f15ac33a86890d0d172e33385ca9e6701cc513c01501f51fae0448f3281f3289c3f580f89f373d6451a47eb8aca0a6c3f54f99813a3caa780c0670162037a759c1f70dfd03e607c8a278aca15a43fe45918ad20aec15740f98aca03e43f5430d8a62153a07cc5650ad2087c2c8813501f20abc5138eb311c103e607c8b631e02042c56a40f98ad23e6c15d8f99056e026c10380f9061a2b427cccf9b0216044c7cc8ae09f372b5c773810d1f322de234fc0db162918b634b85f18d1218b22c8c53d043e16447cf852704ea17c42fa85f90d2a19e42ff85dd0bda1a7c116823d027e05647d08f9b0b053e8675b85010a223e8c7d085670aca28541ff8a0a9f47159c2b28a1107fe281a7d0c49b08913e7e7d08eb71f3e1a5a7d0c5670aca242c7cec3ff1205164629e85210b223e742a786751f3f1a242f98f1e9f3b140428885650906124c22489108b23148410f859081f3159c2b4810b01f13e6e2b2856714320ffc5064f998ace159441c83ff10613e5e26684ea8cef19e433b4f958b56025a7c9cee515a9187e344861e9f23149c10d822e9f1f0cf45bb4f8d83562cd27c3c5650ad23e1a7c5c56511093e1e7c389669f130aec56a4f87853615944984f858a760fec2c14f83843608b27c0cb7706b22dfa7bcc0890aca15a47bc4f7f82160ada7bcc1a9034e00a40508eca9dcb04247724f758112159c2b48f33816603ea78fc21f053609d2349c6950d263b1243fcacf095e2b720a9c20b10fe17ac0a98f1e90ff054c43f8f1f963205bc0ba8af51e6a291a73dce7b146921fe103887f02a63be42b284e108d22dbc0518efb802639da43fc153041615bc08982c70ace21fc43e83ff16d53b3602f8b41167a3ccc78f415382a63bec76682431ef22b2a766c1530416036c77d82071efa3bbc79385670aca15a476682b7022613847ba8ab116262c9c02f81e11e523da61ad83571ed13dd60b28469002e048473b8f7514b605ec5864f7d8ad2043c12282b69df7082c06d82070ad2042c77d82b7005200541218e77147605240bd8ae89eeb05f40c08a3b147204840a44edd81323b72532cf7514c203fc5324f75820a04045454f618a4e3dd20a9c1531cee005477d816f0ad21ecc2b387bd009203ac564415382a605d47b6804f00a628ac0828a2e82a73d84103817502ee3db452d815309323dee2b284e09ef3159c2b487bd01d61eca7bbc01500e53dd610d8eb29ec3082c1864f5b81a602ac0538a8a89af01842d485c5012e135c0ad458d9ec23d6c535430d861a161e032807a861b01e406d8175061a0d641ae858a861b01e406d817500c2079c7ba8a3f0106025c2d285ab0b0e163430a86651eee06c41868a2a9eef018403c81e701063ca2186c08303ce0d0c52884af09b2113c22c8a4f00d60c3416483309eeb15a42b2808b03fe069c78481cb1ed93dce08980a29ee3159c2b28b3f1d222cf27b7c11b08b2056a7b6c16f02ea28e27b0c1b703622bb2549c06701c1162e2b3856514a23a4452740db8bd6162c033810f048a036c7728acb016203fc549458b8bd6162c79ec5690aca01f4040808315962c4c0858f3c8b1717ac558805f00f23dac0f380970b4e162c2d98f6100be159c06a840107f62c9a7b5c5670aca0d641ae8f6996463a445904f6780be025c79880d89ec302940558f609d6708b475982749ecb1a542f84f6388a611645ca4f619df62b2a7afc5670aca3a441a18a789ebb149c1168ec30a9d3d6e0d78a669eb3011c73b4f57964611645c645a18d0616827aac5670aca2b2c56e84591d222b6a739c4fd0ad639cc33446858d0a160a779c43709fa3bcc3214f538d0617327a8c5a30d02167a7a7c087008a02527a6c35906ba2e322c7c60f012e163c2d64f4b8b163d262d380969e8f19c4304460d8b8e18dc3064f4580c2018c5904f438ade15a428a850904b20b1c1574f41859e0e7c1844f3f8ace102279ececb03fe3cee01481aa9e73159c2b2835906ba3cde5aa8e9116a53c7625782cf07960cd2772c0891dc92dc67488b908bd717ac7848eef00f22dc478e8b329e6702940558efb159d3c7603c85eb16e2080c2b7856901063ccc16382af056608d4127811302163c7279ac0491ced3cce03c85eb16e22d22795c04700e53c5604680a296e33c24777820300d215a42b3856504860adc0b280990216005c016811702420cf45b88f1515a23c5e0808a6c9e2b)) (q (ReplayFast.packedGroup 6 0x29d47ec80a102ea05c45784a759eaa2a2453a8faa9eab0d7c544809900ba159c2b28fbd0db62b2c7ef8f27159e21fc04b84af1d220cf42d38f5515b60b24169867115b218247f24fdf951206a40b88ac89fbb0c3c27484789f7b29d406d810f1f7a3f662be8b1a9f7b02847a18fcf035205c40808a669e8715f459a4a7586be017404080970b4e19c430485a50d06185406d810f0132159c2b28f431d220cf416482d306863ef453a810114f129d602e8459060a0c5c0808a749f8b11647f24f4381020d7c2be8b7707960cce25783329e7b12bc4c64ef78222036e06d8ab102ea2ad40bc84e915892e560d681a695eb12bc59a466b8d1219ac27e4ae9835a062a538c5670ad224ac14d89608b8b0ffc4af4157835a06c40d78a691dee2ba206dca8b02ae036c2e282350b222c622e2c0db1516055c0898b271ed23cf45448acb014201747dd85b50202198c53485a91f9e025c58981ed09ce2cba06dca8b02ae034458a8f4301b6134627181811655055e2e284d114e216d433185a9151201740ba817902ae2b445ae8081012e3ce42718b5e94e317140898a8900ba05d45688b5901560fec06a45c589a208d42c885c502e22bd22e2ca891f8a2b52268ca8902ea17145688ad5057613422e2c17500ba02047dd85b50202198c26885a90b8a05c45ca82bb14e2210c57a4faf84260b0a7c6c26f053d2c360508565093a138208bc0a1013215942b4811702363e32545c0d11512045426bc56708011346544817509a22b440bc8fae89a305d402e80811f7616d433185a90b8a13440b88b9489a301747dd85b50cc62a2c268805d02e205e47ec84d703e217442728b4503522c327ecc0a1013215942b4811703563d6e0808a6a89af02042e280a10aca056c22784e109ae17465a381a91621134602e8fbb0b6a198c2e885c50b5202040508565023607a404b815b089e085427081ad031a062c7ec84d104de044c5bf4a8b8142017454580811f7616d433185a90b8a17440ba817102f22e547e7821503a206b45768b0d023607a4272818d012e056c2688b10972b02842b28af1023607a404b815b1e72113c5c1c4e116bd2a2e54480a102ea05c47ad8ad09513028404c85670aca15a40868a8915163f745934a8b821602842b785651f8e3f7c7f08a8b06ae0d7c1ad8edb1ee213847ed8475172a2e342738f5f06860cfc16181d916a62e0c0d8832310f13f86041807f010a29ac7e0c343167d2a2e7e3810b00ba3fdc59a8fc11516025a7e0cfc703e607945a384e716612a2e7f08fc115153fde7ef8fc11fc2042c050809d013201742b385650ad203ec014802b014a0cf406985b50cc616a4305809703d607b40b38b7716fe113c23a8f4116e93fd60f581e116953f7e7e38fc11fc20434085805d16f22d0404181eb1fbe025c545c5a70ce216cc5454fdf821a02642b385650ad23fcc7ef8b9c9fe702842b2835506b22e445d68ff188ea13827e0cfc1021a08d45448b270dfe2c247e38b4101ca1b6c050809d0132159c2b2817f02ca2eac0168fdb067a2eb47f6c4af17393f0654480a10132159c2b285691f823f767f68fdd16253fb65448f691fc2042c58d80e50db6028402e8565010607ac04b85a70ce218247f68b23095e2cbc270844f1e822c842338b2b0302139c58a4fef80ba00e419180709fdb2a247b48fe1013201742b385651d220cf459082c905a60e7c181831716393da62b385651ed13fae0f98b4695fb026402e806d0ace15945828e91067a2c0416482d3073e2bf41814fc1846a028404e80990ace15a47e081648dff028404e86fe916b08d4050809d11693fa60bd818116193f9618b83049fc7113c0b34fe19dca0434561810b15762a245588fe1156a0604562857d1fb62b1a7f0cee5021a2b0c0858abb0afa3f8a7efc33d005603ea7edc0a10aca11a42704a899dca02642b385691fb63f847ef8a8914c53f867728fdb02ea2ad27edcfe11fb6039436d810d014201740ba81711fca2bc27f3c35f1db53f8602e817102f2039436d80a1021a3f6c7f08fe59fb2198c7ed85b515153f867f084e916193f860d484e916892a2e04c805d0ace15a454580d29fb7042c7ed823902ea05e45a584e916f93f6e0858ee51fc205d47ed4fe389ce2b1a7f0cee51fbe298c04c85670ad22a2607d8ee5016604145444fdf9dca05c44218aae9fbb3f040d54fdb969608e455a4fd983d2046c04185650b52171404b815b089e13442708edb17593f5e2b481f91efd3c0e00780971e061612578c5650ad22bc45988f0581163c127eac0531d1d06a609181a881bf019c06f4fd3867a2d527e8c14b029e048c0ec460f8bfa183a7e7c0870aca15a40e381a69ea33d4404b4fcd83963f2e09181489f932cc41378b4a9f8f022c2ef4fc58202210c53841a98aca15a404581c303513f0e10284ea9f8300a407d4fbf8426076278dc1211e353ef60808a689f7702ac0694fb986ce0fd41e84fb78ad23eda759c0691d653ede0858fb583f20aca7d6c08303153e6e18681830b9619ea186c5210619289e04485670ad2289a510c1f50355177e2b285690bbd1b6e09b86db021a159451087d69517029407d4a218ace159441c8569026e02242b685010a260fdc07d80b3154e04147d28a7f069a0e4a36dcee7026d17ce34485f2826f04dc5458f9b0db62b440c08ae315aa) (ReplayFast.packedGroup 6 0x169c33886090b4a1a0c2e685670aca0f2c55c8e91158203fc0808aa314f6210c76e81ad15f92ae61e58b8c954f0c1c06d8a89022a3c3c07380a1065a2d9214fc0db060e039c14f8a9b8ace15942738fe717223fcc792429f81b63f1c07380e9021e04e40f5826f15123c9c02e85670aca025c2d286830b9a299c14f8b91175a063e74880ff02022e745538a7f095e3b740d6818e853f04e41e5857d0ace159476c41398ace15945ba8b791d220f2c5bb40e99ee20f2c5a040e79512036c7e38f2700ba299c5c180e715ca2b3c7ed81ed012d039e09c8a6701b63f1c2b385650ad2039c074898d053e044c59a8b7f161212bc5bb429f8ace039c2b2856901d226347788a6705f60c1c54485110a12045403c84cf1fb2262a074cef11706299c0748a9b02260a7c55c45b5966a07b45bf429f81b63f1c544809900ba159c2b2811500f207b45598b41073e0f2c14f8b3f0b6a0cf433182c905a6182c181831716713bc609c8b8314ce2a2406d8fc71e4e0174068810f151e2cd45bf81ed012e1694341861516123c745bb4b099512036c7e38f271706017409c8a6716fe2cd40f680970142027404c85670aca0cf47aa82d316e5039e07580e71536044c5338a9b00f2043c06d8fc70ace159455c81ed15662d041cf84d514052ae654d810f060e036c7878b8315123f1c793805d012e169c33885b315720a7c1cf8b6a953704e45c18a67060e2a2406d8fc71e4e017459a8b7f03da03fc0808097153629cc2d288431dba1a0c57c81ad0b0a17347784afd9512036c7e38f270316063c08c8b11161212bc57e4fdb9706299c06d8a890142027404c85670aca3f4c19e8f5505a62b62574c389078d298e08c8ae8853f017406a41399512036c7e38f27170601745338f8b012e298c7e9829f167e3c6416785a50d0618542c285a30d0218045c183071512036c7e38f2700ba210c5768037069a2ce418b832f05d203a409c800e853f299c5318fd304de2a2406d8fc71e4e2e0c02e8f8b012e16a433185fb05f60c1c050809d0a22142414f8fd989d211da14fc16b046a0a7a7e9c0db1f8e2a2443fc6db10fe2b9219ac4af06693e3e1368e729e33036c7e38a891e313e2e0f58fea94c72e0c5338a8901b63f1c79380a1013a026402e85670aca0cf419f834314c62d1c59c81f31eaa025a531c02d1706299c54480db1f8e3c9c050809d00ba07ac04b8a631eaa15f45c54f558b4e19c430482c9005a017418b8fe30609298e5448a6302222b847a6c10114fd298e5448f4d14c604045564f4d9512036c7e38f27170601740f580970b4e19c42d985a30d021664050809d1e9a2b6401c831700e13d367dd8e85846a05925c1ca6705f62a241ae8edb15ca0d0c54ac1011509299e27383068dff3c3c5b5430781b62a24050805d0aca299c56886ff1696043c08985eb156a2d642708fdb065a02ac2278b5d16a60c741ad839f01aa3a1418346ff81b6299c5448ad101421bfc79c8b5f065a2d4c1aa8b5506863c5a37fc0db1f8e299c59881eb15122b4479380a100ba159c2b280970b4a1a0c2dc85cd0c2a1bfc5a98e9116aa00341968b5f14db12bc198432d8aca3fc2006c1eb04de002c00680ed065a064237fca8901b63f1c7938a67166207ac02e80970b4e19c430480990ace159437f8b5d063a29b418282c9059e3f4a536c0a10aca113c2288b828dff169c33885b31512299c56880db1f8e01742b78fdb16be15f45ac8111156a02ac069823501fe040454a8a6d0dfe075476e423b8afa2d6211bc23b046e39ca792ce9117393bc606d8fc7166a2a24793809900ba159c2b280370232003c0c682c9150712bc7c74a679512036c7e38f270142027402e856f150617ac27582c31dee299c0d681d503b204841a1816708da3ca476dcf4d17320d545d14a8f96f2044455d4a679512036c7e38f2700ba05ec5338a8f03623b6c0808ad69db715a44368f8b1e52134c5724a8f9512036c7e38ef094cf2a2476d8ac9151e299a76dc0db014202747aa4add8b46025a541cadd1db606c40d680db1fb606047f48f2515053ef61a18b769db7036c7ed8fc717412b7606d8fdb1f8e2b745d0c18116892b7606d856f1f8e3f640ec834301421594270847515123c9c02e81e11db6044c5d08adb15ba0d547944ba183c2036c7ed856f1f8e3f640ec83430aca2a24793805d0ace15a41618fbd04de3ca44b08967065606045d04fd981b63f6c7e38a890ade15a40a982c31f7a0604571886d16893ef606d8fdb16fb06045be486d84de21b25c6cb8d1ebf04047af4f558242059c24c814a9db7036c7ed8eda9def3fd40f28b349db7036c544806d1fd22dbc37f82490486045206dc0db1db63bdc2688b149def139c06d4edb81b605d40bc84e709c62d7253ace9116e9036e06d810f14ea2e1e5c381f103e62c6a5c3cb2f03de2dfa53ac0db021e3bdc05080990aca15a453a8b2f16fe2eb45c38b470356048c0b88b10970f2a24572808100ba3b6c04b85a50d061734137811b031606b476f4a7581b6043c77b8a890ace159453a8b2716f22b847aa8b4104de2e1c1ac835d16e32dc45ce4b879eaa2d0408d8a8915c2020404c805d0ace159404b85a50b4e1a0c33885cd0c1206442578b9d1d220cf45c882c905a611647f28b869eab028404c85650ad206ac0918171161129d606d810f1eaa))) (q (q (ReplayFast.packedGroup 6 0x248a545c06915152ae628885090aca2ae2531c5b90b9a1854531432d840a0cb206dc08101b5298e0408a62957307ec27084e508f92a6e1a18f5a806f039c01b45d1968e022c2ef8b2f02e217423a7c2fb06aa0c2c59f45b583ca07bc58a4115840229b2073c5670086102206dc0ab04723d9a01bcafd006e036c07380e116f203a607485b481c302041378bad03da15942b38e9117220d7402e80970b461a042cf80e116b20d0c09c8a7e81c315942b38e91175a2e441ae81ed00ba025c2d386710b8604545d681ed1722010c02e85110a1215a45938481023611640ad874f046a08e40708ac281cf00dc06d8b41011a177c59380e7008607d42dd4a8b83ee028a53dc451132d261e5938bad0a2214242b285691722120437fc459132d16360fa8fce81b72bf401b8b9d01b62de42c685b5964e1bfc2f5458d806e03a607380430ad207e457682b281b72bf401b8bad06b2020402e81f3012e169434185b90b9a185406d8fc714c62d0206dcafd006e2eb41ac808100ba07cc04b85a50d06173459380db168212bc137811b0321036e01b8b2715fa2eb41ac808100ba07cc04b80db01cf05d45ac40db8116168c340859f006e02042b2856903ea3f3c0d38a7f035a2c1201bc03715fa29ec07480db05d207b47f3808100ba025c2d186810b3e16342f58b4b0272039a2c6ca7b01d2045602181f70b75036e04080db03ee15f47f381eb00ba025c2d186810b3e2d7c08a813983622c12074cafd14f603a42da82e9011a159c2b2833d05a60b240ef8e911fce020402e80970b4e19c4304813903f2163454d84590b2504e657e82e900ba04e458d8fc516e516d604685670aca0cf416982c903be3a447f3808100ba025c2be85b48d3f2c8422884e9165516d62d386710c123f9c02e8b9917160c5c1ff83028b271a7c58c458d964205d45a940e994f6036e2b28567011a010c2da40378aca2bf47f38081008615a401b82e901b63f1c0748b3504060adc11a824f156602ac1cf8f6701d613544c340db806e036c2c681ff03ea2c6c0ba8b4a8b1b036c53d85670aca02342b48b4e85d301e45bf40db806e15942b38a7b1d222bf47f3808100ba2d1c5898b3503e20ba47a580da85d300dc59a81f91515036e2d980430ad20adc11a8ecd15663df4599403794f6023457e8fe7010201742b785670aca00dc0ef833d005a006416482d30b263f1c0fb80e916722cc401c831701b6025c04785a303b21a042cf860101220ba42c6842b0299164e01b8ab903ea2bf42be8593165d2ae657e8ab8806f29ec0468afd1fce020402e85670aca00dc0348fc701d23e2c04b833f16723d5419e403795fa0a645c38a7b1fce020402e80970b461a042cf857d006d2d3e0d5802d06792c160198090806f023404085650ad22d1c0d381ab035a048c5888343006e02445424a7b87962c145a78b77040607e453d4b4f87962bf458ec57d17452c1657e83cb17463f9c040804300ba15a45828b3f03da15f45bb82b7046a025c2d386710b662d3c58e4b0587962c125a7c24f1f762a8a58ec0430ad22c8c2be8b77163a0aca582c5650ad2022c2ef81ab1646048c0b88b04963b05d45b382bb16a92c260ba8b2695fb0fdc27384e316b206045d54aed85762daa54dc05d06b63d2c02e8609060a0c5c58e8175169d2a2e5988a8982ea2c4a53dcb5502ea2c8a2ddc5670aca16ea53cc10114f529b62b28569011629ae0d5801f1169299e53d81d910db06c443648b58116028a2ddc08d0b6b0cf401080a28b1306bc0a9430b8a2214242b2808b0bbe0a7e10084e109c611f20c7c32d09ce2d4a08ac3431509039e5bc8a7307963ef206dcb4114d60f2c7e0404381b62a2405085670aca039c0218adb1d220cb47e9404394ce0c2c0888113022a039c54480db1f8e3c9c02e85670aca15a40c7829f060e3a4453c8f81015609bc4c680ed09a616ec33881010b1216cc5428fbb008622d2183cf5f1db50a7e0c78a670142036c073830b022629b40888115060e2a247e38f2700ba159c2b280970b4a1a0c2dc85cd0c2a2bb414f8e9115162aec560800d06690a7e5ba826f053d063e53380a101b6039c185811314da04447e385b5031d0c2e06d8fc70616299c05080e714da01e40f683071e1e2cca185ca6701b60c1c0738a9b022a2a247e38f2700ba025c57e8f0f00f22e0c58485650ace3a4454480db1f8e3c9c02e80970b4a1a0c30a811506160cd45b3430b813a0c2a5c1c0e716c92c2606d8fc716652bf62d286830c2a17342dc8f270ace15945678aed15fa2dd4580ce9106662dda57ec5670aca15a4137829f131a3a442be8fec95db2dfc76f826f035a03b4004818a959f2cd45a08ab98afa2d1a2d6c5ad012d2a9e2be8b9c95472b0c1e58ac095432e642be8b9094f32b1c1ac8ac094db29b40f581ed16ea0cb45bf4a6d9f8e2cd459e832d1f150c2e164830a8b6b3dc41ac8b4689af3e2c2da411589ae0452531c00d14d90a7e07f8101154229e44218edd14c62c020c7ca8901b63f1c793805d012e169c33885b301ce0c1c050809d167a2acc78c88431f762bb411a817f02d611b45a241159512036c7e38f27060e039c54d805d01d20a7c08a8aa700f207b404b85a50d0617342b3856501d62a8c0c78b90954703ac54480db1f8e3c9c18380e715360174074829f022a2a9c03c81ed012e) (ReplayFast.packedGroup 6 0x1b600486db0086159c2b2856909ce02b456b82e9011203f40158a83015a01b40fa8b3481cf0cf456d802b01f902b602185670812139c0218ee7015903860218ee6815b0024572857d15c102a6004887e814b12bc5594095968e116458940798c0a1662036c0090086159c2b2856915ae2cd40448f3b01f900de58d82e90ace1444284856509022dd422c8a14801b3c343034009815a0024006803700f217ac03681751ed500de0068009015a010c2b78569040e0acc15b85bb006e090c163403781ce00dc0ba8f69164d00de5aa835716b1003605680370ade159c2b4800d012a09bc1618960812b002404a85670aca3e041748e9106ba0c1a04ac00d0012010c04a8069065a08142dd823b16ea0d545bb409580863cfc0528b0901290296004809502ea3da204ac0ad0012010c04a857b06ae093a04ac009015a0d6c0738b58801b00240568043001a3f9c036809506ba0d6479f85670aca2dc204acb470116177c0ba8b2e80db3ce45af400d8012010c08a800d1ee20d5c0738b40801b2a6c3a74009815a0034004806d0bd61352036c009001a010c0368569040e0adc271809504862dba04ac00d01d21342004c00d015a00dc040804300ba159c2b280a51f8e3bdc04b85a50d0616e42e6861502ae0ccc07084571dee02042b3856904de1d2407680090152062c0d681b1035e02542be879881c30ccc0ab808100ba003405680a51f8e3bdc04b85a50d0618542d186810b3e00dc07082e9066a2ddc1a1813914e5038619981570102017400680ad014a3f1c77b80970b4a1a0c30a85cd0b7200dc02185670ad209bc3a480ed001202a40c581ad036206bc04a857d01c102565558a851622014c04a459380d211b41874333814a055c0218fc70617159c2048ace82af00340528565040a055c18584e108d22df2185c20500d208ee01b80430665055e1028fc70aca13842348ba0814b00340ab80a501d22cbc073857d164d03a60ba800c814b003405680e91fea02920abc175163503a6006823b1511029601b808100ba159c2b480970b4a1a0c2dc85cd02ea2c6c137874901da00240ab818a801b02b401b80430ace159400680a516be03a42bd830b166212bc41c430b83fe29b2074c5eb162a2d7c2b785670a2214242b2856905f611642408a15131605c40748187095e06245aa88ab031f0d0c0ec40e9966207fc57840a5801a02b4271820716ba02940c781791629029602182070aca13842b482b709c6144428482fb08fa090c5a4400d815a003407380e8801b02b40068fc7014900360568b4b006e0204021805d0b6a025c2d286830b72173430a830b0af604540068b30861702b417d830b014b0294598457b8ace159479b44d582ea164a127cf3f16b108ee021811481d32d2c11d8b5e814b020402e80ad1fea025c2d286830b72061c01b80430ace15a47e4874501da029405580dd156902b601b80430ace159410580ad00d23f1c0fb80e9049e063c26a82e90146134c3ce44d59fce28a2127c1f705f616ec2738eda81d302b40fb8fc700d2082c01b80430ace1594074824f031e01e426a85bb0146021c3ce84af14f1135602180a3010e3d6a127c0e9015a07dc7e38069041600dc021818f09aa29d4199824e89ab0ba42dd857b01450cce2b3856915e9093e7a18b4681d302b40fb80370086159c2b48333056e08d42738079049e135420480e8849f0ccc056804303ee15a415b824f1f8e00dc040805d156616ec0f68ac1012e0cd45bc85a489ab02042b3856501560e7c50184d51ecd0cce05681f71f8e00dc040804300ba139c26b80970b4a1a0c30a8aa1010201740568fc703ee139c26b809700d200dc02185670ad20ccc57ac26f0e92028a550cb3505d216ec19a8b76866716943418615015a07dc7e380370102010c2dd8333167d15ee2bd8b7694eb3f1c514c03700861e662b384090f2f159c2b2856917222d045d68e9104de3cf45ce40e1881200dc0408bad168203845ce8335859e0cd22e8c3fb1405115e5ba8b0105d10cce167832e815b02b42b481f900860acc15d8ef9006e159c2b283330b76139c0518b2300f2022c3ce84af16250cce056803709ce01e42b481f900860acc15d8ef90ace15941998b651d222d9c051808b0f3a12bc5994333815a15a40fc804305660aec77c80370ace144428482fb157201e424084590f32028a056c0370086159c2b280ad0666139c7c0845714e90cce05680370102010c02e85670aca139c5c382e9012e1694341861508ae2dd40358e9116ee15ec05181f5066515ee2b3856501162bd43ce445785d22c6c2b385110a1215942b482fb08b212043cb8799142a262c05181f5166a083c0c488aa815b010c2b380ad0812159c2b284e71fce2eb41ae83591e4a2a82056c0e7015902be10981a6815b139c0568b270afa2cba056c08100ba139c5c38097015a01ac27385110a123f72056cb87006e010c2b385110a1215a42408aa1015a11643cb898b04de15f445a8b40815b169434185cd0b7200dc04085670aca15a45d68a290ba209bc08d898d01da062c4c5857b015e02b426384571ce50036006832e96ff181c5bcc6830c2922d60fa88b486670ccc59a4b73962616345344b5394e6163459a4b4f812e3cc406a4b39812e168c2d386810ce21664304807100060c0a57ec5671a752bb611c8ac3895e)) (q (ReplayFast.packedGroup 6 0x298c3418661014a293c27484d914b6113c0b38e79024229342238a390862264a052c359001213a426c845114b5010e0458e70806f00dc0218acb15a2002451a816f1e6a2b22021c03700862c6c0528b4a815f080427040a580122924032816f00ee012457c407580120252021c075006e16d4040856f0a2a14242b28569058603a404c80a100862c8c5aa8ba300c22c745ce811104ba2b047c38239122e09bc2698b3f172a3ca2021c0e9014202642b78037058601d42b285690086044405281a7035606440e581ad0a2a142412e8a71079a16d4040818b1f0e0cac06d84ad094e04545118ab1046e02ba08ac0611e51036e597816f162102be53883cd0ad204e47c340a58a2a142412e856f058616d453883cd010215a47c3832b014a017c04b85a90cc617ec05784af095a129c5128b130472036c48b853b1f1d02be5978b4704723e32021c0af008503a603a856701d2045479f80ae827312b42538157122d02be01b8075015e3b4c09c40af8322027c057824f9e5629920c8c08b0ade15942b48f07034d03f600485650ad2297451f84af04de259a03ac0370aca03f404582010ad206ac091801f002e062c03a80091eda28ea0c5c01f002e002403b8a4281fb00dc0c580fd0012294404e856f0586045e775811681fb062c04e80370ade145428482c30086044412e819101fa09bc77580090ad228ec5198239122d06462b7803705861454284818b0aca0284270804302220974538844f0b6a02042b481d909c6093c1378f17032221b4534419180c2046c0c8815b02ee08e45624191823601842e385c30c6e19c42d585cf03220cac04b424f96622c4c0bb8b4481c315bc0ec8009147e0384521418b806e045459f826f0ade159c16184090ace15a44b085c51739045e59f8b550ade15a453341158ace102402140e1801215a44368a2a808715bc01b82c300863b4c2b7856903b23d6c1378f1701c20f2c4368a7e81c3159c2b48960808700242b38569147e39ec1378960806f00242b28569008602640508037146a139c127887e806f010c0508099001215942b48037149203841278b3481c300dc2738f8105d22e1c0218b1b022e2ddc0048a49013a12bc7758061001229240408a73012e169434185cd00ee063402481b315f100de01b80090b0e294201bc043014202642b28569006e16340d58073015d00de02185150a1200dc12e84e7013a038477585150a1209740708f9914c900de273803705f6010c05080990aca15a408881390316005c02281ab0229062e04e8076822b04543cb857d152904561e58f4c81fb02740048eeb147d02be004806d820228aa01bc08100863d1455c8edb170e01b45bb8b1b05d22dd408b82cf006e2aec05580af095e2cd45a981a915f200f478140af8a122c6c55c82e916ea116428884810aca15a408a403795720ba40688a8f079600dc257810116a501b628480431572144424080a1013214542b2856900da2c8c5d18f57015e2ae45d18111154d01b655c85090a22120428a80fd04ba0c1c03681870352062c136810116e509b611c8aaf09d205cc562418b83161a7c0c584e91ec5062e2b3856904d901b62848511090215942b4806d09d2062c5908b13165609bc2578a7a860f142428884810ace15a45978ac7173213a411c8bb108aa09b649080eb129d02be12e8ac1047224841378b3f015e24ba0c5c239031609bc559406d8aca15a4036826f158503860048a3f04de038207ec0431572028404c85650ad2044409c80fd159e093e03981aa808715a40218565011607d4535415784da15e473941398012297404ac57d14ad01ce00f801700e502467a880908087010c273887f012a04e40ab8009149201ac11dc077008e011453241578ace055c074c0e91745055e13785150a1209742b385650ad2055c11d898d014a12bc11c8b2e8477055c2b3840907962a8c11c8b2682af09bc2b385650ad2247449183cb095e10245d64139812a139c43f85090a2215942b4848102ae04e45bb41578a12139c2888481012a21fc28a804304ba15a4137815716462b045d18f57047224820abc09509ce055c43f418b8aca15a411c8abf158e029437f40e1801215942b48a3b14662bb452e409589ce0c2a036cb47144a159c28885090aca15a459e8481012a24844a7895904da0f342bc84ad094e39ca021c04309ce21fc03680e081d315f407441578ace102407ec26f01fa12bc2be898681fb1424288848117322eb41e584e901f904e658d8b7505d211642578115806e03ac4cb40fd8ace15a4137857d13162cbc22a8bb081c300242b385650ad229245288a5d04de12bc4c68f3f1cf501b60338f7701b9010e0048a3f00ce01ea004c0431dce01b407080430ad2080c15b824300122b52073cfb71fae0aec12c40e181c203f4036800900861454284856903f20acc15b82bb1f260962054c05d012e01742d386710b663a14069406d80da010c054811500d23f1c05681390aca159c748808d0012010c2b480e70086055c7738009008601742b38aad1e4e2b941ae80970b4e19c43048afd05920b4c56c831706060e7c2048ae082af010c57e802b01b904e603482051e2903a62048b9c815303a408a8fc701c202a2052c0a5158d045603680e101fb00247d540e980863b9c036800915a200240c084e315c502b67fa8ef71661) (ReplayFast.packedGroup 6 0x41a521c5ab0ac128fe0cd84be947710642244a398732086c7b28278946b3e7c2a64a3383360a1a517c21b04f128ae09181a4940702140418a02945304f40df4a278cee1962512cf9f0aa128867dc8a210c5d288e13c85f5144319dc2a84a03882612da4c3c36507a9253e0ff82851efd21fe00a814890db0fbc1f4479d8a56053a3ccc41f088d1e5e01f80908e9f00e418b83050e9301e403847458dfe381c1908e008dff0c5c18d8e028db7335c22c8cd08d3f007407b4695821202e407a469187ba0cd2347c0f5056202fc1f1468d821e0372056c42701591a2e1e484028d130f24200468785ba0b6c28e46838bce18bc1e7468180ce043c05146798052031a338c2bd0aed19be24f82688cdb005473b466988323a62333c2a5014519960fc8f728cc7044c0734661821e019c073465f85ae0be232dc4190959195610d82728ca70fc41c7415b9dea056a328c1d30aed19367b283988c9314a42bb46478452031a320c01f029118fe1f885768c6f049c0a84633840e0ad2314c44505f116d62da84fc8c470d3c2bb461b85a20be216bc2d705aa147230ac22d0c2708f42f485dc84b716ec20640b181620372129c2530a1e096a306c60d060902a603480a8812301fc048446b80d611aa308c0631edd18261ab8f408c07014c74645ff8ad23a522fece531ca117ee03580a28bf301fc58245ed801239ea038c05d00e110e629184388877148c21d418d81060632076c08101d90c16031830486630214198430380c60c0a184c0630611056e030815a81b3017c06c40d580be035206bc05f01ad0cbe042832e8463149c118422f8a4e08ba119c52704650df6292837c86f714941bd43798a4a0de2116c5270459153e290854e8aa714842a943778a4a0dda21ec523087910d62918434886f148c21b45e78cf219b22efc6790ca1176633c85ec8baf19e432345798d1215e22eac6890ba916fe34485be8b9f1a0456e45cd8d02184a2e3c5ff0bf117162ff85e68b8717fc2ec45c18bfe17022ddc6410c7d16e632086328b6b190431445b38c82188a2d5c6670cb516a633386528b4f199c30845a58cce19222aec6950ab9168e34a86548b1b1a54326458b8c6e1992265c6830995003e341800e8b0b1a0c301456b8d2215aa2bdc68f0ad515e6343856a8ac31a342b5455f8d1615aa27ec66f09f9157633484fc8997197c265400f8b0a003a280c0ab01a7017c06944d780d23e8a26ac5271f05134e0458ea089a3022c74f44c381163a4a224c52b089105960348164897f159425f416d80d205b20b4c06902d1059e034816682d701a40b541ab811606aa0d1c08b0345069604581a48983022c73742898ad20a2225ec5290ab90e3e296838e87cb159c1f244ad8aca130a1f3c56707cd0fa62b383e887c7159c1f140e380ce038a06ec06701b91136295844c889714ac22543958a5a0e521c8c52d07210e36296838c872714b41c944578aca1302223c56509790fae294855e867b14a42b0428f8ad20a3a145c56905150a1e2b48286866b022473040f7811203da07ac08901e903ee04480fa8667159c1f5430f80d60c3a01ec3290079036e04580da865b00242c5432b8a863aaa188c2d91cf90c2e0348e58860f002452e42e98012295a136c00914a9093e0048a50847700245274237801229320d4c0091485069e0048a3e8317002451d4157801228e209cc009146504de0048a2e822f00245154115801228d207ec009149103a60048a5a81cf081c05140e197aa040c5e040ad884a00ba04bc6670bad025614a81d480f73e944694077820203fc648404b80d60c4201ec0370a2a142401e8ee501cd00f60258037007a01dc77c824e80ef00dc77c8eea80db17f430d404b814a00f601b81f90ad20aec159809900ee15a401b81f905760acc04e803d1dd600dc0fc82bb0096085201ec03d006e07e415d8009147601b400481d1147205cc2748a5a80db00240368136807b00dc2b481f905760acc04c803d00ef163406d80171cee00240368a34807b15a401b81f905760acc01e8215013a3bac025c56f1e6a076a01ec009012900de01e80a500ee00da01ec037001201ec01b800901c200f40258fc7015a15bc161803700ee021477280091466017c7ba8a2f014e3b9c0868a5706ae025c2d386710b66034c06a823507ea29c2070c07714a1012e01b8ee50a2a142412e856f007a0b0c130403d807a00dc02580091492289c7904095947e139c2578a5c809700f40348037009600f40fb8069006e00242738a5d012a022408680a281b715942b48a20814b0024523403d806e00f4004807b80ee292201ec0371dca1454284825d007a01de032804b8112159c2b48f32807b039407c80091476294403081ef010a139c52e8359095e28fc7bc81a90b1a06b451c8a2b007a024201bc0371f8e012c43f8077001228d479a8ad1040a2b247bd817d08d22b8a03bc04b006e3f1c273887e809700dc0348009009608ec524404b8ade01ec16180371f8e01a4004804b022e2942025c03700f615bc16180a500d201dc2b6804500960d4a052cfc7001215a451f80e104de03f41968a4f09c6296c1a6895b062a293203dc03700d20024052807b1491029601b80690012029403d8a50814b00dc27380a500d201ea052cfc709ae07dc03480090a0214442b2856914ba28fc1ac84af04de)))) (q (q (q (ReplayFast.packedGroup 6 0x3b206cc0ab01b12d7600b80c696b3018c22c8085095e2d6426c4b4f85ee014c2254b498ac216ac2584b418b5618c2593c5a30bb92b1e1488ac696231f4c56fc0c510452ace2b482910aed1e8627c82308f2b0b9421ac413086913ce27984f516911e0620c865b1566111a3a1c33b06a5065620c8195097d1cce1fb83ce8e63389462c83171c5d1c9e2938b4e8ddb30846e783171ba11ba60ac8dd88d9b1c7c0a641bb818608c20a6c1bb029a1d6429087270dda2d747cf8b5e8c9b14841dd8a24829b06ec37687270d56004c01287310c9a0fac24e8751093e1d340a6813d02b2361a326c09b0a861ba432684010e861d441fd875509c2133c71b46a38c4e0e92326c08d01161cca0ddc6a3043e06ec3668781167e1e7c381808d0026022c012864d0f5a196c22b87a509ce1c940a880eb02822d02326c703098e062459f879f01d619323c5c541082a39ca3c0c1bb0d9a1a8c355877f0e06023404587810cb61e2c3d647818ed21dfc3818027002600943d282f9029a0b943c0478b8a4a087c3c1c29b16211e0609e8d9c8ef304f421e46cd8d9a1b1a3b6c3f70f011c162a183ea8d9b026438284030d561db41fa86cc8edb02246c080eb0d991cc604d872f804a0592382c6ab167e1ba41f583ef011a021c0138013093e0be41a946e981320234044850d080e0cca351c6e9164e1a8c3988b3f0e5a14942bd85b30e5e2b0406287048e532a9c56046a381d60f243748b2701320224201872f1f720fd42dc8adf0af513f627e85b306ed06ee351852103761ca4593872d07322cfc315873101d63ee4397472983761a8c29086ab0e5213242bc86750ef239741d8876c8ef31aac35181bb0a421ca426485790cea15ac2e3821f167e0a6c13a80eb1cba0ec43c047338a1612b2394c5370a420234043808b01121ca42bc86750aa20ec4399878b0cb61e0a399c1891af604046624729811a021c04584c70e52196c3bc83f105e20d4a394c09901121dcc59f8795080a03ac1fb8d8083771a8c29086ab011a022c1db81bb0e5214dc2a886750ce615e473184c709921e8422b8733099a1602394c3b70a422c9c373c5790cea295a0ddc3b716ea16cc1b980870046004c37380c5019a0de42798551191206ec33a46e7811a022c32d83b70a422ddc373808d0116196c39b81891be6125c3944b778a42120c5bb8b2716fb15e433a855296ef0234045865b0a421b9e72e86750dce15e25bac5210cfa15ec72e8b2696e733bc0808c8896e3053c0ed4b6f8b4a178a38fc2950e3d2d9e10c822e96bf39741d8874296bb023404584c709921d5432d874c96b3162c7ca4b55820232025a9c521053617ba399c29b0e6529e653c856a969f178426a4b4b8a5615da355c6ab04c92cbe33a8ec109a92b3620984368e132cbc0808b2f010e022c07f8c848d670d941bc46ab813600940b280e30e122d2c3558b3f0046004c0638e770d4e1acc36680eb16aa2d3c5a98acc96ab004c73b80250112352c5ee815902e205e436b8d491a9e126c0a74b53847205c47b04b4f810e02240828bb696971c2459f80230026031c04d802502ca038c3558b4f0d652cfe046808907da2cfa384c6c10e121aaa360c6a7018a1b02384c6c116961c2410c822f0bca16cc5608742969f087c04486a70d9a08bc07585dd19be33a47b2823904e92d2e10f86a7045e17942d98ac10d8d2d261bc8b47845e2d162e286249683021c0458089194235b40d88d6e967f0da41f44b3d802600940a44b35810e022c0ed40e38132008c0714b338a4e1c92566c087011233a40828ca28c9b022c0448279159a19323cec79d03b52cc62b085a508692cbe043808b011232940828cea9487290c259471f810e022c7df46e78dce131c38f4b1d8b8a2c722cac5950cfd2c9e046808b098e1324593873696570fdc1e84b278cb61cca591c0c50e112c865538376963b19fc2a74b1b83fa04a40b34b159fde3b840694b1383ee2c120ddc5271d8215e40dd82329623131c0c483991eca09ca584c12f02621472582c12102cd2c061ac82cf08b20c2257cc10b050a03d257ac1f50386048c0d146938d2619ca21dc41308751d263a483028c5b18b41e84af183c6079c68e4aed80a6032a572c4af066107e60fc821495c7022c0ff80a295c30cfc6484add8406059256dc0a7015631fa56cc05f169d2b5e02b8445029d2b5602b802e823304640d98fac88431084568c5470a392b3e0f08119035e0632565cf2f01ad2b2614c8187050d2b1e1508221050d2b1614d8e5d1cca160a561c411086d2b061b183a906f12aee1b18aba957f10447794abb87523e141bc86210d31033e05980f48193033c00a80c89573145c74c4ab586d20e32559c20109850b6616c804a9563175c32c4aaf8a4e1582556c49f14752aae10c85c504592a9e2d9857a95470fb41b4838e940713145014aa18a4215e21ebc3ff07ad2a6e1b48392952b15942bb4a8f88320cec74c84e3088d2a261b482f107252a162b085ab096d2a0e178844a94ff3a9c7c84a7b83360a3253cc5c1020d29d620c844694e70a641444a7187de0cec1f14a6d87f629ae31d840c94d310740174a6787ee0f4a532c5b30cfa1542531c081010a261c52ec36514b718bc310837894af14c42a84a5583fe0aca528c41d083600ba527c36907c5293610780a294930a4c2bb4a47818a) (ReplayFast.packedGroup 6 0x73608f803308fe01ac034806700ca016c0528a45189e30845f38c4d06b6347c1cf82cb09c613a46778731187e1164184860f17922eec1a783430aee31446968b59039a30d25e4c07f03c616b2580cd6917a51aa60f181e91865047e0358069023e38143548323023e01ac6b48ce91a791aa608f803300d635a469a4619882e3a622d0c67b0aa5047e23f8033062e047c2cbc39f0d85047e0338d6919c100ce693801d0022165c03281370d5234a4171847f00ce047c1cf8bc7063a00cc672411f80ca04dc23f86a91a520b8c08f831d0066047c1ad80691a360cfc1a68d3f192e0b3c2d08b011891168604280691a36027c02d801f0c0e3d1c5bc85a11e920cc42fc81e9094606b40d28d20823f01941ad809d00d2019c02d801d178e2f2c08f833f17aa0b3c30c8bd908aa18243038b79065e0f241e580f71791186603280691796016c27184e917b62f345808f470c311aa6693847f07e61aa419f83bf06960e041f1834d0d3e3432703c5c50465350e6a18c4f0642386a6a1c31b0626313269cc5350aa1349e6938d391a860c6c7038d6902ea34aa703c0691ad23462693c06b00d2349c702cd691a29349e69c806b1c0a35a46934e0582ea350a701c54f1c033b0c1174d439ad2350a6fbc06b00ca08ec2bb4c6386320c7c6314d4380ca1aec5eb4d3980d601946b48d3917a62f5c18c84e917b134e66b48d39063a0c6c2748d429a7301ac69c832509d234f26f0cde11c760c9471e4de186420c8c7234d61862e0c7418d8e3e887b13240a0823316de10f26a3c693061934ee14980f49a5f31c41898c689a5b004477e4d2980420044296852b05f116262c481a69a4b00f412746a987121aa268fcc57062a313268ec4f5045d345e33a8ec116cd34360358cf399e604046474c499a1a351a08fc07f010a2ecc1a38bd4823b047c08e855c985f0e6c361447f80ca11fc1608df71ad20f145eb4ae98c163d1c7418f49000a03523c6c413098a10da37dc41708911abe6248c2e88ff34ec23f84830d5e0c6c57886d28dbf1b7c0b8817b09d2372236fcd8b02ea13a46cb46d385821b7a357c2c10f1a11fc03580691bca13a40ba8e0688ff11fc16086d31a2e2ba4357878d0df51abe18d86ae95d3345c034806b08f60b045748d1d062e378427381751c093476034806b08f637a427381751c15345e1608325063a0f1437dc09d00d6101c72246d38df6345c16086df09161b4a68bc2c10f1a01ac1608d13878a391a37dc2c1062e0c7418d86fb078a38fa37dc31b058211fc574831d0d5f1abc726447f8df611fc18e86af1a89343627381751a5933b6760823288ff1bec03580691a2a05e469e447b88fe142c23d46fb8df601a40358d1519d313a40ba8d268df7358418b86fb00652bc674d85528df70084008852d0a560be454e403389d2138c03480331a2605d4692403389d20cfc1a6834b0aee33a4019809d003a03d40ba8c87020233b2019c06900b6343c68b8c8315e20d5401986fb035a024237dc0691a3a345c04f801f0346115c68681b1095e1bea674c06900b60a4c68f8d0f1a2e320c57883550066024408081b119d20a0c6864d1f9a3e05d46974d1f9a3e05d46944d1f88b207c41ae809f003e0b3c26c84a3095e06940ba8d1e9bef0b043c64df3863638b2314c021002218a25ccc06b00d237440bc8b9909d238b25c8c445172132ae08280ff1955379e298857e9b130cec223478d87760ebc3c64d8196fe0cba6bdc381077935b6167832e8d3f027434f4d69803a00440634d61813a01942b3840505d1357633a8d519d8208b26a7c13f09a9352e5db8d49976604045e44bb7820a03fc5db4d3b85820f12677c1f103c631642728c3e8b6b10542da477989921de2163c29504260b1a675c54504be0faa66fc36306ed335e1cd8d508e9f0b2c3a74cd19b1205ec6e34cc582de05c46224bab96de08b2556c29904b91aee35d83af0d850b0635782c1155a1b0c35a80691bda05e40ba8e4d09d23832556c2c10d862ab45d54c6f8b0a0b9a5d5c6b500ce01a46ae817902ea35a42748d60955b1b0c1cd82c10d6a01a40358de702f205d472584e91c111ad6035806700ca31d45f9839b18dd1abe04e84068d53007400880ca8d4b159c75842c18582156c04e8069080e375c16086a5013a101c2ad806b09c638ac22c8e368d4b0b0424e86d285830e9c04e86a50d9e1aa435a840705820a6434e8eb68583385414d86af05220b02367c54507d51a961d386a50d9e1aa412f86b48df31a742c146cf8d9e14f420686391cc63e5c2bf46cf846a2eaa352c559074e331435a825f0d521a9429e86cf0db31a742bf46cf80d601a4266847f0da6056426786d904262ab437c86cf0912363234ec25b0d39331635286b504be1aa410c853d00ca331475b86970d323b042ec822d047a05c40b98c4982de3122662c29905362ec4357463d9d4e18f2652c4551795328e17883be97630a4416146f9827604fc37c4bad9a5a2f340bc8d0e9757004400f8fb304c12e8e0ba81711b252e8620b847c973b05c46cf4b9980d601946278b9582ea37da5c8c011003e053a2dac53f0b6a3afa5c6c3631d7e103431386388f3b15cc3ce4b8b8a2e146c0994b83835606941108b7785260a225bac10901b92d7e2368b048c33079c7a4458b9d92059226cc33109b2162c30c40ed8796)) (q (ReplayFast.packedGroup 6 0x8ca01fc3e101ca0fbc19b8567030e023402d833f007e1c7427f850b0aee0a540e4844b017a235a38ec5670e3a14ac2bb8b09039206ac225844d0402146420b849f08d60ef44088827104a336440f471d8ede159c54f8811104e208c414881f098a14d432640bd8a4e26a44d68ce112b900fe02d87750ede0cfc38e834307de0cdc2b38187007e13fc2858577052a07140e4844b017a0efc09c80c51a3234ac0b78d0482730ed41d4899c817b0ca451385450a86326c3c5403f8eea1dbc38e808d15f21a542b3803f0a5615dc14a81c90896113428c8417093e09741318715077a02f40628d32817b33043eb403f8ede0f842b3813919ca02343b78a9f15f204e43ba871d0d2a06b42fe80c5007e2c240d5809f005e02f412e8263077a34ca01fc0c5154a2a6454e8a5f150e2a4401f805f03de0ff40484ce58652061c046876f153e289e63488d511ba238c64d8491144d2a7e294857716122a7c0e281ab093a312610084ea8273084c09c4a9f961206ac214809f0a3a02f40174775825207f40d54139852a04e23b7c017002a06ac05080f48e3b02cc0664715876a0edc1d489d28cbb0ed41d4881284b720a41d8881e82730774091814e80b70d0c1f78567030e02340d6829301e60a142bb8cdb0a5614a428f83290022033419f825b0eea04e4035806900b619740628aa515322a745488a9f007e07bc1ad80908cbb031452f425b8e1e1c646248c690e3a1c5420984b707f6096c32e41398ef61dbc09c87878a62131451247758eea1e1c06283fb154933862628a3899b7064c07880a299b3133c7244af983fe2be4085801d0145334647b88fb1997148c64fc4c5193d3306241849f0fb21f543e387c5099e2d4a657c37909f608ba64fc4131509288e10d8a2294f314940628a78993b12dc27c841304f2234264dc8e1098a2372513c8e311c223742a98413144e12da3c5c52511c2231c46c88df1176087c1b1878a98d30edc3ec4c498e32131438e44d986b21362562c53d15891ba624686e889a7146426940e7810e039a5e9cd611bc11e5626287948e870fbc3a143d786ce0f5a308c1ed0c21182603186088bdf14842f7412b82562f4a11dc10d047510ee262843a96eb02e45ba4633822618ca158c5670ad203ec015856505623bb40858036839b11940e64691821a1a42260c1fd098131161698392988313dc1ea4c3587ca146c7454c338102020c5174c2f8402028a5f6c141037d2f9e33b854e97b704840b24bd5891204f42648ac2967307dc0b54749805200540a7400196720004003874889a70a24147829309a52f4e1208168979b04840b44bc98a3211f25e1c51b04b12e462a3841708ed2aee0628aba81cf01940734abd86d20f9253bc10d019d28c628e82d7084600ba37fc5310dfd0ade15b82b505223a2a3b5c4670095134609484d08d3f33440ba8bcc84770f7c20241e3884a0ce422341cd8a16140c28885171d9207dc0b34139876e0ec43b540338476019c03281e3027207340198317157a28c42bb806707de1a7c1a58c9d02023532518c34f062e2af45e140338066078c03380651792078c11d806500ce28c409c86228477078c0e6803300ce019453b8317047601940338bc894ef078c0e68033172229da5e4c105176929de03281e300ce00cc53b823b17692e4618e8bc900ce0d3418e8b91020a327a5c8c067069a01a42748b9117a605c40bd8d5697a7019c0828c9a9793019c0348d5b1aca13a40ba8d5e9787019c03281390aed2af60338d29157908ee11d80ff17b9165e1f8839285830d941bb41e383c60f140e6859705811bfe2a686731cc615fa36fc57f1cca154235ac14908951a862968529077918a61a0857688070fbc07b42ff820a03fc65741e3839a078c18d8033063a0bfc6b0834d020a336a17fc1e3039a0c5c18d806909d20bfc37f81751bbd0bfe0e681e3063600cc061809d069a0bfc55184030d860e7c0828cd885ff01a431486de83c7078c61781cc83c707340f182ff0d85078e03280330d4207340f18c77062a319c1a681051785078e03480651856029c04e84e9188a078c56c839f080e1ad25ccc50d0a360972580c39f01a929de08280328477027400e80111a763bf20e6c1cd00660274035801d04762c0453b8df707de03dc6554a7780d6041453b4b0180d60d341a78df70a5a14a45c083210c830ef45c7423b839a00cc0358069160208ec32084e900d605d40828cca84772c04019806b00d208ec320c105198108ee0e6806b173205d40b881790476382c0e78db6847715d42b9806b00ca08ec3208bc91b292c060e68b0100652f360b88d948c8300443204bc9813e19c410a4b0180223bf407f809d00d601a400e81d3052603d46b981711af10736032806b006607340828bbf00ca01ac0088efd035a2f245808c3897930194035806717da029c06a85b11ea601a4613809d003a07a408d8fad04d603d407f8c009603004477e806900d601946138b01038e304c5acc16f18852c060088fcc839b073401947859d321cc628b83928d93131c512447f85e218620e6c06b00ca1aec63683c505820fcc1df80c307e20fd4364836907c6047e19f8392806701ac032847f1a4e00cc08f81cd160201ac034806700ca3e243988c2517d631a41cf845502ee3104273847b0f091cc67c48065003a004418a80c717b1) (ReplayFast.packedGroup 6 0x3116282857695572aac2b54c418522088415082888d6b0b8416986b496e30edc553c0c51691292610c8aa693d729244f54b4989e6349a5a0c4cf11bd2aa6267898c954f04d41164a8599fa040464c4a7f882e12642244a6b86e203cc1f24a498766272a511c49d155128562938a2493e72a9c1be49e78ad20884210401f8682007a4dec4c50af100ee266898c803f007c149803b137a042c4f349bd852626f4143401f852600ec00f89e79d1626f6283876e803f007c07b802b1dd919461498569042607540ec83490ca23bb4283802b051a063e143810b01ed007e1f7801f0a561dba049ca4d012605140ea401f80760a4c0c783430022007c5b849a3882613144ccce81086d265e10c8d5c831f00ec149808d07de30d40788a4d031d26562628b7c9327326c5be88e281272934017809303b1263620984c5169125d6665871a92cf0fc419f838d06d60da477648d387e214b43b7c56914911d96046802f018e31123adc3bb102d17d61fd89fe8a5f0a5432441c5872604c605980c6823f14842918912813f0da41f883e5013e02cc08f409f86d20fc41f2871d0ede0cdc2968567011a027c584852f024604c45418e8701ca061c1948577038a1d9446985f51996270c4cf83bb1446258a2fac9c71346259c51785f50cee1d6a469c8e1199623723b2c3f10a8602bc2758555067e0e323adc54f0aa212441d98a068e3b159c32cc3f10a5a2922325c0330ec918c6019875a8bef03ac51744ef8be229aa25cc0c3045d12de10c823080430084776445b8762279a1ebc3a914110e96072898684ef09a4579403f80560064065403b807e0e9401d8276817b1054299866b1a3d00ee2938187065200ec05e8c9f07ae116c4be80eb145e17dc2dc8a6688b700ec05e8329030e149c64f83d70652061c2938c9f018a192c1b2832908b6296c4ca445b830e0ca43188483093a26444b884150a72133c22d8ce087af12dc3ba8e91030e0ca44f78989018a0f5c5098f9109da178c24185ab08f6338450743d79312061c1948631093a283c6708a7f0cb102f601d8187065212e405e897f01d628bc2fb85b907ad02f601d84b9096e1dd40c384ef0652031432583651d2226644c980bd0cea0c34241848508f6265a05ec5271d82187c2bc8cc1017913be0c383290c620d9406284ef0c9703ac4c38eaf145d13be27789928c6312dc27581f51a5113be241849d132e25d409f841105ca10e41bd85b30c9512e625b87751d22061c4c689f31422031425c8a1909da120c242847b142913b67c88ec3061912e610d822f0bba3d9432a8299053626f44a882950426097c15f44b7840234a213bc3a5007e00ec13b4137826e13b427784b716820f5209bc399150a18ac620403b8a561dd474881ad1a52077c1008eed0056006417082d3019a39dc22581cb03920d042bb813705d23d1408b8fe70076024213bc775030e0ca466885250e3a234c64f88d1120e03ac4c386310c6a16ac2e38ce104ee09e478f890f053213e410b88c30a8e12e412e857d0d2a03245888cf891a7234c4858d2d01d618d42e38277193634de14c8d35852a3eba38ec525073218ac6968c9f0e3a234407589069a5b234c48580eb130d34a60d5802d1dd90f5e1eb89ea95232a4434c4109821202e407b4d278aa232be33a8ec10c3e32ba690ce571d5a2b0268fc6750a9d345e2ef8a1894b7289c1b283b714b52f9e5f386589a1b15e42af86751d4e34742a74cef8936105c5544ce9876a29745134619893618622efce75144d116e32c86210bbe0dec1bc831308b5276651389d89553150c23b4a8d8bba08b24f2c3f707f62792516cced0ce9289e1b287328b6b0d944c38ead06ed147e1fb8d46874b00fc2da83411dda0b4c17081c3089600ac00c80cd01a20a4c2b48187065219242bb84e90a3e39dc51383a5193e2c445468a2d02fe2aa2513ca2719a133961a086488b6b00fc0cb82930ad20d0c0ee85b515f314ac31445b5853e3bb21d2c9c1135a26f44d180c507ee0b9469b429f8032053a068c293032602341098eed004203441a0856901463a1c152850716ed034614282c2807f0fbc01f83e506c21414286851715f203441f785671d0e235c67285270ace0fbc3ba8337030e0ca42bb81c9074a39f414f848119d2327c293897d13ee27241fd83af0b6933a664f89e699cb159c1f78e8713593366180845a8273127c22440d1807e2be41f783e506e2145c28280d102723362670c415099e12e22dac21b0b6904e619b808d02722a7404f812307491296731855d0af612942bf41398ace0fbc74381870652149464f89b3018a04e41fd8eb5158133661f78567030e0ca42bb829503920e942928c9f11b932760628ac095970b9474b40d1807e2be41f783e5193a146c286850506c20fbc2b38577052a1dd406843a5867e112a04fc1ab013e00ba068c967136e2b2c1d483fb018a14ec14c829b06f224c430e825d0c4e03441d24cc188660dea64ec50507de159c74388e095f30fbc1f285050ace2922565cabb136d2a7e1d68a9e954b345c72e46258c4a17145b34a9f843203147008e5c953b0bd454cc14708952a4633b830c950f13e4117499d8a42149447e48278af219d4186478b80be2b2a37fc4550dfd1c762b585610b8e16ac64e470d80661c321f0c3b5076e277a05ec0c50465016e062837d168a))) (q (q (ReplayFast.packedGroup 6 0x23e42918329155104de29485690442151428e40d18382229422d80cd03820ca444c852701a227d44fd84c5116d03460e080d10042023409b8eed005a00ac42d83411206141c559485b85220284151820101ee0a2a09bc1c101a20a4406680211d22023419483411dda2acc01682e10a0e13fc48182a3050e0a240c384d101ca120442d88ef098e04da481c2910146069415282868ca3131c2bc40d181a2194244cc0cd133a23f447b88e5077612444ca485b9132216c44d48ef93de216c4f8445b8382116c452c52b06823bb43b786b490b714c4262848517ce326a22dc0cd10b6070422d84c50a4e0ca445289f5116f15ec2dc8e5713d922ae110828e914b1314450c5310a4e157c33b84930a9d22561d889e888b7033442d89fb08b6131c00f889888b714c422d8a1490b7033446b4721899215e2310c01f1351177e02b82f8874b133c29c857e819b070400f89a9003e0e940e080cd0a4a0ca431080c50bbe2254390885b099205042af83991d4e18ac1188219144e254242dc32910b51c8650883291a42281a2efc621018a0ca429285df0e4222dc2648d168bbf177c50f40cd874a0ca40e0801f0a4a18840628eed005a00ac00c82d302a203344e088a1099205041cc8d030c560b944ec48a1818a216e4568d2111491c8629288ef14b622b2310c5250652242c488885b06ca13241cc862b1f3a0f3a2efca5b14210e9600f81c113521c8400f83a50382031429283290bbe13144c6855f099a133c753862119823a4419489031dda0b84511889119d222aa2efc5251d220ca42ef8eed05c22284263855f07323a9c2d18c9b135a133454384b0935b288c5078ce913b922864548d211141177e29288b31426131c2ef49318282268a390cb710749179e2638880874b070474883a5003e24c44d689af0a4a0ca42af898d0bae13342f3834115661c843cac4ff0a0611da2f3c4830bce1e545ea884e9263149419489ad0abe0e64310862b1352353449845e789061e54476849d11e10e960e08329136e0a4400f89ad135e104c2928c9f0abe0e640c385d70c5634f429885e711d20e9474549b78a4a26bc262855f0bae34f446a45e78a4a085c2f3836511d126be29281c10652007c4d683990c5626a4498c90706ca24c41e749ad8c3226a635a8eec92630ffc48048f3968e0df244ac221158e0a842a2825f09a20952442c3fb0afd16362c6867290af0eac4494787843215042ae4619898a131c42b4581877e0caa252c415099e33620e0c4a507de07042958ab3003e0ca42c088d7135a21ec29384c70ac216ac64d89ab067e18622c0c3ef038214ac55984a5003e26bc4d6887b0b02266a3bdc44d08920bd45344581898e082e298864c838312941f7801f065216042948ab311ae26b44d4887b0a4e13240a0856b134626342e185c509061334275820b03820414119470f91322aa444d4581803e1294387852707de023419487870b0222143bd89fc910b0ca44f58527098e15ac2e2845b0282327c4d18187092208b410c88848b03149c2c089f913fa132444a45818a4e0fbc04683290b021dee4fd877b135e050464f898d0522268c0c384cd199630d22c0c5270b0122164cd8ac712691e1e44c889d113e22143c3489589262df2387c329094a0fbc046870f11ae0a445598cd10a0a141c0c383e5050e03c415180a2910b227c394c3b1112918761d888f2896b16ec1fd840c894b0fbc25a852b1566338456480c50652129430e83ef0a562acc19480c51a761ca410c8885136e189456048858a4a131c2b5857b0ac217142d985ab04622b0464d813514fe26d2394c525126224a426387288c3b14944e389a5098e0ed42b5857b0ac217142d985ab06f2326c27d89c519f208c2252c0c5003e0fbc2958ab3110a221c292887d1a760d8c29d83fb1582218430e85b304321292564c01f07de338425a852b1566149419488d5109a238447184c70af615842d985ab1936237c30c82e3159134ee24f85451a4f0efc25e4ce196e2007c1f784b50a562acc292884d11c2131c1db8b7d092e2352590c5251641332e24180f11d4a13aa4cbc1410d93265c72e45818a621b2225ac01f096a16045b880c50a4a0fbc67088ef0ad222dc665888499c315a450f8ccb138123be0a084c91a4d160600f84b50b0223bc29284c50abe3a9c0628915827e08ca481c89305ca0ed41be48ef818a14941f78ce1098e13d62af8ea7027608ca218c233045e13ec27a837b0862153a2c0c01f16e212d629284b510b62444264855f0c4223bc1728e97120512d669d858109691c862678569122a332c46f4581898a14941f78569011a0ca42c08c9f131a157c0c384cd0bae18846a682910c9230d439088f101e21e547528ed69a9b23541728ac99d2e236238cc5291565160626285250abe19dc2eb8d3d117a0edc72e44b5865214941f78569011a1c6442b88c311ba131c29e829115661924282850712260f9407885790ac23a9434b85ab1a9a133425a8ac90b01353629284eb090623ac1dc8b7c9a7f146c1474915899e245269dc3290fa613142928c9f0abe061c2eb8ac71a76125446a4d3d89221e5269dc52513461e5409e884e9a5b0504694c2190459349e703856a99fb15842d58c9a99f304d453f4ce18ad222044598ccb85221922660c14104651ad601680190d69326e20a84cf0961) (ReplayFast.packedGroup 6 0xedc49f4ad18a1a12e2566c547146a1472564c4af09b1287e50f8a0695570eec4b54aa98276135205dc259017614720d1c4ad09ba068a548c419095a3f2c2244a3584462a4205ec5210179222e394888a943f28d450f4a91844a00ba543c20502cd2656298899494e7101c534c0a109c11b7e29886de94b7375c62a81751bf525a64b4829b126528e66ea8da302e2314a470cb4111c128d60bd816f1841289e62b8dfd02ea3762512c36707fe3afa510c3f3113d24462938a38914322844a4465d8cba244250fcdc5174630fa000c063000125e602a80ca92bb257414d89268d3325e41ff897a8bb3176434c4a15816a02dc28e48a7914e37140bc8c3e94232cbc18644ef87ee13ba43cc26910f1229e0bb81811841227e5488de68ccf0a8c3334887910e0eb4402488b913e20a2394c72907720eb4445489f903a0eac4194857913e215c453401f8282007a504cd8f1b5212bc6d044b1882612c2503cc0d1b0e05d46c949fd8a8e11e24fcc26107d524c6498839893db0bac1c949eb89f60f422d0c5a1086d1a8e351867293270ec44c949e987ee20ea1b2c62b06c916862d285a093cf1324262889c93b3189c33949c58a8612741f5462d8a760d9c1ff862d0b05270e1fb83fb1055270620984b2936f04fc6948b6f159926d65d58acc935f056422e49ad8d0e012a4d1c523134526ae02680ca935308142c5499d9d32015c0a44911922220424cace670aa1264e29a8a20931b15e453644ef89de0f3a498c62b07a124461d7881e92170efc2b1490584860a1a481c5790d2e15fa47dc20502c923be091864a91c73a6c2a8436586ca0f4245bc52b082e2b42452c365165522861da893e9133226447883b511f92266634861c910f0eec4cd471584520a1a12dc71504b5220e73e847a90f30374129485b8f960ebc3e747a187f60fdc47f47658a422df238ec2890516022c114470f8112022c145470d87620eec4094229844e08a401746f1883a04ca377c5271cfd1b9e77683528c9707d40d2463187ea13bc72b462f874e0e520e2c36109f607122fac535076628522f3c217045916e62868381097916ae1ff8de6897339f423e41c589720e4a068c13b1a5100862b4802f044e28c200fc30d1cda19d427c8d508023007c00885d71019004600f80110041024e1fb85f4804300841f88eed005a00ac00c82df0ec9004600f83ed01260da41f2852d0bae1dbc06885e7003e0da41f683e50a5a024c2b48577050203c4535808d0b5607142a1831104160044179870d1461071600f809306d2175c2d583ed07ca034419488dd0a462d044c64011838a004405145ab8a4e007c1b483ed07ca14b404985690aee0a04078808d065215842d585b9093a150c28e8311081e12c4266847b151613aa2dcc01f0bae0cfc194852706d215842d585790c760fb41c683a7081a326c1fd89b48417127426f847b023f07dc27540d187da0da424f82f1089a03440e2409f9d4e1e82049c01f07e214b43b7820b013e024c42e84c7121a0ca44d4811f073218ac72b89048843151c211851c813f007c10580930c5e16e429384c50abe3a9c2bc863b013e0cfc1f8838d0726030c21083a71da910865b38952813f149c26282210bae15a429683291dda108404f462f803e234c293820b01260ca44d48a131166131c1cc862b1cae2822105c01f11a6082a310ce8b051207fc0d2420b8416024c4d486190c5e0ca400f89a90c4214842af86770a42259c1d38b7d0922397445e462f8652007c2eb820b012626a430c86210a4226342968eed05be279c5a046218a420e6431589071cae2402105c01f0416175e29683f1156516ee2908a248917148451a420b803e082c04984c507e216e419f848a8b730dac776448b8a42157c753838d07260e9c0618d1d1429082e049801f0a5a0fc43b7820a87f31464143420b865226a42f385210af616e410589d51cae2742049c01f0a5a0fb455980928383030c5b3409f99fa2712049c09f11c6007c1b483ed07ca0cdc04f81c114d602341fc864b01250fe619482f10a4e168c44389c5098e33f204fc1c1003e027c178836907da18bc1c6409381e20a4c66d8092813f070400f82f10b460da41f6839301860e341d383e501e2039404684c7013e21e437786f111063b1c24586750cf619f42df85a70b76041c43e840d01460fe472781df0f2d027e00f836907da0f9419b80f114d60234149809f0c62024a2d1c41709323a6221dc31108f507060e085a311c618842628527110e26940a0855f0af624c42eb85bb08760c7c20683fb137118864e185a38382007c2d185e70c4214841f683690abe175c317838d05c610d421d8491028221e2317c521074e1b9a310c20b133d179e26285e68b47235446e84910a420eec4c942e184420aac14341c18e3a007a068c3ed06d2033602b80530725007e0e08621003d00ee1fb862f0d32299c76280e514e5007e066803b11f607044fc85a3003e22740a084c90a4e3bb416f82e1026e03422d1c0cd007627e400f88fb13fa227422dc4c91141034655589468077070400f89a901a215a422d803b003e034406681c11d223bb401682df05c204dc2d1849d0a86288c23e84df02c9168e29383290e1e131c1cc85a3193626aa22dc29119c900ee06680d1038223dc2918e9106523bb4170845b0076288a22dc0cd11ee)) (q (ReplayFast.packedGroup 6 0x3d1c184830502060e5c18a8bc717e22fac1c482f8801b2efc031808d00fa022c0448c0f0e7a038c3a68bbd001a2f745f18bf317de0f2c1ad82cf065e07ac03685ac801b1cf4071874d001a0224602808702022f12006c44f011a009c009808b01120d6c1cf800d180630ec13781eb01b20c241658c6505f22cfc3b640d981120234601808b1876021c5e086071ea6046460a860301c100362278bd10c12182c741839f011602245fc80ab01b20a6c0064bd1889e18247a3835b00c601f40f58f488e9b113c046808918b62ffc5de8be90e9a317a5dec099080d1d36167835507963604304473d8112022c455848319d62ef45e8874d092a1cf25e8c013004a053c04580890eba1c2c09f8c08977b021c5de8023002604140638bd0987b03b43664c0f8e4a1e94009808b004a022461e88ab0eb2053c09f8c0f18132fd41378c08987b1e9400980250e721d840768759029e0a6c09f8c0e81db022c04480ec8517022c0448293051503b6148828a801b022c0448bf917c630f4304800d01d9102604c84089803026c04c808b0112090c15b4bbf811230040438101177d31ae6398453184d30e6738808b187202346358c73095e1eb467787a6945b124c09f8a2d061908ae016802b045539d61e28ab48e630fc41788730936f13144db4e7380560dbc6fac86d1bea0f8a738c08b011a196a54cc2f7153139be20e81451505073658d81cd097d39b60e38f4e9ccf14b43e28e65818a1f82730c6451cbb354427c843888f32a2c23c4aef89d22bba72cc5290a5a096a637cc6f0b3527ee09f89fa963b14dc58e8d289ca713e4116407980f20e72728c19b158d272646480eb11d1215e2088b3087af14a429688990a56215c0a083d713f50f861f089c89c9f14ac296861a9c93137c2754e478a5a372e3e780c5103d366610d818904f1364620f84be9b1b04fc50849af8a8226ba1edcd69167213aa16fc2df07b63bb265aca15005d02ee12a8259021e02ec06e4a7790da29dc1f1424d849a0592357c3f105e20e322cac29b0a6e123435785950619306e0868cb48d5f05646c8422f845e1abc60d422f845e05d40b88d98845f36340bd8dca843b087411745898ade07542c4401f8a62132400f4e4386d235ca71fc52d0ace0fb42bb4de787ee379a71ec53507ea3a7243ac875027e212a71dc0550719337e66f83631d5109ce14d821f04e533a620f8ce89c6f02cc05b83e49c4b136c3cc4c2f811630ba489c1051225383e70784551b9938264b2829b125d381e10081aa9bd70fc41ca4de38a4a15e267dccfb1bc611446f54cfb88aa114c7214ca981fe04146544b2396461d0267bce7d003239da653cc93020233da489c0ff194d1dce64b810119f51c4e09d813d12251bd638986f502821dca397c72f014538160b5816704963b22700cc1b063636da06ac0ab01a937f61e480f69bf70ac408a4df7843e09d26fac10d01e9054602b802f05de05426f0c3fb0f9d04a609481fd02c92a4e0b580a1152519b633680de9b570fec402423f80be018411f4d73867621b26b4c20502d5359e06184ec82a3015c0a84ce382c205222bfc533099e15fa55ec41f08f128fe15482c48d3716a434d46ff875a35cc52b46d388b2114c71646c39d9205a235dc12b009626b4016824b02d10e761aa82cf0605056e20c84be823b0fb455e40679baa08e4709403380ce00cc069c54b078901ae20f8a3e80cf35a404e840700d601a403380330a4214c435d8a570ce6398c36183fb1f0a39146f68d6719c636ac0f7839d0dfe029c069811d02b500ce01983fb0da528be7c880ff145d36f619484469b5701a40338ded0472359a64ec3c5071d15462a886750c3e32726c9c0eb1f711d8e0628b66806700cc3b14d91843e08f26c7c4cd0dbd1bfe22c86fe8abb086c2ae4ac39842116462749c1898a191432b8ac3138204d40c381d49af3084c2754d738cea187c66f4a33852628ca398c7310895359651f819b07f112c626284b0938313144e04435898a10d2073c11301cd2ad61f68ab49ac3017c7964ae980be2ba2390c5230e4127ce29289f29abf03147c846938d26154a6aec3f71d6d356e25f84c1090131de043808d06a5319e044808d07d12d1e5e98c67168e31da6a6c2470a3934f620d82ef1d3111ce239851c9657151c23e48a196562282672cdab19ca36f2690c36906da39a268ec41d028a112268bc1db03ba112c107841d083206aa593c1db03ba083c0d544b383122aa459384b282a706a40a981169a070bbc1b5839299fb0bc42d14ce989b612fa634c18718d13326044808b1d152aae0468aaa996b044c14441b184d238ca0d7c1b1035e06dc66441b1996a06c46c84ce58afa36e22c4c1a9006e16240ab4ce18136085266dc40707cd33660fa81fb097d2a4620c8a90999b37d466681b71b352a462248a9119a3015c74c499d814208520a9ceef02a606c40d341258a3204944ce41bd831206f243fc02910fd2aae169802e8b9f0edc5554005800a173a665c0a701a9330610981dc993f07fc0d545898aca3ba42c4418d895e063257ecafd006d1a3612c868d04a92cae1dd8b2a9937314c6fc81751ba931a626684be987f080c0b34c35840e13825f3c0a1080d2eae20c8a75095a048c0d14ba398ea38340ba8dec96fb0fdc4954b47862a31b25a0ce131c6215f471a4b2b926a) (ReplayFast.packedGroup 6 0x185200ec529042609a400e403189d22d0a00ec0b900620074296821313561ae430b86a116d102e6294852d042609a405c80c90d7102e60828a6e806302e427484e70a0613fc018844f08ee15c42958e7d062200b400c814f15f603040e3835281832c3c2b981db15d607b41a18b03059a2b22018c4e90062139c2958529041e0304589816716162c3c016804b15fe114411c40c1817213a401884e7041e084c06081d10386181c0258277171218245d78b2916862e4c11a82cb06ba184422c860c84ef14ac29484ab0473278c24989dc81832c2c0bc8ae6817313a4109834d0bf6070c13b8b0a803b007429680c8803b0074011802909fe141c2948505041e084c13486b90172030455b80a30216095c5b081651cce08e458b40b98a52084c13486b9017203fc56946b98a5209a454b46179c8e14a4296861707520ec447e46178a5614a429683a9076227ea2d6c10b018112ae255845308aa2e5a255cb2d08a22c7a13bc52902fe09da018c617006212ac5c48b81063a161c52544ab80623b3c294852d077a16b425545fb8a5615cc29681db0c0e177a2d6c5290a5a096c5c7831d14a512ae52c8b9306362e9a018c5870c2e00c47d88a4a806300c419282130b5900c62c386170a0615cc1078213035a2e2452c86091c9e12ac273805d067e005c009803100ae2a045d78b9f088e17ec0ed83590356024415681f316f5185e294821304d2185c1918b6c8c2f084c2c386158a5209a452246098a52098c5b64607805a00643ce45ad8a5214b413483c716d115ee2c38a5889570144727448589b62af2218cad915d20c0e005830282e705cc6d38dd902e2315a0b9c43102f205cc60644319b0e05fc6104409851a042c14343a1914e289a199c12502950ae62c380e0845f10140de80a282fb0ae425e83a1077d04665d6811917b205d468d4119823205dc5e540e1845e05f40708333045e05f40708c0a8743101c200810d1c8505f6117817d02fe05cc60f433382ee301a17fccd909ba13aa15cc50d08020ade203810d1ae50ace1b183ad06f1032e06286ee801b0034353407785fe329a006c00d00ee0a2c36884910d7901de009802301960acc360800d0a42022c38480770da2121436b8ce90dba12ac2bc857b0dde157c33a85b30436086475384310e821cb4119816d0de90ace00680130046032c73886c10a421b7403b87091ce2026c0438089095e12ac542855f1d4e08cc09a8a7f09c101de0468087011201dc67a428b87e20bc463b41bd813202340448cda823305e40c08d0e801b009c73e800c80fb0a44664401b8a1e146423b400d801a01f400d86b881db2d54673401b890633ac366801b0132026c2418ceb0e5e004c0458025011203b415b850f07d60aec08c814901c305e40c0817f1b0901f6006817902fe01f43ac87610e4a022462080ed0e720a6410c853d0c2901f6006817f030201f206cc36707a101f63b0807d0f5a2ccc06c84c70e3e1c0a06cc07d0f5a1c7c0de870280fb022c73887a5091233a43d4400d801a01f424180e119d63bec3af80130046031c012809b02ce03620b6c08b0112088414640e1801a1ea4247876881b3021c0448bb7194a0932006c00d00fa120c20b8b2b01b2120c2738b9081b33bec2a380870046022c04484830b4629fc59e871f03b215bc3b083eb1f52090445b85b90d82352203ec00d0906036403e809b0132006c0b682b305161cbc07042b382da338401280ed09ae03820b6c6cd0136026400d872f1742150c3b0407d81b20034241807d0136004c04580250112085461e86cd05723a2c0a48519089101f606c8efb01160224241807d0d9a0a2c14682bb02da143c1f587a880fb003477d8e7101361d84159807d09c205b461c42b3890627e206ccefb01b109366558cf28233021c045811881b30acc126800d1ce2021c0448c3502da30e406c8177177204045fd42b3849a026c012848302ca038604d80990116022407082b6849b09343b0800d1ce2026c24182b309c213aa0b6c09b001a39c4270802502da0ccc63542b381360aca199c45501b10ace20b854308fa2f6c37d424d810e022c076814d052a076208cc29303b103862878bc8801b3bec070800d090604643d48ceb0ebd0466070848309121e94675875c81c300345df80d908aa1b5a06cc09b004a05b404c808b011230745fb80d909c2038c28c82b7184630f4147826f0e75036604d802502da0234614808b01c230c422884570f4d01f6285850f013600940b680990116022415b828f00fa038c06c873681c7023404584ac81b31e9c3aa84550536308a03ec0e3013600940b6808b0946138403e80d901c2115439a829b0ea1038660e84af1861036661b84af18c101f604d802502da023462d8bef185233ec11c8734801b026c04c808b0112003403e850f0a8e0ada03ec0d9081201f40068299177e026c04c801301160094044848301c2146415b811919d60fac0a782b318020a3410a824d073e1b1a126cc19185a05bc62341198f220e6c1d0839f0df10386006809b004a120c23e824d090611f40068c0107d60364204879f07ee315206cc00d053202340448483167e2ef4199850d0a2e146c23e8c0107d61e443bf8abb0e4901f604c840700fa026401180dc80fb113c5df808d010e009c009808917ba2ed45f98bef07960d6c167832f0c2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c65a4a6f946a3532530c70d10391e963d28b7f0739297e0cd815a94ab0cec3cc4a4f891210e2525c6af0a2e2a0a1b2c0eb1abe102c1b285dc948b2d143594a2791b603ac4634a018a6e380a4fdc5211a1927b61db86b293d7041407f8cb093b314cc246854e939f368c6fc816f1ba926d620a89ae8d730fdc35c46f9869a1be24d6c167163607dc0eb48a785260a547da88a69357008c0634931830e364248dc493092e267a35cc0eb0d711d5623282030ea922e645c80c51235186e02b84450c35208641080c50fa107be0f787c6922720a406287d891fb231c78f88ba914f29540eb4791843604fc3c841ef818a1fca0f5c1ef03d6370a44acb4504610e8e1b383ff0745221614d8f84904f14d41b383f50a9a27641d1445d8a721172412c3ab09691eb629d88848f530cdc73947a7892636322c4c5690b111e2e28b878a8f4b0d546b647518a061d423cfc5650a5d1e761f889ec82a73c240a9409584260252292c3ed149d13f629284fc8f2313144da478b86de2b423bfc4c917d91db614a8cc08843088c210476b85a20b6c1c9476987f6273a3b0c5210a4e24323afc0531d751d661ef8eec8eab14345e147518a16146428889ac8e9b080c0b547419fa2077239ec3f1077d1cee24f8cea8e73059c589841d08911cde1098fd119811cbe2a18cef17421bec1028bda8e5b058409944f989f208f2351c6a30a991c9607589308e1314844134409852a10221bec0c506f91c0e1f7833705da0d4a22ec415099e117237cc1dd03ae0a4c70346f587e20e3201fc389007d1a1e0418f12845708ac34346ef843608c236ec4c50abd1b5e12b825904060aea2b0c5211f4110de29385610ad616942e28e53086d1b4612a85171ae51b365978a568d8f0ec469c442988e210a47518b5c8d830da419d8a7707250ff61dd83fd15e11aee2348d688d733b1413ac6970be617c44f582748cbf03d407d810d07c507f61ac81fc807f015401f82f88c2f00a4016877b05f1185602a865e8c23209406287d48c1f02bc61a82868c1b0a5471f4347895a0d1c0ed4473827e11cc1194609876e122a303c13f04363d722dbc3f10c91163e483885517aa2422035c4db00d511de26e80a288eb0bcc2cb447396de10e2238c02b0032031a237c3b7112911b61fd8a0088cb143428d825688632a1c25f440984260afa184cc7518f215f462e40a98a8a2dd412b406980d202a2081c21b098a05046cc818917da040c11843058bc2034216ec19b095909de01784270342095619d84ac849714642858254848702cc07b42398fba0a6c3f741fd859a2b920afc25b1a6502a609084aa800302a411c80a90b0e2ecc0008181192d000613b85871766057c0008205193202a40bd8c8119123e24121415f8002081464c81fd190a020c0ef80a902be0b74648833f191a0b2c12542dd9932321404182cf0497113c1ae8587176601740bd8c8115ae323418b858f0609000603480a90b0e2ecc02e800114c2297c78a8c91010a0b746478355059e06040bd8c97081232046448c99160a2f6c120824b03ce113c232851d1e923d1c182831b062e324c646855b1af50b7603480010146009c0068c9708da012a054cc870c0e00342c38bb3000205e405442bb9d92059a13bc593191d090e1ae81e704863214041823919260c6c5e6824918fa0e6c2184243963608e611c8c82831b0b6402582dd088d043e20c844a81af0b443b540a99516320a04ec1ab16ee0692005c46f08e500165bb84d1051d000e0f6818c8003000c0008c830016325c0ba8004801700040bc8c82800f2c240d540038b0e2eca000c58701422ecc0008c9700062c1404e40038002325c2348c99000631f408781110152322a001c001192e11a464c846d191e0d740058007192a044c001400b8002325c050816502423204644800b093a098a005cbb3191205ec64382bb0005001e647839f1932113c11a80d70b6e183c1848007001635840f981ed08ee322a000cbb3014205fc6408c8917b60924121800118f902a62be8c948007000464b8bb30142000c11a8bdb013b32040bd800589d2321a001c001192e2ecc6458a6114be000c640817b190e32242728c99000a323c23686ba800b07cc1ae8005073e32540868c7f15b602046b0400595d21e2c0418007190a0c242278b1a8007000464b8bb3014204845af8b05191e113c2348c9906ba1d3c56b8c8c80032ecc64580a1000a326404e817f19022f6c5898277046a113c647831d000232540868c7f15b6140458a85b71d063234307859d00e2000c182835515c1027604e8bb2800b2ecc002809d8302321a002cbb3015231fc0868c9506be182464580a1013a026402e8a6114be05fc6408c8902422f6c0008b13046a092c1208c8f08e2147405f84ab191a3fbc58a80050b3109de05084751609000618e839f06b600040f981e51932139c64340a98c122ecc13b8c8f06ba18340544277976609dc306c1210c1909de3048bb301520d6413b40a98156020405080a88c132ecc0f681f303ce32146458c870c1218360bf8c808c133acc1568af488ef11dc642460789d2325a2fdc6871cf912ae16b8ad488ef04a41218c88847305bc0ba8239190110262718c9684ef0c4464842399e6a2eca0e8c91316e5071e149840881831ee406287ae803b161c00e40b9805a012a00ec01d0426) (ReplayFast.packedGroup 6 0x223e45c84c7111d22e6475885e911f223c45c88eb9092225610d88949173062459084f71485223e45c89f287c30f844478493092e27444cf84831af21334217488f8086124c24b8939111e23ac59586c8927f0bc422648c985da3a6237ccb1b0df10bde20b8ba105a212e2177c2ef05ed21be1788e988ef7028451546f982ce07dc0ea42f7882e0bdc46444319a3a113451d86f884b32c6c218411f82ce2a1c08f421194ca0dda0b0c51904b1010e38680d302c2152c10882690906010c12b886e8e6f3cd4767844c8b77123424b88188423120c02180d304ae1c341088b750ef603242dd834d00ed16ee12b870d089a3a6420e85bb1a6a05222ddc0c916ea013c03b425785e22ae4357421182c21c3406980430a56003424182570ef616ec17682f51d9e28d413682110e6e0974286849110fe3f2c563826d067e0d2c6fa86710802270c5d1473795622a1c6bc8148842314ac00684830892185c28b850b04ba3814543821109d516ee2268e990a32142c20e873704b9095e163800d090624fc17682f5146a095c285844902922ac42dd8252927f113474c81250a16095a437c0c91a661234308477b801a16ee15385ba8c3b1134176877a84b30494224425784b2187412b4737950e2c4c275461d956230fa0b0c54b0086168c53f8057082e151c295800d09060bc417683bd04b612e451a81611e6a2af4017826d0802285445b80bf1386350407f8d8289230a541a58b4a8087010c0bf4465891a283a175ca05158227da154c465057505fe24984971659010e02180c91236175c02180c90a8e246c39b82a9008612440a58f5909060bac2a583c50e1a259c242840110de363c0bf449185520a54545847115f912161b483ed14ed010e48d854b00860f841e38587090a052c39b82a9092208841488c1b0586139c0bf4491890a010c1f08a570cea3b04248861d1f221354588814101811cde0068483162a3924051448580860f8448d84831af2133469b899485d733a426d84851af21302021c54b008604ce1e28dea8087246c2a5800d0906175c1f882f305d60cfc1a68a351c4a04cc0a58043160a3272021c423008504ce14a8736808705844fe8043026523c6692815291d31b7c01748c98a5a2c1456648bd85560ab40514893880e04341f4486f892e1da230cc1d5156e0762184c6190fad05fe184817f19c91b7e71d838e87c3152c24b849307c112463e584910fa51ae629883f711c518763f884910ff10eb630e83ad0f9d1a1608980a28cab2dd412e45bb8552028a217c3fb07621b7a11fc2931ac9087e0e089df127e25dc291821f047e09d44ed860d16aa224c264839884eb0a6c6ae83f701d609d211fc1c1127e25dc478829b139a2aec4e9421f934a07062908801117a087c11f83a712da0704217860d16aa2a8c2ee80c316ce0e64264884e885f2d8414d86b883830a6c1d386b913aa23ac5aa8aa30bba07021afc3f7043214dc2908d5d0d0a351c34b842f1aa108fe52b86750ce617cc11f829b1bee2d54075865512b508fe52b86731cc619d44b8872110de18344b78d371ab9087e12d88bd14ae19cc73188c916be087c52b86730bd214dc14d823d0cea17cc139811b132a07c4562835f047e16ec39084c50d0d232645e8a570cea3b044b587631191223645280ff0d65195614d8a570cea17cc47486cd132e195409a8b5d11192d863d388e896bf22144e84b5d830e025245ec939117a24623b4c3f70ed12d5614d8e631eca3adc1f98b551bed1a161fb868496ab039408e443b825210ea45ec7a71179256e07589d4924b249414d895a968b0a542db4b3384420444086800504b92cbe084825c88f717ec23d4b2d891a2772317c2e3018618ba595c13b027a23aa594c5350ac12b265b78a4e806700cc564422f806608ba55ec03315790dc601983708ebf00cc3af4a6f806629ba30bc0330c2d11de0198476895700cc2554acd80662b32528c03314a105460198150963f00cc617471580661c52555c0331555199e0198666946b00cc51a4229806608a238ec0330e39008601980208ef700cc3bd4a31806628c245ac03311692b8e0198ae2949b00cc52646638066198a332c0330cc92c560198ea4814700cc051402f806600ba582c0331cb5193e32789ae951b03143e54787827e104410c878715192c0e20f8d5a833f14ac0cf850d1605067e0198d7301e229c419d83ef045e11dc0cf8456850b00cc6b98a7106760a14331845687f3066c1fc82dc960700cc73884191d622a3c12a82f5034209fc55e4277806635cc079827695130fb454440ad806602b24b6c3b112d92bae17586f493fb05844fe42cb85960b9a574ce291baa116471a4ae79b7231d40b88dec95370fb454d4ae582e2355a500c2191401019e0338d6295b72b6c6cf4ae18a860cf256dc4591b5128766c4851714e1278e0bd8c2a9353068474545158a2a287424a89e28a2b123c24489de8037146428785150a3611f44d4801a8f0b0bc41f8878495631074090844889632ac425840ed81da041407f8ca095af14b412d8ba695ab1bec17c489586fa031444a4ad380fe02146564ad185260a1a564ce5b07252af62b3851d06e30dc41b7802e92f32bb44bc844a956f013c0a74199884e066425f4a4f882204fc5274a97965e1532545c52d0c7d2a16148828680cb0044292404780ca)) (q (ReplayFast.packedGroup 6 0xbec1938b1d07590c9e21581c1061a19ec2d3854b0eca2264317832705ca232a2c7c199083e10ac2c7801f0c0e175c4278b1d0c5e21d2427c7a710bd181e00f830d0cea3b042a5888b025a13cc431458f8332107c26d8d89061a19d430f8721109e212442a82c10c5e21442eb884a8333163c14a86070aca2a2c18686751d82066409683ad8a960eb445086b8875b2dc44a04199852a181c2b28a8b04260c3433d85a90eca06641d686b8833310ac48484110b2a26bc46784cd0336066430c4765911e1ae446046078d4a141428187648b1f0c3433a85230af20c3433a8ec10992163c09686068b1f1324186867b0b5219d42f8861f109221642c78411135e175c2668851076e25b4446885492db29941f7830d0cea17cc6b9876501ca140c78f8ab31095257e1b487659b1229c42668a208c5f0c3433a85f316a631a4139458f861a19d42f986450b1e2c7442c85951095163e2158875085609cc78f818701ca03ac368813f0b1d181e2988849145a181c062885f0bae218a160c2e5058113c63b284f10c5e27ea278c52112da13c4598485785c6215a0cfce71033d1cb617889fc8847108c39644258a5a257a19cc42506712bae1b58aea833f15940cf47878a4e1e1a56bc52915ad2db606084c916212da618b8b8496c335746f3823f8532133411f4b5f899a13dc4d74a35862228d25aec265057d2d66044808d07cd0a26110865505112d1e2668dbc8a2b0d9c28a4b338d3e2b34609472d84461cb2279c0c509e632bc2a6458d861a163422e4b2f81d623fa596cda318a605ec6fc43478526066c1a34b2b855e384c7148b21925224941808e0896272cbc5bb490596362412581c4e3067e29d2160c3b905812bf673b817295a7138c4e546a38a6a1a8a566c69f16b2309a19ac62102160cd24e0c13d0fb9193e24484131382193a544c3b10fe900ce5448032958b05a45078ab0957703ac6ba4ab9890619a40924ab79e161b9a543c02705f231da071c0e30a2e319a121c6210486042e05081a5021529de1f984cd1439299628b8d8893330a1c15a810b850e042c745495f87e22a5216cc2d9009600b421281a2925324a414d895e8fbb148c4cc41a38346111a033c0670fb9283623484be895b0fec5064339867212b2530c40707c9122e263848a8b5b13ac10386610b5a028a4e5cb4717a6318c4e54001849a352c18b8ca9000204046784a4d892a22ca21dc4db1c4a10ec6744a3589b62c0a513c41d0895285673e8b46933f267c71949f7938627da507c1290d76056a4cdc99b14c127f637a828b160927de2008e4c93371c344cd49f387e20d4a4efc40113bd26566a1899488a7309c1898c2488a3114422984551c5d11466e884511bb5278e674815b0941277e3b48e30815b12fc22b808d015927564ea8cc5182e05d46cb49d59b92278c6c549d380aa0be24e8c3111a4927364e68c2a8e8b1d140ba89cd9bbe0c5c6f248ef838623ba258c4b10f19272e5e98d2e933f37cc62b499b875e20ca4cac9951c3d265e7178ddb08aa38e24cacc53062e38a24b8c0eb01f100ce398828b05e20fc468186e7009e00cc7378efc913b031444e496d8a9e1cbe33b872e86f713dc1bd48f38e620bc4737814700651fa620a84cf135d1f8617682f5005d1f1629b854f0cea3b045b380c312da2c7205ec70d017916860a2844a817b02f4406412d827e34a205ec125025a02f44ad87b0817b049409685530cea3b042d087e70a561f1455387e107e20bc42d181c50fd202f410d876f0fb516863e28413098a04fc2d0412d91e60494096496f8e6203024b6c1350e61099e0628802825b04b4133496b80e605a2133c5370a9a19d47608267109a256e263876484cf03443da412d825a04d429b854d0cea3b0469487c8825b152c1338a7f126a03241e38d330c2205646ea816906162ce409681d712af0d3422549358a96246e1e28a4a91fb056446f48f390120494262876491d704fc09e884c91cf0c5c62b482785b60e3238ec0230e3915761568b328a2b149c2ae41c18a9607020bfc17f0a290e8e29d83a28c2f0ec44134025804a185a472c3b11c790fe614983f88f530fbc3d448c98836232246ac08115a51e761b5879c8e73149c2bc40a984be02a2397c5230abd181e24986068e2b126c39741f783ee1ce230bc0170c2d1b061f786c08e1f1c3c38a48bf862200da45cc0ff11491c961b383ff0e4922560618a9a911f0edc45f42b3818a0aca444c0f1110e0f9c28d8c1a910f03c41f441c7949a070c0e3471d852600ac00a87150e3a064c07780a290d700441f3401b8a0e006a236c3f708d9219e51388fc8b7716ec43384c510d516ee26384c912ad049609285ba8bff0314479440381d609e2092c483024a11fc2014485890a2a8a201c91b092e010c2a581c10bae04921f0ce29063a314a108c48308fd04960928211092e266a108c125110e04941f08a7f026a168c17184970a62295c108867509f63b0411688d4824b0f8453f81350086148424b8403024a272c44485ff126a34a447245ff898e1782201c3e10b46120c14a82131af2137c1a681d903221242092c3e114fe168c02b8483024a0edc24183e114fe3b442d180570292048444184cd092e04d41718043111e1b2437f88e6824b14ac559829110fe3f2c09285ff150a0a94201488f8a42223c49188950fad) (ReplayFast.packedGroup 6 0x2b1c0d082211c4a249c15080db0a160a2412540db888e0a4415084e7058501d6728841900ea111c2718a9080eb15941488af880c3052c585803d807a1c4c09f885c807b1c4c4594009805600b407b40038032009c01685690aca002473b803d00ea062c03080db006e093c6928c9f010a06a40d386a90b12046c14f8ed1035a000c33182e906ae3ca2001c1ad034e0c1c2758003088a174c11b806d80da07f206dc18b0ade159c28885090aca15a400c802b005a0ca47488aab065a08dc18a834301d213a42718153060e120407e84590586382203ac56715ba059407e80a1040a0c1c2028074807b006473b80a5022a120c00c8e770ad200b410f818b007a070439b403d803239dc01681150906087c0c585670a2214242b2856902ee164406d8d25007a03f40d38e91065a2494137847d08aa084c07c8189112105de08a80191cee05dc0d4421f89ae3f0c0b241c189061444284815502ee11f44e881a8822b070400c8e770ace15942b4802b005a1a0c10f80e9093a05a40c587370ec624e449e893b098a133c29c830709ca2c3470381a91d96069c0b7811504e21a4c25883cd126d1d8e00c8e77005a05a40c5856502b227744f089b711d91cde48c815912e51a0e2b385690e6e276c3b186828e6f127c39b80e88383159c2b481c10d0627242b487f101d6159409285690382159c49b8a110b2a04d453f89d68d0714442348dfa8c332a0c4378135090628422ecc36707fe1a0a1a3c419068e043a11ec53d047a176475b428985220a22259c4c709650a26110890505110eb6148819b0426186411383ac803f010c00f44b98a8e105c464847f1d320bd425c8ce315a926be20f8e250622288a4d3c7e90fad26660a38145005d25de130854504d105e66258dcd02f2385a199c229051d0a5e14b8333051d25c657a84ea830325c40c08c7102ee309a0c0c18102ea37a24b8ce0b188605e46e344699e6a3b3c225400b840a381400584690482006a475c063010a0d547a4488191d6237409d888092db127421d496180ae014459346078a8e181a4aecc5118aa0f2c5fe492b942e05644a94929824a1c223f0c04b13951a7634e87ac8e43126421d43399592353a103c2930832297c0cd8a9d06721c3c11482070e4118163e181890ffd01663f0805885bb19d433985f11cc60b722d7c467061d0c0e2d78605073e0d6c1818b008d3f24a434f892b02de2b341cd8be09257304c1cd8bde8d3f1a7c0bd817519ad24a6494839b1aa62b945f2410b8ad20abc01b832901fa2c8419640f7821603dc3104929959a3652343c05d00c6313a05dc50d017510a6214851c8bdf010c2f741e980c207a2211c2990811065e0cb842283d3046c0f48686924f2c6c61f828680b3016422549238aea074c1a949179a3a00bc0a3861c8b4310742d048d78a2e2a6458248cb8ace0fbc29743a587f60e9245cc33b15211a6e1f7833b1be912962a385a3093229fc17b805719c50e9629d83a50d361292456c0c514ba0ada452c4191b11226620f84c11419016602c8a50911f101c1f148859cd6348204fc4c9013d21d609f89a290cf04fc42c4861827e1f5a42fc13f027a2152154c5450a520aa4129484f827a04fc3d747dd88e21daa054c221054202a4620453f88e21e7205dc5170a3602ea27ec22114650d8e1b1853f09f91f1e1da853906020fec66f47a986223ec41a9476587f63afa3b1c0eb12ed1cce5388d8904aa35cc0868b1e8e4b1f1c3e787250fa11a4e2918abe8cd70cec3a181a3002e3bf2317c0ff1f71027e0a08523013d181e51a8e2489e31d24576409f8abe027c3ee449396d22e3a14fc02d053d0d7e19d8484864f13244e042b781d6229213bc29509fd08fe5d48a770d2506662498198837b1e741b4847504ed0666303823f037a066405e852d07e20a4c54a41bd8332181c0de82b7047e0c343398e630cea14c40cc852309e20c9c5008b1d0432030c216866b06c2194c1d386b912c222144d84327861a19d42f88b7d1256245c6a38d9312510ade298854f0ce6398c15b80bd11b62d8445d42b78a620ada11fc1bd0c0e0d7c298854f0cea0c9c0cc85310a9e19cc73186751d8202f431783f71bce08fc6a343278be2187c0cc88d7064e236a1afc1bd0e660c3433a8ec1033218bc5b8895d06be249a399c53103320ade2a786750be6219a0dec199017a0cec0de8369056e14920dec199017a181c2a5833b1c4a06f43d4825b077a012c1318b2a8e5f0c041d983a28e43066c4cc462f934e1d8c49546078a62153c33a87210332153c42686751d8204b443045bb87e628720ccc4930331169e262856089e30fc427841bd87de06f414244ff87de0cec35285050a060f8c4368d89021a11da0ccc199098a1c220ccc1990fae13fc18686751d8204b414a8b71128e175c3068a8b124625c44a8458f84ca102227fc199061a19d4760858f0b4e10ac27f83f90e12131418485bb115a0a6c1af458f83320c3433a8ec10b1e169e2eb85a70e5e0c322d3c42b061216ec3b189e68b1f0c3433a8ec10ce6148c27f857908560c242dd876316aa279a27fc30d0cea148c1fc89bd10ed0fe618687210ce90b766f38b470e650a1619d82dd07f2145c14243ad8cce28ca193c8b913d906662b28199083e136c6748e251b1204a42c7829500d62a2c1a08577068613fc3b68481026a))) (q (q (ReplayFast.packedGroup 6 0x4be04e819d025e02bc2758c1b0522085204ec1a50c96312203bc1eb07de159c0f6857704fe09ec14183e710da14341b4836f03fa0d4c30a82f9002e02742718201034a05f412d83bd00ed07f61f781eb03da159c2bb828307ce21b41b78e7d06d209ec13f8ab31e9e3bf400b8051013a138c10081a502fa0ef45698800813b21b428b83ef07ce36245f3809c83db14141f783e3110e101a0f5c1ed07de0a4c444840703d507ee12882ba83db07ac14983ef0ace0f7c2bb82930a0e306c5bb8ae31d1507ae1f78b59050a00441f78567052631141f141e985e22ae4472404d809a04c20f2c4c50946079426684cf0faa07a449487d883d315d42b9856f0a8612741f584eb0ce21f220f2c4c50a4615e434b87ad0f9d07860ac801883b7105c74c8fb10e2904f6021843b0249043641983011039039e4ce88b481af145c221839281ab31640ba8dfe818f2b0c62c408786162ce40ea40798a1627e2038c037092101b6293830480c704f4429405f8f7e04ec3e9405d97ea35ac0ba8d6e808b33fc691817b179d00d6422896900690106422861108de34ca01cc6d3132d00d67078e16805707bc119402783f611e200cc0c71a2209bc16580191ba2009c76986ec803300640204027804e0a246e988eb1e8e00d41ce401985122c5c73e82db003200ac1a780388083031c10f40398cbe1dbc77e4027804e00e4610803519ee374201ac035018e07a201cc2cb1b9e0104191803880830b2c03180c71b9e00d40208dd11cfa1e741df4041818e344402080710b320a246e9835705f61d3c1818d5900ba371427384510071009e0638d110596373c02082891ba601146ac805f1842009c6e886ed00f1009e0ef8e7d061e204c01383230d0237646e6846703e6376a031c0350816375202fc0451ab201746e2805f1b8607b42738dda80bf01146ac805d1b8a031c68881051cda32f202ec1e503c2079c6e68dc31bb6022c3304045818e344466580e71d0616741658dcf1fde00e66ec84e909c6035201ac2891ba600e41aa8dd1006a3ec46e74035854a0a246e9803906aa37441ac8ddb008a37540638d1105d2308401a80710b3616141ba82cd05cd01166ea8fb11b9e0c7c02e40398072376c1528dd5008a035c610823b0072376c1528dd5008a0c4c18f8dd100bb16bc6ec40458072376c0368dcd1bae0a246e98085018e34440228c21006a01740f5824f163d011601c8ddb00da37346eb80c71a22017c02281fd03d5017e1528dd5018e344402f80631ab237447d88dcf06ea0cb2022cdd70072376c1448dd3010a031c6888f950bb6076c65e8087008a03fc77e8d77035a043405181fb041a371202ec05d065d00e601c8306865f3b8c038403980720d346e7432d8512374c16680c71a22010417386010b9a0cbc1e480ff021235da01cc2891ba602141528dd500da37340f9803901cf0ba4610403980ba0c84771803880db0a946ea82891ba6031c68882cb1b9e01041ba82cd00da30841908c6f007101b60638d111bae01b46ed80e704dd01b606382cb1bae044c571806d0cca022404381d080db0a246e98dc3095e373c6e28f351b0e2b3c03685d285d3076c7698cbc8597031c1658d10854b0a946eb42cb869a09ba152c2891ba60a946e88355059e0ba40638d1100c6021478881df060e021c1654307818e09bc68842e996f20a246e98689065d07f60fe8b1e859707f405142a5818e0a92164c89308010a9673e830f08020fbc3b589c507790a260638d11068609ba0f4c1e9043d09c61e48eec80f301e403841db818e076a137c105197907a61cf81e8849f031c68881fd821a07f201cc03900e108ee7678dce81ab376c0f38dc4818f032406380d51ba23ec458b8b190dea143428d85fa846f27a40cc809281ab031c5758dd501aa373c55a823681ab031c6ea80d50816069c6eb40d5867e374c0638dd51ab2035418d8ecf184103561cd840b073a1e946eb860b07921014741810d01aa35da063c3730712373c7ac8c21018e0c8c3768dd9078a127418742379cfa3744189881307360e5c6ac8e891bad031e01c80710b36161416582e71ba20b2473e40b78192031c05b838c843f35dc07f8d1083fb03fc6bb40d786420c9418d8dcf1bb2035c6e841e996ea35620edc1051a21070655888fa836f010c6a341a78222101a0c5c5430979045e5468810806f144454e811708923a641a68e77067e00dc4788f1b0149045e2b685670aca15a40d6818b0eea069c0a284450396327c7038353170e0ca47488f35065a3d1411b8117060e0d743cb41a78ad215940c587750ade14442258ecf069a077419f8d24831714442b7818b12ae076a0c5c56f036e06b442183431e6a00dc0d3824f09c60c1c2f584af06b207a40c541b789d207620d4c3690d35064e15280a28313064c0ec4177852a10920afc5b306f5054e34f89d4823713f4468411587f61a7207ec0170cf103e61e3815e81ef36a46ff81b7199d036e6208ac7044201f472882a10522159403a80db065212ec11d82c3162a03c407c8043151603dc18686770076217c41a40f78192010c0a5856501fa03dc6808b6d0e1103f65878d0b0aee04141a48cba81f32b1c62082910542036c25d82c3044201f458a80f10476394403a814b0152159401e80f901ee27a46e040f995ee18a207bc57d0aca2c1c31440db8522) (ReplayFast.packedGroup 6 0xdc54542778c8a04fc72e405b85c6016c026426f8cea3b0411980c302670bc409942518a6a153425a867c849f0fec725424b883221ba120c50b10dd08be39d849f045d08ee24f873b077e08be49f8785000e21fc7d4421f8c7a13520e0c6bb0381083e38f8276827b0a2c09e4023804616b2104c51b066907f6120890483db11341788d3a83d70edc35c41e980860c320f2c21305422ec2022c0451475076e56880af838602bc2754077855e0a4c3078cc900ed067e738820680e30564132819e800f35e416382130e3e0a54295803711922a2c48b807104ca032429786691d320d3c28b85190a1607642d682010e3a001a0e8c565092219a20cfc4090e9a00620cece6f03170bc446b83c50de906263148a7482c70a4c107818882b7232448b413d87e223ca09cc49b03b5048e18b8b88822704fc420410d8a4e0132079c02f1dd902de1d3825714960bc42208395169e02da026c10d009a1f6404e87d305e2168c55c87d5061a19cc731809d0fa61f3c6f0842f03d215fc26687d1114a1f5a026c7cf10b601343e982f1093e03cc33487d50fae133c08a404d8f960fc429181130fae04bc3ea87c9090e175c3cf81230f5e01342648856825f136c4d741238a461c9426487af0f3e1f22089c523098a07942db8e3f0ad21c92088caeb00963914200802f06bd04363e687cf075237843e583bf104a19f408687d91d8e154c3ea8483027904361958b8d0fa904060e784ea81e7105c24d886f0b01038e24d818a813b038c2a5809d0f92040407987d0820306640218d350532147a079c2950d4e13fa026c74306d22a6c0268d7281c71f5c262812516521f3a04ec7d90f5e026e0cc804307f1023606d81988113045c30883011b9501de0e384ea80e733442244069898e24a2033c221162501964a288f901a2226a02cc09b09c1011e27180c6808b25c40ad403985e21282017c1eb07de159c017814b10fe14ac5a5819f156601145ac801100ca21ac1f1803901e20a0413e850d088a01a4767804709ce2dd45cc8059074e12f412d4059877e12f41318c9a808f14340238d3b10f1011e69383bd04b6098c5a04045805e07ac2b383ef02962d2c0228039088a14ac55980571f960b241ee8046808b0fbc2b3802f03d6052c5a5852b1566067c768808d0eb2011424c849f00b2101c3bd806680b302f45e68263108a01640ac8288808b0114023ceb9052d0116091809c80733bfc1a9402f808e067c1f780470a562acc017803901e629fc05e80890c3a127c422826300b2056400c816900e6011202cc0bd126501161318b3902d2107454189791226011201cc3ef008e14ac559802f017a29fc2b3886b00b2098c42280390202145c285841b00ee1b0c02580e30031040653f83ef0a562acc05e8059108a098c224844b05da0bd402584e301c60064185816b0e9a026c19940e382e22b6a01cc047005e0fbc2958ab310d60164131803914fe0fbc2958ab3017a0164422836905e22a0c2c3886d0622289c03b8169018d016624f8139089a145c19f886c80730fbc43580470a562acc017826300b2038c02383ef0a562acc0178263007211a2071cbfd02022eea01cca7f07de1c0c025852b156602f442285670a2e142c03b86c3003200e4274825b077a273a02cc04714fe0fbc2958ab3017a016442240778c66134a02cc1eb008e3d3c53f830f021a313a017c05907de011c2958ab3005e31dc225844d117a19bc125402f84420fbc2b3804716960cfc17682f500ee319c436828301e61bc4017407787de159c0238b4b067e0bb417a80770a1a1574203407796b229ac1f383e3005e0a0c5c5405987de011c2b38a7f03d62c6c03b80e3011203c4079811107c6149428b89790896028c1a68ecf02ba0162088c3ef0d220b22071c3ef07ce22ac08982ab045d01de58d852b0d6a00443ac82df11560aac0fd4067917a22aa023c04700ce038c0f68110808f019c071856702220fbc00883370eb201dc08988ab05be0284147850f0b16089c28c81eb025e2acc4ce834304c207444408047140d0446033812f07de058c05080f102221a141f3412f87de04ba0b1c06701c607ac1f780a303fa0674148857309be159c66d828104fa087c0b18547041213a423d421f89be087c10585430bf5087e05e8263007a28244e3419d80ce038c2b383ef03d619242bb82e1033a0a8c13180bd007a2bca0fec56707de336c0fe8507050215da0fec067043e07f424181eb00ce038c02f880d1346202202fc84f00bd08366cd857d1b4907f6033821f07de028c0fe8cdb041a22f432a815d023d087e3338a84841b019c07183ef03d607f405e820d13f205fa106c20d04c2369a106c9f9007907f6286888e833b15dc283828681c70fbc19d80e30da2115c0788476825f004c59f8a86822303c469f888681172bac47440778ae6141c7454067811609fc2b9807706760044097806706760b7c19f83ef0ace0e3454d8e75093a1554214406781160a4413d857300ee0cec00882df025e07ac268856703fa0284088899d034a2c2400b85671cee019c25084210339019e2a285550aae197403341fd80ee0cec0f6c407002106761318a1e8117159c1f78077067607ac0f685770a0e18840ce80111836022c05141ed87be0042097c1eb00ee0cec19b8011013a0674268808b014604bc44184e70571)) (q (ReplayFast.packedGroup 6 0x34cc7ac830f1329027e2b1849f1d7a1f9c137809f067a14345708ebd02b20a0400c865d050615d41c6426f8ac6127c137881715c239e404f82c7105a052c180805f1b3d09be04f841105c603dc2b1848308e508764e6845306420c6c6ee420d9eb20e4204fc563093e0cf402680f715c2158c75e820d035a052c241850b0a1a027c502895507f604ec0368da5098e10043998a1a841b013407b856309062b8475e820d0e6a252c4aa8869027e09bc49083ad12b21e3410e864284df1bbc2ee821d9cc6108c7c2420d809a09fc09f8563090603dc6768697096e17942d985e30b4a1e3414b8ac1043a2b847c287ad053210240a5889b04de083214bc33d0a1e2b844518a0b052e3adc465846c852f0a6414d8a33130909fe026821d01ee2b8450283fb04fe38c42008ab50c4a0baa13fca05075e205a137cab508010876026856315c2087424f814b04de22c44518891027e0ebc6d1426f809a08742b1849f02962b8424180f705c604ec21e88171b460ebc502421d852a0cf4284834b0c9103de10e80f715c2184210ec33d018609ba07bc33d01861434329827f043a0cf42878ae10ac63af40f086bb06161d345e6816916720a0c542801700520a5477e80ad052e133c70c80f7053621c214bc7d700f6227414d8ccc85071d3459c82be85032b8475e815900322f340b48b39002e39dc596427f818a013210ec0c3067a1434329821c84df1434329421d809a3af47324215979a012c109874517e231d41cf8c6c84231f7473e41fd8942136c4f141ef84d2287a0f1cb2f1199050e29f8ab682730ebc4c640ab91920a7a054c2190c262d9a02dc0a90ffa016c3fc80ab027102a60a1812f001d016e0a1800f093611fc3f980a9074e1bec09a841700b63a620a1c0ab001e1fec0a181e30ff2127c3f7873b0fb60f6c11781ef0192056468d41e38a72148c0f187f70fea0fec48184c9098a1ecc3fe820f0fdd078e05483a707ee1b620a1c4cd0ff6133c3fe8211001e07f43fc85390152085431d86390c8a398c2c18299028613ac2ad8bd50f6610243f74143899a1fec26787fd03c6003c0258211000e02ac274817d0286392a10ac4cd0ff6133c3fe821101520e9c206421187e60fdc50e87f683fb127c02240a9801e02a425e85450fb61fd419587fb015605641ed8def02230ebc00340a9801e0134055849f0ff2001c19587fb015221d43fa87fd075e0fec180811082bf12f44bb856282870c043fa413990ea0132055c0070156123c3fd40ab80821fe4108800700821fe4007848f1a7604e43fd4041892a001a007c7ff009a01043fa800f0ff201341e287ff149604d413786c6801f1ffc0268a89078a06643fa86c70cea010435886ad001e1fdc55180c3027e33b2007c043046a1b1c33a85f11d82395c1fa899306ce185c35182cf0a0202ac2d880ff046608740a1800e80831fd429a87f30b9e1542015c15f0506131413f82150be63b042518125009a07f401587f909aa13b409a8adf1012025430681870bee20d2015c283098a128c092827f1d8208540af81fd052e00ac14087ee8057128c0af812504fe3b0410a8283098a07f42a5829704d200ac09a8a7f078e096c2c38040805700ac0264297806e0134092854b052a2a2c14b8135005728440154297852a00dc5458213012a161c1e3825b0eea27520fec04d0f7e1ecc26a84ed026a030c4b7415f805e0a0c262827f042a187c2a58521094607f43df815f05121ee444580c10d650a2601783f10a7e00cc1788ab683fb01340178283098a128c092829303fa20d45b883f7061a208c44f86770bae129c05e8221007507f62a584a303fa02f413282c683fb128c469802f024a152c0fe8499078e096c4fb41fd8946049418686731cc6234c026802f04fe3b040fe8135046618442678de7104107f6149854b0b0e0f1c12d804104d207f410989d48083152c06484a3024a28e402081550b190a0e251892885030134092854b1ace04ca13fc5310946049468f42158a4219420afc6510f7902a63f982e5004f031409f823308e6057c2f24007900208540268007103a009c40d80a9102e106402180db0fe2284427681351506045a10ac0070152205c013881b0fbe099410a8499141e078440c4215800e09943ef881d004e206c0548817083228ec17f843b17b61ba440c4007804e206c0548817093e19a44008007021b0cfc54840a9842a02a43db84c910020134291827f090633ac086427f81521edc264804d028210da10ac0a90f6e013422d881c815320040268027103602a440e808d0f4e1fc2054c801052a013421580271036159435e83ad0fe216dc1078811102a0d94456402781521334013827f099e206424e8d791001009e05484cd04fe1af43db8215004e205a10ac7b7098e02a413f8523099e206424e880119d60134086c7df0bc234b2013c49f09d6133c1418819042a26742a18417004d02a6400810d102e013409f84c501521c9c3f840a9821a0a041098295102e09fc05487df0c9e206419583a7022a204a140c10d102e104c13f87b71002013425987f101521f7c4db84830505043640982810f6e131c3d68e63021a0e62141c4c704fe33ac026806d0fbd0a0613f8801000f127c675800684ff013440e84a3024a0c34298867510021484251812516e215843288811098a1edc40b827b852a) (ReplayFast.packedGroup 6 0x17942e285b30ad61314420852b006e15dc12d83ef0d6620ea040c04d122601ac423852701022104262856b0b8a2452040c80f052a00dc0a98b4a80d70134035811300d604d4038c10f160628ea035c80f009a01ac007802f01b6175c41d87ed105234a42f285b304b6244c359406b80d61f0c2b2804d04d613542f185dd0b8a1694315807107de0cec712884517aa21045478b4b0f020bc406483c7011501c6135804d0f86149c41d89e9056e20a42b584c9108203ac20c83d315060ca45d5406b901e159402686e3052a13fc545883b105201ac02d84d50bba18ac15b406b901e01ac06d884500e21fb203fc3c50d5d0026004810703d2041c2988009020e153c4ec8483024a10ec36a40098d6e19d400480850be6020430681090cae17cc2ea807f0106280c0c084c91451020632b85f30b7e06fc501808102de1cfc619871082df16fc0b74081820e020403f808d0fae291c3bb41bf805e06fa084c5d7037d021633a86570be217cc0838109010a06fc50181dd043a06620dfc71b18661d2a042c5f10be602040428209037e30cc10a421d884a195c5018107008617cc14a83f9030106fe2f885f30e7e30cc1044109820e0204042856905220424501808d0f36261c545877682130a442b48081010a1e4c4c38a8b0ee100260df8009005e0a442b48a8b0cea04242f88ec10b7e082410e8a490a562acc0a9c34f0ed904262958ab3052217c476085bf020e152c0848419005e1094104821d1a5204d42258a3b06a20d14223865b11aa253c14884e516b904262958ab3020e04240a984d1024a0a442b485f10b7e021403f802f151608241a78cd51986126436a8159043b020403f8a470e55054e042807f01060d3c66341098d6a03ca004c2a118822b1c1108075052215a429581070a96021403f8ab303ca13440a9802f15160424004825d01e6142c32e83c708960d446694153958e23bc0a98a2a837f19d42f885bf0102021403f82430e0e06fc14a8a670e8e38fc10e41bf8e0e3b042df808100fe1bac0df813b0466030c398821c837f1bac2f88ec10baa0204042807f010604d40df822d098e13ec3a983d517560cec3a342438cea17cc619804c843b291c39f4215930e1d1a104c081010a1c444c3871683bb1f5c61987528303041c37e808d0dd630cc3724107820e1ada0b7c08100fe291c0264107820e1b8404086cb02de013435f86c51f7218d42e38c330bae1ac20b7c04d00a60e9c0628a62820f041c0b783ef0e3105be0b7818102fa014c19d8525077d0606465849d0daa0b6419d818109c6362477e8517002a1a6a0c0c08500fe020c66384c109c61b6c661416f8d6205bc0c08085010607744ba87d683bb02040418910830308ec029416f9196014c1d3816f098e1f5c61985f314da1e220b7c053074e1b9461985f314da1bda083c723010201fc29381810e0207742b58a790b82170c3be810702de22520eec701098e13243d587a306762a3c3c78e250ece0b8c17886d50f8e1df20c0c1810c1a1df20c0c08100fe291c2de8f65186600bc3ab416f80fe020c3bf82f10f45055e17e84d882a70a8c5d8414f854e0b12009c013135504660268f9100b5045e0e18c9f0585038e79a80e8816f03340a740b5898e290a04fc41109120c9a045c91304b63412044cecf1bd5014e029804c810f05ec6dc4053810e022c02980b71d7a1974044809f065602d46828611022e0c041878db2816b04ec0608d2b02f605bc5eb896b1a31027e195808b010e014c32e80891d7a027c59c858704da0af432483ef0802054a044c09f0cba14a4768814b1e6a038c13680890ce2001c24f834b0fc10226768814b01c6012c75e8bcd1e6a127c04440878116014c75e80871e6a02d425e80ab0a86012c5e68213011306040448118816b127c04380531e6a0cac05b8ebd0e92037c14f85df0cba232c2008215000d021e0438ed30ed9021e465808b00a6100414a8ebd016a038c32e808702a7270c57340b5816a2c4409f865d138636e205ac0b5027e024c32e8d40816b270c683408b8192014e10e80fd01161cb40298a4a8117087430180b7000e022c02f8295075e0772045c3f104de03f40ab808b0a5e02d2045cb3f06d2022a05ac09f01fa02dc75e8f0107e209bc57582090d56022c28684bd1cfa0cac274816902a5022e04f83f104de055c05b8ebd1e0214a437a808b016a090c3388153065605a2121c5291cf2150c23184bc841303f41f88291084a090c10486df0c8d08762eb83f1072a0e3c2dc84830a2614bc17882e3016e3af41b08aa300b6017c26a85e30bba1694315821d04ea364c41a42758f0e1de419587c0843b1f9c3bc87b083bb2a2c7ac826c8257061c201405185f201440ee40b786560c3c75e809f0fc620bc2a0804d02b209d4054812b102602dc2c3821c82570a643f1830b02562a1414040b7809a3af43f1827516ce178c2d485a5105e0564409848f05c6293c41680b7158a1fa441840b79d9e204c14b80b717960c6c68a40b781920e2c05b42979a320bc406442818536016a13ac0c3009a031440f8aa310563af43f1827504ff175c02d426f9d9e3d641ca420d827e36fa04fc04d04de0cf42868ae10ac63af424f809f0cba0e441c6820d0c0615d414180f789d2287a04fc09f0ac6127c13780f715c204fc13f89df1a66368c55a84f084ff)))) (q (q (q (ReplayFast.packedGroup 6 0x7b403cc49f00fe01e474c407f893e0bc40dd4059893e0164029815e80b31cf424f8077119213ac03f8559010e025c02c8ca3089a3a6443f85170a22020406b83be812f01dc24f84b8810f01fc11d826080ff127c1f58241121501de03b807f00ce142c693407f80ce045c0af886f077d01de043841900ee01fa043c06710dd01fe0338d3d006e0a2c2db82f1027a11341f8815b03a638dc373403580ee00140338d1d022e02f413180350eea05a40e08add0b4625a419f8e151be2386470884af095900d608b800504c602f4033852b055e25a401a841700ce045c131846902f100d6157896916c600d42a4822b055e012c01a407780ee14ac352840080ef019c2ba80770892113428b807280ef019c0e784eb00ee105c539407780ce15d474c833f0592019c5de81471a3a0dc42004073867e0b22002c067022e01fc2248e99000a01cc17b850f0a86151c13182931992071c76783a080e701fc033844900ee02ac149806700e61124057870e80ef045c043806700fe01cc74c8449015601dc15a834d02c501de04c822900ed021e033807f1d3215a42958221010e025c69e82d505ae04dc12383bd0205025e110816d00ce01cc22485690a56266404b828d017e04dc537806b024a1c341e28e32812f019c0578448810f0884033807f03b61122002c0670526347400281690442249a002c06700e63a641498d1d000a2b7409482870e1e0b4400d400580ce112474c85691a3a045c295816d0442151c07188b7095602fc0028f1b138a203a03fc417052614643078cc900ce14ac3b784eb038e0d2c226407b83d219cc73187ad11b1019e03d807f0526019c26e819480ff01ec01b852b09c60622033c06700f6110426184e3097d01ee043849f022e019c222807b1cea01fc13480c901f101fe0158fa680f7021c24c8531022e127c033813500fe07a433a8ec1012e19cc73185f1090602d40a980f509aa08b4119808509f601ec1fb8de7094e0f3a07ac8e1032102d60a2828b0315025e0438037093e045c149802f0e1a025c05a83bc812f10044e182691c61021e24c849f108a045c24189a5138e0e944dc407f893e045c0338499179a098c00c807f017a064a03fc07f022e019c09a84990906021c04b892f12ca237c4d0853707762a5a04bc08700ce1114547811700fe12645e6849f04c600642208135090614cc2a786751d8205bc11684fb0432086c48e891905ba397a043c1170932127c0338bcd04c6064c00c407f822e067c03f8217005e0a4c0338499179a127c08b8263003200dc09a80bd108a24ac04380b503c2228404b8948810f0564462407f8526127c08b8cc9040e02f44074067810e0a4c24c807f0b421be41a3849f022e019c05e8263108a03d41d38a4b03c2228207ac1170932127c0338087068e0a4c03f85a10df2098c22585190836145c01b80bd108a14ac307846b078a2ba2033c087052601fc225850b0932168437c8b35005e22f4033408781ea289c03fc07f010e127c24c84e91d9e075c1e2825b1636275207ac07f093e126408b89ad03a2043c2258d170a2e106c2ba86e709d2075c0d580a114c203d400a8e7703dd0746274843f00fe11a424f808704b60f1424c89ad13a9021e24f891a80ff127c24c834d0896145c3a8807f069a0d3c1a1844b0a2e3b4c24f811709d20f1416483e3010e09a44ca408784b61da463a80871c19064e42281591265016673880588323010c44f83f711b5045e0c982150b42138c0c881e504260a5429580370c52188c53a876d022e07620c9c19103ca35e468e8213052a082421881d1022d064610481931af2080410982950e3e14ac21881cb032215dc1a580a30b4619a45344193806e127c0c9858e83ff0eec1da89f4832714ac14a857709c6064c1a08a74832708240ff821d0e3e064c782421d842a0a54295876d089614443114215888a0d343b64209852a084c0ec852b006e188a0eec1e90cea3b04021898b0d9a13b46af813501861cc44f841d58fae01a442c41bf877e014a0ddc2611215065e26287388303099c676416f91fa22ea071c0e30ad214ac20b8547044214740c084a502da05bc46b4181894a1c3407185690a56105c2a382210a3a0d840f486750c3e010c2a58a9d02da05bc55e84990b460ef4171840106ee2794726416f828a065a071ccf9094a29fc0a28417153a038c02681e90cea3b0426a85cf0a56151c30f80430a9608b411984fb042e2c8c55e84990b460ef420082e31c9a0ddc34c40e3894a01340f486751d82105c5418135051614ac2a3814511ae038c2b685e70a39038e20b8a83028a04d402681e90cea3b0402188d702de1264071416f882e14ac2a382ef0a3a146c10b81bb0725054e0f48aa10ce900260048ad882570024788411399d228ec0bf41099c46239c71641078f6a026c404410380d6010c3868e32816b14ac31f4097818a291411840899eb20222045cb71112d02162a786751d8213545b8897a8107125443a408195da14b43af406b810201ac423880f009a149c2eb8083108233f44228415099e09ec3e186050169020e0358847098a0134040880f0bae016c10d8527155e15ac04b85c50b8e040c3e182950e4e18341098135107604ac0ea408180d6211c04087c3098e0134489852709e902060268913105201ac423880f0a4e0a5404081350466) (ReplayFast.packedGroup 6 0x259c1d3854d0cea3b0408c4093803a013c69e8085127e2cf443f824b0126145c288850b0ebe00ca049c86f009d0216027854b006a019c125407d80fa0532027c199009e00f601e892c810700740668636809f001c027808503320eec52b86751d822c445a480828117007455940858332021400f875b0d7102160cc804f0eb6295c33a8ec1010a3e44552802f123d02161b483ed0186034c1c7404f800e0664461801d0776013c14a86b90d4a007a027c497061a19d430f83bb0be214dc3268309009e234401785d7003e223447b404f8b2a013c487408391ee2d9c4a1407f800e123c0038497108901b64cf83e106320c9462740699ce20a12030c04b1cf2209a027c30d0cea17cc5a9804f04e500c61728006805700743b7401f803e201a002c0050511007e018806100d6007c036802b003e0184035803103d219d43b083fb0af2045c26289fe80570074015801f052a00c4030806b03d219d4760807f0f4217440348a9507e2279203fc01f00620184035806d9a6e06da015c031054234d400fc06100d6007c0158838803f00c406d806d00c201ac03f801f11521e9c439401f8062018403581e90cea17cc021801f1312054c10d84ed142203fc0da827880ff215404d890680db00c406d806100d614c4021841900da01fc042813b015e225a03fc06100d600c40f4867d11fe01fc47a406d80c201ac00383bb0062010c03687a115e101b617883f100c201ac1dd803101c607a433986270cea3b0430c81dd038a1d944c0406987f6357c4c04061837e00c412f8059138a100441b883513862dac04f8b450f79013e26689308063013c018806900c201b44a98a1313ea086400381ff05ca17fa036c061009e00c40cc8b7113dd0186027803100c206644a6806d0906049421d846480db2c741868083026a19d404a85f30bae061c0364083915214c458e830d0ac219d40da85f30bae01b6139898880c3013c018806912a6284c030829514261d840368425143101b60968ea70db9018603488af12a61324036404f806201a43b0804f12a6086408b88af00c2175c1788cfd131e14f414d87831432043c49581351ec203fc054406180d2045c457895313ea14f400381ff018a254c10c8b67019617fc09d85e30bca131c17185cb0b5216cc50c85a306f219a4422892b09ee120c0c2831708bd013e2988031022e001c027812500c22c743e2808280c3049443289510776122a027c11700d2106402785d705e2186455c87c51239013e00383bb14ae19d430f804f0906018458e80838276022a030caa71281013e00383bb0cd2035c171837d128100c600e8069121a0664483811710aa230404188f50a6e023c30484c70fae10641db854d0cf616a42e586750c3e001c3908909158a16540ac88cf05222acc0188093021e04d40a48f9b030a013c0dc8061197d024e171834506ee2d7c223408f892e001a041c5d719fa233c2ca890880ff209400340699056013402983bf07f6001c3f28069106e01644b68835010620e2034c21902b208f414d827e80c30eec18686730bd219ec2d48531062e238c230845f0afa13e2028c4a300d100f611a819913661d7405e88dd153e200c1d886c7154a19d433980c30be218bc4dd81bd16aa258a018c4270052068411380bf04aa063a00ec5871cb200743508a52803b007401e80070d4200c201ec03d0ae21414039403d8ae214ac294852d0a0a01fc00381130d42007401882e3067e0d341f1825b171e2e6c53e835b063a0b3c09b809313d2026c0f485f90cea167c32285cd086a0cc2018c49306420c6c5c0401d803a1a84003807f1f6200c472c859302ea2c92018c08f00c10076350800700fe007429585730a5a2d5c18d8325007a2d445ad82d10c362bbc0288030822714a429686a104b62e9203fc5290a5a39641e08a52807b00745208321169900c600383bb07ad007603f803d0062001c295852902fe007426d8125149900f6089852b0a5200f4250817f0af500f627481130a56140c29487950622111c67b8a59024a00740a5803d146d044e2968529000e044c7d884e9011e0ef4030411389d2001c294852d02262e4c18d83c3174d044e29680070a520c9418e8640806314ac0d6814b0061023e1928321171101865c28323174d00c601881ad000e14ac29484e9011e048c030811309ce04943ca803d1f6233dc0944061835a023c2748b43161601840da8708824713a4003852b0a520c3c0bf8b9315023b4c1a6812314b1023e2958529011d00c60d6852b0a5200c4047c4e9011e139c3ca817f00fd023e0fa8e7d06220c3c0168e25034900c604780070ae204f43d4814300620c747678a3d036628da03fc5290a5a13a403f413d811e001c2b8813d0f52050c18a8031828a06cc018414589d22c2a0a1caff03662cea09ecafb03662cda09bc52b0a5208da094ca3706462bea030c52b0a520182081c28b033903d61e2825681af1064224813504b61b22060c117033e00d205fc227135102d63df84c7107d02be39484f281570f0c0d84097824a1f5c0ea89b51091021e1f8873105e2050a040c3b909e501462ef805080ff0ef456b4079824a03044ad8fa680ef123424b889080b301dc117805880ef06fc02cc07900b201dc24f807f094a07da03fc49f00f2151403b816100b2267403f887f01ba07e412e407f893e)) (q (ReplayFast.packedGroup 6 0x7144e18329079e007a01bc039000a00d406d81e90cee001c01b84a3000214842af84cb000a0204379887107fa017414e812a807300dc00284a3000e0c3433a86730be2398c313803905e22a3c09140398a96222c553887a806f01dc019c00509b6295404a4005807200d407180370076001401c8117003e00d40f486751d8200dc01c8033010e030c09a823300fe1f5c26781d4806f00d4002803903d219d47608037009e04ec1198117000e0eec03c404f806e00e4002811700932dc43dc4037800a00e408b81e90cfa1f5c0288851000e20944294005800a013c463854b007202f402481e9009e01b4081803700ce347433a85f110061c2c15b815b003e00541128371116e238403d406d8fae131c426404f80720124002854b009e019c07a808c809f02f40f48007009e01b433a8ec11abe200a036c125010221c4263897e809f02f40f486751d8200cc0618233026a24d2002c005005e07ac00f400580720014401404982a602f201dc03906d2034c35740398072049400080b50e1100e6000883f007200ec00f8567024a012414a83ef012d012618686750be63b043848805000210bc2548963145e237201dc125061a0004290851f053234d403789b28073049418686731cc619dc2988293009e0884017801f1bce00ec2538560801f2a6c00f4001800e0004017809e800304b400780011061003e0cc81e90cea187c0038acb001e0fbc2b3809d007201b402480c3145901b6060880280930274007819903d219d40218a9b05c609da007c007013a06640f486751d8219cc00f800f09aa0124093842d0be9012604e819903d219d400081971061003e2a5800e800310ac04e806d0e920a7c0cc804303d219d409a8e6105c600e404d80491246074c79a811f067603ec000404980720664215809d00da1d240f48675008604d473082e301360a7c003854b0776012410781a91e6a041c1de8a14809300e40cc842b00da1d2404d80fb01f2072c0e18fd1009210ac0368135053e047c000c0070332010c04e81e90cea39841718ced0186000207cc007033210ac04e806d03d219d402181351cc20b8c14f854b19d207f479a83c50fc1026e1498221005e066c0c78a7a80db03e404d854b01f209a4003853f0b0e046408f84e9078a01b208fc04b0622389208cc3c513362cb2083c007033207a433a861f0856152c2508e250676007c160880281f3159401c82950eda0d3c04b409b813a023613380c90a9609a407c4063803e07a433986270cea17c43d0805d053213f4031841f1c4a0b74194836703c60f4a031c007003e237c397880480bb07a43398e63008617bc762851f099a046201cc09b025a041c0cc81e90cea3b0401c87d710c2135467688770bae227201cc05d027e041c04681990c0e041c0cc808d0242214401c801f000e01740f486730c4e219c39780628073010c2a5833b0d8206a44af848506d2389401c8029044a142c1d38d73023e08fc34a8aac8243066402e81e90cea378c21986ff10a50176083808d085606640a581e90cea1914021854b026e212c02e8517081e107c21c82e3024200c442841218d82165c250801f0fd62aea02ec107011a04dc4258565085606640a580430a9604f41f8895f0242007c3f580eb1ae235d40628f590942226402e413d826e2144018819903d219d430f8645008610e427b83b706ed0486083808d109604b40cc81e90cea17c4322804312be007c075812105c610e427b83d107fe214a090c00707e20e5442983a7024104de083808d033207a433a8ec10a961354007412d8a62066402185a68177144c05d412987c6007a08ec11d003d049e29a8514820f10ac08341218ce6189c73186750be216ac1ff812103e63b12091c01f13863b1444f81f3077621f4090c36707463afc0ab8e54823316ec00f40918756001a037c6750ce617c42bc8e631cae129c3d6403f800e125417182770b9200fc09f806f02320482037c13f0856001c24a82e31d9e30347d88d9f0636368c1a68cb300de1a1c082843d19fe02441c489d306aa0b4c6d0412189c636a208cc1e703e2060a089c5550ab6028427489c501ae287a01fc13f000e12540898dbb08560d3465c803f020a3422089cecf000e125409f8fb11c0104367108e1d079635f2084c059029503760f48034803b00740fd400b803a002a05dc01d0175035e00e82ba81a3007436b40cd803a1b0a010c01d0041032e00e8a30818b007433840c1803a3a1a05fc01d1d9102be00e858a815300740934097803a15da042c01d0a3901fe0f486731cc6379a032c0b101ba0db41c94057800e0844084403580fe013c2a58035000e019453f84990b4621fc02b81490242027c01783ef0f160cfc6fa4065809e152c03f8035024a021400383bb0a4214c42a686750cf616a403287d70ca23c8c04b406587760494298854d154e19ec2d486751d8204942908065015e02a44d340af928e194443140a98cf616a433a8ec1024a056455280d108ba227204fc3bb01271ae400f407f809e152c20c8093022e019c0608e990e42098c157807f1cf2385c5908e2c8127013c0498a8f012b007c00383bb0d71024e0278b03009e04343344085809e02540498499010a10645418ed1009611142a58f35000e09941e28994812b013c04280930a62120c05e82f10bae00cc0618f0b13e6) (ReplayFast.packedGroup 6 0xfc404680350686004c42789ad114e094a00dc017001202041878587077e145c1b5800501761a240b3825900661d5200bc00901b2138c040830f0b0e02941df80b5002e00a401682230d1a02fc58d815d06fe0e0400280ad012e1a2401980d30036002413e888480672dd400dc2710119006604d808b105a018c1fd801b00320c3c715401981020efc00480b50d122f9c1878005007a016406b8035189e2e7400c401b96d63ae4049401580da006a004c0090cda007404d80df15261d2407b809b0012037c3a48015003a2a4c57e40098b0e007404080c70136002407e847107120e1c3018169009600cc00c807701c605c402380568013026c00e80c701b6002409a814b0cb2013402d80cb01563d8407f8d308013002450f84e902e50026026809b003a02e40b58bcd03be2f9c054813f0011031e1df80808183006406a80c708b22e52040c5870182027418780e7010214341a5833f059204a402983f518aa01bc71540c1813a03a427480c081d3020405a858719362f3459640b9817205a2073c0e7189e01ac70d40e780ce01bc62640a78296017c053409f8136052c1fb805f013d029e59989d500de019c6084061813a0182001c003014d0006089800081c7000c40540e18006039a06ec12f0001036e001810a81b31b3c00040d385520002066c17d0001032e00182388193000c6d540c580062672061c5b9000103062b18000817b12f400040b78aae000205ac545000102be2a180008157000c15740a980062022051c0031019022e00189be81030cf4000407d80060982030c3f100c101667678f59001d014e0018804806f000c4014033861e004a00dc9eb0ee5004e6cf8d9d000e3032001c001037e004c01980028027000401b80530026156c12f80031f62006c03e80590142020202cc0010026014c001825f0ab600dc7d8801b00fa3b3c00680e90ab20e040578059014500de001803700670d3401940598002000c04c805300263b3c2ad8559070a0e0400680e90c92016415e80e080b321fc0548150806f0004009825f00a6000c767855b0ab20e141c082f10296003407480c5019a0382009c003069a004c019c00100a6000c1c2879f052a01641098741011600da009c013003b271400040138002000c0298ecf014a00341c080590296004c27482c5003a287a009c14b00be369a001c5870002014c001855b058e00cc00080530006156c1638013001e1a2402c805f07ee3692019c1090001004e0008003093a03f400981690002014c2ad805909d20b1c01940138002014c001855b002613a40a78a3f0145000e2c3800100a633ac001850b0a86156416380ab0aea3a64141814b02e502ae03b80568007000402983eb015633ac15e829500060164275814b00be0ae410280af02ca00141c180170d120fdc77e8d07020a32da055c00119d62a2c001c56500760ac4001868904e217b203bc07700010236046810c814f0a4c3da408d92ba001c046409f9b6a36e40378587183102761958000813701640004095843e1032049c8bf16c9023e1f88005009e0b24027807f800a01fa046ce2b1afe0f2c713408787ea20ba03cc0b31bf900360008059001a01e41c0838500e501e6000832b00f100367d88ecf001a0474043833f0bd9021e1f8800d069a000403c8543010e014c29783810712020c02f80ec801b0004179848300f2150c00682b1010e014c3828ceb07020e1400d80cb0e920cfc04580c50d1e028405782b8810f010440440818416028a036cd4b00da093203fc03d025101ee088811480f301dc178817e80ef01a40208059107901d6002803d071d01c60278010800f0c5c003406f8636001a036c31d000d01ae190800680d3123c00340678626001a031c301000d01761e48e68803f0f9400f405187d2007a027c33b003d0126078801e808b0cdc00f404387b2007a01ec3ed003d00ee2b3801e807314ec2ec4037802e258200ec74d04060072004cd9f19fe35546d2835b014e0e7c0044035815202da019c14b143d00be09c8006800300040354025890e001a002c369003d0006000802500ce00040128117000e125c002800104960eec2a580aa800300d40198001000a05dc01240018066001401781e90cea187c76080db000200dc4be8b111f2100de00082b31abe260a019c033008600042a589b30bfa0942019c001007900be0178005004a00d400089010066007c10788dc806707a433a85f100020ffc0db80d9053203ac08d402f804a045c0028025006a00bc0348062805f00140128067006a01ec2668044804b00d40008039006e24040f486730c4e00cc487814b011e00142a5800709420ecc18080250ea2344a012c0070766289400f833b005e19ac4af8025034500e60028071000e0eec01c802f012500e60028bab0676025201bc037029600e401d813b0002152c0648b11046633fc2e282650cfe07a201dc049007300dc01c80010f7d00e601b814b01ba19d4760854b006612840bf800102762aa46d382330072175c134403981861e74003804b132236dc1808982806f00dc09d8005006a07a433a8ec1045a13ec01c841905ba007c45c8b030cd500e601b813b006a07a433a8ec10466030c01c854b026604ec0f481810ce900e60028075006900de01c8005083200d40f480db0cea3b042f8803715060fc41788bab151e))) (q (q (ReplayFast.packedGroup 5 0x26c004805301c602a41fa8063004a392a007c01f000a00f400780510002023c02280f2801f00040248406801700042b48096800b002428680bd06fe001406185870422026c007801c8013002400b8060801300bc07e80010012088401480170016004c00d8b7501623a3c7ea828f16ee028402a80e11706043c053400b8032101c0058001002e0fc40164019805e03f400080090442006400b80a1055a097404e8166805f005c1f8807500021a24016c02b013d001e6d88c19000e36d2014c0170111007e000807100fd0076344805307ea392c720800718f5003e02080a8801700f400280170dbe00b403a400180120074000800f074e014c02683670a4e01ec01784ef099a002c25380e30f32028a007c329074e18c40294001803a005c000809b019a013405480a300821e4402d4001807a00ec00e80170002139c04d801f0192013405480410419000603f8311023a001401d801d002e003c0598fa905720004275400f80fe0cfc007401d801202d41f880bd04de13a400e8029000a01d41c686df00e600b6098811c80531a2402d804d07ee31d4706817b01290076088805280170074241844f099a00a400580330136161c0a5818d009a017c01a802d182605540318067030a172413b882c806b052c035806f1b5a13a45998b1b067e115a019c00b0052007400b844f099a026c2c3805f0296305c019818d1b6500ce00b844f099a116403180071b1636bc58d81cd069a365c0d787ba8017133400e80290136002c02d822114f600ac0cd803301ca0fc422b881f0cba0ca4021882d006216d2005c04d0136005c00584bf08ae145c2078035105a0ce417180310dea207a01ac21b0652149c01c804e8017014c026821b0136159400b844f00c60c3c054813f001600dc0888a8b039236ca019c22109fa29ec0cd802b0532039422b862d008500b66038459182500a626780a2803f026c0a58101012d0076227830f00a6018c03484cf00a6028c066824e801700c4208809106c500060058000803709240004019816e000200bcf890001004e1228000801301f4000c01d003200240008081077e0e0405a8587014a10ac1c28035007e0132000c081061e161c1df801316ea069c08e808d00020d0403240018012161c040830f0026069c5ba83bf023a023400d80a501b2006421580b5068200d400040138012161c052801317ce3ae406940138012161c05280b500360344110808101b20efc00c842b002600f4007801f006a000406740138036005c00480d909d2138c040830f0b0e02941df8019016a004c06b8a5b0182021a009c009014a02d40688221044a10ac050805d1516) (ReplayFast.packedGroup 2 0xe4c1a6800f00123b3c1088001080e0374008807f001a0052001cf590012003c05780bd0712002c2d18387042202a40008003009a05040298569000a0a4c041847101ba03cc164807f07fe001a005c009001e02bc05e8387001500363458005001201e41c9800d069a0fdc66e81051a89003e187800f0d12)) (q (ReplayFast.packedGroup 1 0x6001800700020fc401580c48007001c04c80030012003c0578005000215a406e853f08ea165c010822909d603bc042802309a5001e1f880050006) (ReplayFast.packedGroup 0 0x26c000804d006e02a40188041004d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28297 : (runProg 6 (evenMask 217) (s28297,get4 s28297 0) p28297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h28 h30 h48 h63 h64 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u16 (R u14 Z762 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z771 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z773 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z774 14) 16) 48)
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
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28297 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4826 u12 12) u32 32) u76 76) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1171 71),(R Z5791 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6772,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3632,Z7705,Z3632,Z3632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5241 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1479,Z6094,Z1479,Z1479⟩,⟨Z2665,Z6887,Z2665,Z2665⟩,Z3866⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5384 u90 90) u107 107),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1773,Z6376,Z1773,Z1773⟩,⟨(R u121 Z2950 121),Z7086,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4247⟩,⟨⟨(R u20 Z989 20),(R Z5551 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2164,Z6602,Z2164,Z2164⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7359 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4860 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1274 121),Z5890,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,(R Z7745 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z330 71),(R Z5279 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1580,Z6144,Z1580,Z1580⟩,⟨(R (R Z2716 u84 84) u100 100),Z6918,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z5426,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z6424,Z1833,Z1833⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7116,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4306 u90 90)⟩,⟨⟨Z1067,(R (R Z5593 u32 32) u100 100),Z1067,Z1067⟩,⟨Z2209,Z6668,Z2209,Z2209⟩,⟨Z3373,(R Z7525 u28 28),Z3373,Z3373⟩,Z4680⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4892 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,Z5986,Z1369,Z1369⟩,⟨Z2590,Z6831,Z2590,Z2590⟩,⟨Z3763,Z7815,Z3763,Z3763⟩⟩,⟨⟨Z436,(R Z5319 u90 90),Z436,Z436⟩,⟨(R (R Z1655 u80 80) u128 128),Z6212,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2769 u118 118),Z6964,(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z882,Z5465,Z882,Z882⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6484,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u57 Z3033 57),Z7167,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4384⟩,⟨⟨(R Z1102 u30 30),(R Z5639 u32 32),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6725,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3458,Z7565,Z3458,Z3458⟩,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5209 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6032,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2638,Z6855,Z2638,Z2638⟩,Z3820⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5348 u32 32) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),Z6284,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2877 u103 103) u127 127),Z7045,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z958,(R Z5513 u32 32),Z958,Z958⟩,⟨Z2083,(R Z6534 u28 28),Z2083,Z2083⟩,⟨(R Z3120 u128 128),Z7245,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4464 u32 32)⟩,⟨⟨(R u7 Z1132 7),(R Z5698 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2339,Z6751,Z2339,Z2339⟩,⟨Z3566,Z7610,Z3566,Z3566⟩,(R (R Z4803 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4832 u12 12) u32 32) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1177,(R Z5805 u107 107),Z1177,Z1177⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6794,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3645,Z7715,Z3645,Z3645⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5248 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1496,Z6104,Z1496,Z1496⟩,⟨(R u20 Z2670 20),(R Z6891 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3875⟩,⟨⟨(R u71 Z742 71),(R Z5392 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z6392,Z1791,Z1791⟩,⟨(R u121 Z2954 121),Z7093,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4260 u90 90)⟩,⟨⟨Z1032,Z5560,Z1032,Z1032⟩,⟨Z2177,Z6622,Z2177,Z2177⟩,⟨Z3321,Z7494,Z3321,Z3321⟩,(R Z4607 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4866 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),Z5950,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2556,Z6812,Z2556,Z2556⟩,⟨Z3722,(R Z7750 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z392 1),Z5286,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,Z6162,Z1585,Z1585⟩,⟨Z2723,Z6924,Z2723,Z2723⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5434 u32 32) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7122,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4324 u100 100)⟩,⟨⟨Z1074,(R Z5611 u32 32),Z1074,Z1074⟩,⟨(R u48 Z2243 48),Z6700,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3386,(R Z7530 u28 28),Z3386,Z3386⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5193 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1375,Z5996,Z1375,Z1375⟩,⟨(R Z2608 u118 118),Z6837,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3780,Z7829,Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5328 u90 90) u100 100),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1659,Z6240,Z1659,Z1659⟩,⟨(R u62 Z2790 62),Z6978,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5471,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1959 102),(R Z6496 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7174,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4392⟩,⟨⟨Z1107,(R Z5666 u100 100),Z1107,Z1107⟩,⟨Z2295,Z6732,Z2295,Z2295⟩,⟨Z3509,Z7584,Z3509,Z3509⟩,(R (R (R (R Z4786 u12 12) u32 32) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5217,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6052,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2646,Z6861,Z2646,Z2646⟩,Z3833⟩,⟨⟨(R u14 Z606 14),(R (R Z5355 u90 90) u100 100),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1735 u38 38),Z6352,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7055,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,Z4196⟩,⟨⟨(R Z967 u84 84),(R Z5519 u32 32),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2115 121),(R Z6554 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7290,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4508 u100 100)⟩,⟨⟨(R u7 Z1141 7),(R Z5756 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2346,Z6755,Z2346,Z2346⟩,⟨Z3572,Z7616,Z3572,Z3572⟩,(R (R Z4808 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u120 Z1217 120),Z5824,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2509 57),Z6798,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,(R Z7735 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5253 u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u126 Z1530 126),Z6118,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2680,Z6895,Z2680,Z2680⟩,Z3879⟩,⟨⟨(R u71 Z749 71),(R Z5404 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6400,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2958 121),(R Z7097 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4275 u90 90)⟩,⟨⟨Z1049,Z5572,Z1049,Z1049⟩,⟨Z2186,Z6644,Z2186,Z2186⟩,⟨Z3331,Z7508,Z3331,Z3331⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4872 u12 12) u76 76) u107 107),Z35,Z35⟩,⟨(R Z1312 u28 28),Z5962,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2576,Z6817,Z2576,Z2576⟩,⟨Z3738,(R Z7763 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z415 65),Z5298,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1602 u127 127),Z6184,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2740 u61 61),Z6930,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5439 u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u38 38),Z6452,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7128 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4340⟩,⟨⟨Z1079,(R (R Z5617 u32 32) u107 107),Z1079,Z1079⟩,⟨(R u48 Z2248 48),Z6712,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3424,Z7543,Z3424,Z3424⟩,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5198 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1385,Z6008,Z1385,Z1385⟩,⟨Z2619,(R Z6842 u28 28),Z2619,Z2619⟩,Z3787⟩,⟨⟨Z493,(R Z5334 u90 90),Z493,Z493⟩,⟨(R u65 Z1689 65),Z6252,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2837,Z7016,Z2837,Z2837⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),Z5484,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1968 102),Z6506,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7202,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4404⟩,⟨⟨Z1114,(R (R Z5674 u100 100) u107 107),Z1114,Z1114⟩,⟨(R (R Z2318 u46 46) u61 61),Z6739,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,(R Z7590 u28 28),Z3522,Z3522⟩,(R (R (R Z4791 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5225,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1464,(R Z6064 u28 28),Z1464,Z1464⟩,⟨Z2655,Z6867,Z2655,Z2655⟩,Z3854⟩,⟨⟨Z641,(R (R Z5361 u90 90) u100 100),Z641,Z641⟩,⟨(R u102 Z1755 102),Z6360,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2939 57),Z7060,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4202 u32 32)⟩,⟨⟨(R u20 Z973 20),(R Z5526 u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2128 121),(R Z6568 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z7310 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4567⟩,⟨⟨(R u7 Z1148 7),Z5763,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6760,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3589,(R Z7643 u28 28),Z3589,Z3589⟩,(R (R (R Z4814 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),Z5833,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2538 121),Z6803,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3668,(R Z7740 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z324 71),Z5271,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,Z6134,Z1553,Z1553⟩,⟨(R u120 Z2693 120),Z6900,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3883⟩,⟨⟨(R u1 Z817 1),(R Z5419 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,(R Z6412 u28 28),Z1826,Z1826⟩,⟨(R u121 Z2962 121),Z7103,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4290 u90 90)⟩,⟨⟨Z1056,Z5582,Z1056,Z1056⟩,⟨Z2196,Z6652,Z2196,Z2196⟩,⟨Z3351,Z7520,Z3351,Z3351⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4879 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,Z5976,Z1358,Z1358⟩,⟨Z2584,Z6822,Z2584,Z2584⟩,⟨Z3758,(R Z7768 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z424 65),(R Z5313 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1634,(R Z6196 u28 28),Z1634,Z1634⟩,⟨(R Z2745 u61 61),Z6957,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R (R Z4000 u12 12) u32 32) u76 76)⟩,⟨⟨(R u20 Z868 20),(R Z5448 u100 100),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u102 Z1903 102),Z6464,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7154,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4364⟩,⟨⟨Z1092,(R (R Z5623 u32 32) u107 107),Z1092,Z1092⟩,⟨Z2256,Z6720,Z2256,Z2256⟩,⟨Z3443,Z7561,Z3443,Z3443⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R Z5203 u90 90),Z87,Z87⟩,⟨Z1391,Z6022,Z1391,Z1391⟩,⟨Z2632,(R Z6847 u28 28),Z2632,Z2632⟩,Z3805⟩,⟨⟨(R Z519 u15 15),(R (R (R Z5343 u32 32) u90 90) u107 107),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1698 65),Z6264,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2848 u56 56),Z7031,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨(R u20 Z926 20),Z5499,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1993 7),Z6524,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,(R Z7217 u28 28),Z3107,Z3107⟩,Z4416⟩,⟨⟨(R Z1126 u118 118),(R Z5683 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2330,Z6746,Z2330,Z2330⟩,⟨Z3534,(R Z7595 u28 28),Z3534,Z3534⟩,(R (R (R Z4797 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5235 u32 32) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6076,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2661,Z6880,Z2661,Z2661⟩,Z3861⟩,⟨⟨(R Z649 u78 78),(R Z5377 u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1762 u100 100),Z6368,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2946 57),Z7065,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4230⟩,⟨⟨(R u20 Z980 20),(R Z5542 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2159 u46 46),Z6592,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3229 63),Z7325,(R u63 Z3229 63),(R u63 Z3229 63)⟩,Z4576⟩,⟨⟨(R u71 Z1163 71),Z5775,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2406 48),Z6767,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3596,(R Z7693 u28 28),Z3596,Z3596⟩,(R (R Z4820 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4828 u12 12) u32 32) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1172 71),(R Z5792 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6773,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3633,Z7708,Z3633,Z3633⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5242 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1481,Z6096,Z1481,Z1481⟩,⟨Z2666,Z6888,Z2666,Z2666⟩,Z3868⟩,⟨⟨(R u14 Z657 14),(R (R Z5386 u90 90) u107 107),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1787,Z6378,Z1787,Z1787⟩,⟨(R u121 Z2951 121),Z7087,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4248⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5553 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2166,Z6604,Z2166,Z2166⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7392,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4862 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),Z5902,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2548 121),Z6809,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z7746 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5280 u107 107),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1581,Z6148,Z1581,Z1581⟩,⟨Z2719,Z6919,Z2719,Z2719⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z5427,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,Z6428,Z1834,Z1834⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4307 u90 90)⟩,⟨⟨Z1070,(R (R Z5594 u32 32) u100 100),Z1070,Z1070⟩,⟨Z2210,Z6672,Z2210,Z2210⟩,⟨Z3382,(R Z7527 u28 28),Z3382,Z3382⟩,Z4687⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4894 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1372,Z5988,Z1372,Z1372⟩,⟨Z2596,Z6832,Z2596,Z2596⟩,⟨Z3775,Z7822,Z3775,Z3775⟩⟩,⟨⟨Z440,(R Z5321 u90 90),Z440,Z440⟩,⟨(R (R Z1656 u80 80) u128 128),Z6224,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2770 u118 118),Z6965,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨Z884,Z5467,Z884,Z884⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6486,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z3046 121),Z7168,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4388 u107 107)⟩,⟨⟨Z1103,(R Z5641 u32 32),Z1103,Z1103⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6727,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5212,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6036,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2642,Z6856,Z2642,Z2642⟩,Z3823⟩,⟨⟨(R Z545 u107 107),(R (R Z5350 u32 32) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1712,Z6288,Z1712,Z1712⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7050,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z961,(R Z5515 u32 32),Z961,Z961⟩,⟨(R u57 Z2086 57),(R Z6536 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3123 u128 128),(R Z7253 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u7 Z1135 7),(R Z5700 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2342,Z6752,Z2342,Z2342⟩,⟨Z3568,Z7612,Z3568,Z3568⟩,(R (R (R Z4804 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4833 u12 12) u32 32) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1182,(R Z5807 u107 107),Z1182,Z1182⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6795,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3647,Z7716,Z3647,Z3647⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5249 u100 100) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1497,Z6108,Z1497,Z1497⟩,⟨Z2674,Z6892,Z2674,Z2674⟩,Z3876⟩,⟨⟨(R u71 Z745 71),(R Z5393 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6394,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2955 121),Z7094,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4264 u32 32) u90 90)⟩,⟨⟨Z1044,Z5561,Z1044,Z1044⟩,⟨Z2180,Z6628,Z2180,Z2180⟩,⟨Z3322,Z7497,Z3322,Z3322⟩,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u90 90),Z5956,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2560,Z6814,Z2560,Z2560⟩,⟨Z3733,(R Z7751 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z398 1),Z5287,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1590,Z6168,Z1590,Z1590⟩,⟨Z2729,Z6925,Z2729,Z2729⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5435 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z6444,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7124,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4331⟩,⟨⟨Z1075,(R Z5612 u32 32),Z1075,Z1075⟩,⟨Z2244,Z6704,Z2244,Z2244⟩,⟨Z3388,Z7535,Z3388,Z3388⟩,Z4715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5194 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1376,Z5998,Z1376,Z1376⟩,⟨(R Z2611 u118 118),(R Z6839 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3782,Z7830,Z3782,Z3782⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5330 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),Z6244,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6985,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5476 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6500,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3071,Z7175,Z3071,Z3071⟩,Z4399⟩,⟨⟨Z1108,(R Z5668 u100 100),Z1108,Z1108⟩,⟨Z2310,Z6735,Z2310,Z2310⟩,⟨Z3512,Z7586,Z3512,Z3512⟩,(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5218,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1447,Z6056,Z1447,Z1447⟩,⟨Z2647,Z6863,Z2647,Z2647⟩,Z3835⟩,⟨⟨(R u14 Z609 14),(R (R Z5357 u90 90) u100 100),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u102 Z1743 102),Z6354,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7056,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4199⟩,⟨⟨(R Z968 u84 84),(R Z5522 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2117 121),(R Z6560 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7307,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R Z4554 u107 107)⟩,⟨⟨(R u7 Z1143 7),(R Z5757 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2347,Z6756,Z2347,Z2347⟩,⟨Z3574,Z7622,Z3574,Z3574⟩,(R (R Z4809 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1223 120),Z5826,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2512 57),Z6799,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R Z7737 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u102 Z292 102),(R Z5256 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u126 Z1535 126),Z6120,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u20 Z2681 20),Z6897,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3880⟩,⟨⟨(R u71 Z751 71),(R Z5406 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z6404,Z1820,Z1820⟩,⟨(R u121 Z2959 121),Z7099,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4276 u90 90)⟩,⟨⟨Z1051,Z5573,Z1051,Z1051⟩,⟨Z2187,Z6646,Z2187,Z2187⟩,⟨Z3333,(R Z7512 u28 28),Z3333,Z3333⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5964,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2579,Z6818,Z2579,Z2579⟩,⟨Z3739,(R Z7764 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z418 65),Z5301,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u127 127),Z6188,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2741 u61 61),(R Z6949 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z859,(R Z5441 u32 32),Z859,Z859⟩,⟨(R Z1895 u38 38),(R Z6456 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3020 57),(R Z7133 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4348⟩,⟨⟨Z1082,(R (R Z5619 u32 32) u107 107),Z1082,Z1082⟩,⟨Z2250,Z6713,Z2250,Z2250⟩,⟨Z3425,Z7548,Z3425,Z3425⟩,(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5199 u90 90) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,Z6014,Z1388,Z1388⟩,⟨Z2620,(R Z6844 u28 28),Z2620,Z2620⟩,Z3789⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5336 u90 90),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u65 Z1692 65),(R Z6254 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2839 63),Z7023,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5486,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6508,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7204,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4407⟩,⟨⟨Z1119,(R (R Z5678 u100 100) u107 107),Z1119,Z1119⟩,⟨(R (R Z2319 u46 46) u61 61),Z6741,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩,(R (R (R Z4793 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5227,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6068,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2657,Z6868,Z2657,Z2657⟩,Z3858⟩,⟨⟨Z644,(R (R Z5373 u90 90) u107 107),Z644,Z644⟩,⟨(R u102 Z1756 102),(R Z6362 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u57 Z2940 57),Z7061,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4213⟩,⟨⟨(R u20 Z974 20),(R Z5527 u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2136,Z6572,Z2136,Z2136⟩,⟨(R u126 Z3206 126),Z7313,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4568⟩,⟨⟨(R u7 Z1149 7),Z5764,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨Z3591,(R Z7650 u28 28),Z3591,Z3591⟩,(R (R Z4816 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 Z1242 57),Z5853,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),Z6804,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7741 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z325 71),Z5272,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1566 63),Z6136,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2694,Z6903,Z2694,Z2694⟩,Z3884⟩,⟨⟨(R u1 Z823 1),Z5421,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z6416,Z1827,Z1827⟩,⟨(R u121 Z2963 121),Z7105,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4291 u90 90)⟩,⟨⟨Z1058,(R (R Z5588 u32 32) u100 100),Z1058,Z1058⟩,⟨Z2198,Z6658,Z2198,Z2198⟩,⟨Z3352,(R Z7522 u28 28),Z3352,Z3352⟩,Z4635⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4881 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1360,Z5980,Z1360,Z1360⟩,⟨Z2585,Z6823,Z2585,Z2585⟩,⟨Z3759,Z7799,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5314 u32 32) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1637,Z6200,Z1637,Z1637⟩,⟨Z2761,Z6958,Z2761,Z2761⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨(R u20 Z875 20),(R Z5449 u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u102 Z1905 102),Z6466,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7155,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4372 u32 32)⟩,⟨⟨Z1095,(R Z5626 u32 32),Z1095,Z1095⟩,⟨(R u48 Z2259 48),(R Z6721 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3445,Z7562,Z3445,Z3445⟩,(R (R (R Z4775 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5204 u90 90),Z88,Z88⟩,⟨Z1392,Z6024,Z1392,Z1392⟩,⟨Z2634,Z6850,Z2634,Z2634⟩,Z3806⟩,⟨⟨(R Z540 u76 76),(R (R Z5344 u32 32) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),Z6268,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2852 120),Z7032,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4035 u12 12) u76 76)⟩,⟨⟨Z943,(R (R Z5509 u32 32) u100 100),Z943,Z943⟩,⟨(R u7 Z1995 7),Z6526,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3117,Z7219,Z3117,Z3117⟩,(R (R Z4422 u32 32) u100 100)⟩,⟨⟨(R Z1127 u118 118),(R Z5685 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2332,Z6747,Z2332,Z2332⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5237 u32 32),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1475,Z6080,Z1475,Z1475⟩,⟨Z2662,Z6881,Z2662,Z2662⟩,Z3862⟩,⟨⟨(R Z650 u78 78),(R Z5378 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨(R u57 Z2947 57),Z7066,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4238⟩,⟨⟨(R u20 Z982 20),Z5543,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2161 u46 46),Z6594,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 Z3230 63),(R Z7333 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩,Z4582⟩,⟨⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6768,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3610,(R Z7694 u28 28),Z3610,Z3610⟩,(R (R Z4821 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4829 u12 12) u32 32) u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1174 71),(R Z5802 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6776,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3642,Z7710,Z3642,Z3642⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5243 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1487,Z6100,Z1487,Z1487⟩,⟨Z2668,Z6889,Z2668,Z2668⟩,Z3873⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5388 u90 90) u107 107),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1788,Z6380,Z1788,Z1788⟩,⟨(R u121 Z2952 121),Z7091,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4256 u90 90)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5554 u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2173,Z6614,Z2173,Z2173⟩,⟨Z3319,Z7490,Z3319,Z3319⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4863 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1277 121),Z5906,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2550 121),Z6810,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3715,(R Z7747 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z387,(R Z5281 u107 107),Z387,Z387⟩,⟨Z1582,Z6158,Z1582,Z1582⟩,⟨Z2720,Z6920,Z2720,Z2720⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5431 u32 32) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,Z6434,Z1838,Z1838⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7120,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4308 u90 90)⟩,⟨⟨Z1072,(R (R Z5596 u32 32) u100 100),Z1072,Z1072⟩,⟨Z2212,Z6690,Z2212,Z2212⟩,⟨Z3384,(R Z7528 u28 28),Z3384,Z3384⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4896 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1373,(R Z5990 u28 28),Z1373,Z1373⟩,⟨Z2602,Z6835,Z2602,Z2602⟩,⟨Z3776,Z7827,Z3776,Z3776⟩⟩,⟨⟨(R u14 Z459 14),(R Z5325 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6228,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u62 Z2777 62),(R Z6972 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨Z897,Z5468,Z897,Z897⟩,⟨(R u102 Z1955 102),Z6488,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z3048 121),Z7170,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4390⟩,⟨⟨Z1104,(R Z5645 u32 32),Z1104,Z1104⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6728,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩,(R (R (R Z4784 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5214,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6040,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2643,Z6857,Z2643,Z2643⟩,Z3824⟩,⟨⟨Z599,(R (R Z5353 u90 90) u100 100),Z599,Z599⟩,⟨Z1726,Z6292,Z1726,Z1726⟩,⟨(R u120 Z2911 120),Z7051,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5516 u32 32),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),(R Z6544 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7270,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4506 u100 100)⟩,⟨⟨(R u7 Z1137 7),(R Z5753 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2344,Z6753,Z2344,Z2344⟩,⟨Z3569,Z7614,Z3569,Z3569⟩,(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4834 u12 12) u32 32) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1206 u8 8) u32 32) u56 56),(R Z5812 u107 107),(R (R (R Z1206 u8 8) u32 32) u56 56),(R (R (R Z1206 u8 8) u32 32) u56 56)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R Z6796 u28 28),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,⟨Z3649,Z7727,Z3649,Z3649⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5250 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1498,Z6114,Z1498,Z1498⟩,⟨(R u20 Z2675 20),Z6893,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3877⟩,⟨⟨(R u71 Z746 71),(R Z5395 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6396,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2956 121),Z7095,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z1046,Z5562,Z1046,Z1046⟩,⟨Z2183,Z6632,Z2183,Z2183⟩,⟨Z3326,Z7499,Z3326,Z3326⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5958,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2567,Z6815,Z2567,Z2567⟩,⟨Z3735,(R Z7752 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z404 1),Z5288,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1591,Z6172,Z1591,Z1591⟩,⟨Z2731,Z6926,Z2731,Z2731⟩,(R (R Z3993 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5437 u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z6446,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7126,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4332⟩,⟨⟨Z1076,(R Z5613 u32 32),Z1076,Z1076⟩,⟨Z2245,Z6708,Z2245,Z2245⟩,⟨Z3390,Z7539,Z3390,Z3390⟩,Z4716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5195 u32 32) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1378,Z6000,Z1378,Z1378⟩,⟨(R Z2612 u118 118),(R Z6840 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3784,Z7849,Z3784,Z3784⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5331 u90 90) u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1666 1),Z6245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,(R Z6992 u28 28),Z2825,Z2825⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),Z5482,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6502,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3092 u64 64),Z7180,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4400⟩,⟨⟨Z1110,(R Z5670 u100 100),Z1110,Z1110⟩,⟨Z2313,Z6737,Z2313,Z2313⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩,(R (R (R Z4789 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5222 u32 32),Z141,Z141⟩,⟨Z1459,Z6060,Z1459,Z1459⟩,⟨Z2649,Z6865,Z2649,Z2649⟩,Z3837⟩,⟨⟨(R Z625 u15 15),(R (R Z5358 u90 90) u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u102 Z1744 102),Z6356,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2935 57),Z7057,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4200⟩,⟨⟨Z969,(R (R Z5523 u100 100) u107 107),Z969,Z969⟩,⟨(R u121 Z2119 121),(R Z6562 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z7308,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4556 u107 107)⟩,⟨⟨(R u7 Z1145 7),(R Z5759 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2380 126),Z6757,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3575,Z7627,Z3575,Z3575⟩,(R (R Z4811 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5828,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2518 57),Z6800,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R Z7738 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5268 u107 107),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u126 Z1541 126),Z6128,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u20 Z2682 20),Z6898,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3881⟩,⟨⟨(R Z754 u80 80),(R Z5410 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1821,Z6408,Z1821,Z1821⟩,⟨(R u121 Z2960 121),Z7100,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z1053,Z5575,Z1053,Z1053⟩,⟨Z2188,Z6648,Z2188,Z2188⟩,⟨Z3339,Z7515,Z3339,Z3339⟩,Z4628⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4877 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z5968,Z1341,Z1341⟩,⟨Z2581,(R Z6819 u28 28),Z2581,Z2581⟩,⟨Z3741,(R Z7765 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z421 65),Z5305,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u127 127),Z6192,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2743 u61 61),Z6955,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R (R (R Z3998 u12 12) u32 32) u76 76)⟩,⟨⟨Z864,(R Z5444 u100 100),Z864,Z864⟩,⟨Z1897,Z6460,Z1897,Z1897⟩,⟨(R u57 Z3021 57),Z7145,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4352⟩,⟨⟨Z1083,(R (R Z5620 u32 32) u107 107),Z1083,Z1083⟩,⟨(R u48 Z2253 48),Z6714,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3427,Z7549,Z3427,Z3427⟩,(R (R (R Z4771 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5200 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,Z6016,Z1389,Z1389⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩,Z3801⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z5340 u32 32) u90 90) u100 100),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u65 Z1694 65),(R Z6256 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2840 63),Z7025,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z917,Z5494,Z917,Z917⟩,⟨(R u7 Z1990 7),Z6512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3105,(R Z7205 u28 28),Z3105,Z3105⟩,Z4408⟩,⟨⟨(R Z1124 u118 118),(R Z5681 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6742,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3528,(R Z7593 u28 28),Z3528,Z3528⟩,(R (R (R Z4794 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z5229,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6072,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2658,Z6878,Z2658,Z2658⟩,Z3859⟩,⟨⟨(R Z646 u78 78),(R Z5374 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u102 Z1757 102),(R Z6364 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2941 57),Z7062,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4216⟩,⟨⟨(R u20 Z976 20),(R Z5528 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2151,Z6576,Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z7318,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4574⟩,⟨⟨(R u71 Z1158 71),Z5766,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2402 48),Z6765,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3593,(R Z7688 u28 28),Z3593,Z3593⟩,(R (R (R Z4817 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1244 57),Z5855,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2542 121),Z6806,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,(R Z7742 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z327 71),Z5273,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u63 Z1568 63),Z6138,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u120 Z2697 120),Z6909,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3885⟩,⟨⟨(R u1 Z825 1),Z5423,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1828,Z6420,Z1828,Z1828⟩,⟨(R u121 Z2964 121),Z7106,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4298 u90 90)⟩,⟨⟨Z1060,(R (R (R Z5589 u32 32) u100 100) u107 107),Z1060,Z1060⟩,⟨Z2204,Z6664,Z2204,Z2204⟩,⟨Z3355,(R Z7523 u28 28),Z3355,Z3355⟩,Z4636⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4889 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1363 u28 28),Z5982,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2586,Z6826,Z2586,Z2586⟩,⟨Z3760,Z7801,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5315 u90 90) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1643,Z6202,Z1643,Z1643⟩,⟨(R Z2766 u118 118),(R Z6961 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u20 Z877 20),(R Z5450 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1923 u103 103),Z6468,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7156,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4376 u100 100)⟩,⟨⟨(R Z1098 u30 30),(R Z5628 u32 32),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6722,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3451,Z7563,Z3451,Z3451⟩,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1393,Z6028,Z1393,Z1393⟩,⟨Z2635,Z6852,Z2635,Z2635⟩,Z3808⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5346 u32 32) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),Z6272,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2855 120),Z7034,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z954,(R Z5511 u32 32),Z954,Z954⟩,⟨(R u7 Z1996 7),Z6528,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u128 128),Z7224,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4448 u32 32)⟩,⟨⟨(R Z1128 u118 118),(R Z5693 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2334,Z6748,Z2334,Z2334⟩,⟨Z3563,Z7605,Z3563,Z3563⟩,(R (R (R Z4800 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5238 u32 32) u107 107),Z194,Z194⟩,⟨Z1476,Z6086,Z1476,Z1476⟩,⟨Z2663,Z6884,Z2663,Z2663⟩,Z3863⟩,⟨⟨Z651,(R Z5380 u90 90),Z651,Z651⟩,⟨Z1767,Z6372,Z1767,Z1767⟩,⟨(R (R u57 Z2948 57) u61 61),Z7067,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4239⟩,⟨⟨(R u20 Z983 20),Z5545,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2162 u46 46),Z6596,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 Z3231 63),(R Z7354 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4583⟩,⟨⟨(R u71 Z1167 71),Z5784,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6769 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3613,(R Z7695 u28 28),Z3613,Z3613⟩,(R (R Z4822 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4830 u12 12) u32 32) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1175 71),(R Z5803 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6793,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3644,Z7714,Z3644,Z3644⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5245 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1495,Z6102,Z1495,Z1495⟩,⟨Z2669,Z6890,Z2669,Z2669⟩,Z3874⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5391 u90 90),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1790,Z6390,Z1790,Z1790⟩,⟨(R u121 Z2953 121),Z7092,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4259 u90 90)⟩,⟨⟨Z1023,(R Z5555 u107 107),Z1023,Z1023⟩,⟨Z2175,Z6620,Z2175,Z2175⟩,⟨Z3320,(R Z7491 u28 28),Z3320,Z3320⟩,(R Z4606 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4864 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),Z5918,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2551 121),Z6811,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3716,(R Z7748 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z389 1),(R Z5283 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1584,Z6160,Z1584,Z1584⟩,⟨Z2722,(R Z6922 u28 28),Z2722,Z2722⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5433 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1839 u40 40),Z6440,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7121,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4316⟩,⟨⟨Z1073,(R Z5609 u32 32),Z1073,Z1073⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨Z3385,(R Z7529 u28 28),Z3385,Z3385⟩,Z4696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4899 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1374,(R Z5992 u28 28),Z1374,Z1374⟩,⟨(R Z2607 u118 118),Z6836,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3778,Z7828,Z3778,Z3778⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5327 u32 32) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6232,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u62 Z2781 62),Z6976,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z909,Z5469,Z909,Z909⟩,⟨(R u102 Z1957 102),Z6492,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3059 121),Z7172,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4391⟩,⟨⟨Z1105,(R Z5648 u32 32),Z1105,Z1105⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6731,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3505,Z7581,Z3505,Z3505⟩,(R (R (R Z4785 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5216,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6048,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2645,Z6859,Z2645,Z2645⟩,Z3830⟩,⟨⟨(R u14 Z605 14),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1734 u38 38),Z6350,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7054,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z5517 u32 32),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2095 57),(R Z6548 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7287,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4507 u100 100)⟩,⟨⟨(R u7 Z1139 7),(R Z5755 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2345,(R Z6754 u28 28),Z2345,Z2345⟩,⟨Z3570,Z7615,Z3570,Z3570⟩,(R (R Z4807 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 Z1212 120),Z5823,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2507,Z6797,Z2507,Z2507⟩,⟨Z3651,(R Z7734 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z247,(R Z5252 u100 100),Z247,Z247⟩,⟨Z1499,Z6116,Z1499,Z1499⟩,⟨(R u20 Z2676 20),Z6894,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3878⟩,⟨⟨(R u71 Z748 71),(R Z5403 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6398,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2957 121),Z7096,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4274 u90 90)⟩,⟨⟨Z1047,Z5564,Z1047,Z1047⟩,⟨Z2185,Z6638,Z2185,Z2185⟩,⟨Z3328,(R Z7502 u28 28),Z3328,Z3328⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5960,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2573,Z6816,Z2573,Z2573⟩,⟨Z3737,(R Z7753 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z405 1),Z5290,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1601 u127 127),Z6180,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2735,Z6928,Z2735,Z2735⟩,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5438 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u38 38),Z6448,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,Z7127,Z3018,Z3018⟩,(R Z4336 u107 107)⟩,⟨⟨Z1077,(R Z5615 u32 32),Z1077,Z1077⟩,⟨(R u48 Z2247 48),Z6710,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3422,Z7542,Z3422,Z3422⟩,(R (R (R Z4768 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5196 u90 90) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1384,Z6004,Z1384,Z1384⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩,Z3786⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5332 u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1672 1),Z6248,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2836 63),(R Z7000 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5483,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6504,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7186,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4402⟩,⟨⟨Z1113,(R (R Z5672 u100 100) u107 107),Z1113,Z1113⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5223 u100 100),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1461,(R Z6062 u28 28),Z1461,Z1461⟩,⟨Z2652,Z6866,Z2652,Z2652⟩,Z3840⟩,⟨⟨Z637,(R (R Z5359 u90 90) u100 100),Z637,Z637⟩,⟨Z1746,Z6358,Z1746,Z1746⟩,⟨(R u57 Z2936 57),(R Z7058 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4201 u32 32)⟩,⟨⟨(R u20 Z971 20),(R Z5524 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2126 121),(R Z6564 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z7309,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4566⟩,⟨⟨(R u7 Z1146 7),Z5762,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6758,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3579,Z7628,Z3579,Z3579⟩,(R (R (R Z4813 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,Z5830,Z1235,Z1235⟩,⟨(R u121 Z2535 121),Z6802,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7739 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u15 15),Z5269,(R (R (R u7 Z317 7) u8 8) u15 15),(R (R (R u7 Z317 7) u8 8) u15 15)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6130 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u20 Z2686 20),Z6899,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3882⟩,⟨⟨Z811,(R Z5418 u32 32),Z811,Z811⟩,⟨Z1822,(R Z6410 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2961 121),Z7101,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4283 u90 90)⟩,⟨⟨Z1054,Z5577,Z1054,Z1054⟩,⟨Z2194,Z6650,Z2194,Z2194⟩,⟨Z3341,Z7518,Z3341,Z3341⟩,Z4630⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4878 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,Z5974,Z1353,Z1353⟩,⟨Z2582,Z6820,Z2582,Z2582⟩,⟨Z3756,(R Z7767 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z422 65),Z5308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u127 127),(R Z6194 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2744 u61 61),Z6956,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R (R Z3999 u12 12) u32 32) u76 76)⟩,⟨⟨(R u20 Z866 20),(R Z5446 u100 100),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u102 Z1902 102),Z6462,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3022 57),Z7149,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4356⟩,⟨⟨Z1088,(R (R Z5621 u32 32) u107 107),Z1088,Z1088⟩,⟨(R u48 Z2254 48),Z6715,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3430,Z7550,Z3430,Z3430⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5202 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,Z6020,Z1390,Z1390⟩,⟨Z2629,(R Z6846 u28 28),Z2629,Z2629⟩,Z3803⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z5342 u32 32) u90 90),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u65 Z1695 65),Z6260,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2842 63),Z7026,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u20 Z922 20),Z5495,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1992 7),Z6518,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,Z7216,Z3106,Z3106⟩,Z4415⟩,⟨⟨(R Z1125 u118 118),(R Z5682 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2321 u61 61),Z6744,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3531,(R Z7594 u28 28),Z3531,Z3531⟩,(R (R (R Z4795 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5231,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6074,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2660,Z6879,Z2660,Z2660⟩,Z3860⟩,⟨⟨(R Z647 u78 78),(R Z5376 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1758,Z6366,Z1758,Z1758⟩,⟨(R u57 Z2945 57),Z7064,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u20 Z977 20),(R Z5530 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2157 u46 46),Z6580,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7322 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4575⟩,⟨⟨(R u71 Z1161 71),Z5774,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6766,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3595,(R Z7690 u28 28),Z3595,Z3595⟩,(R (R Z4818 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1248 57),Z5858,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2544 121),Z6807,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3708,(R Z7744 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z328 71),Z5275,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6142,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u120 Z2703 120),Z6915,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3886⟩,⟨⟨(R u1 Z827 1),Z5425,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1832,Z6422,Z1832,Z1832⟩,⟨Z2965,Z7107,Z2965,Z2965⟩,(R Z4300 u90 90)⟩,⟨⟨Z1064,(R (R Z5592 u32 32) u100 100),Z1064,Z1064⟩,⟨Z2207,Z6666,Z2207,Z2207⟩,⟨Z3372,(R Z7524 u28 28),Z3372,Z3372⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4890 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1365 u28 28),Z5984,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2589,(R Z6829 u28 28),Z2589,Z2589⟩,⟨Z3762,Z7813,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z431 65),(R Z5317 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1654 u128 128),Z6208,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2767 u118 118),Z6963,(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u20 Z879 20),(R Z5452 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6472,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u57 Z3032 57),Z7161,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4383⟩,⟨⟨(R Z1101 u30 30),(R Z5638 u32 32),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6724,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3452,Z7564,Z3452,Z3452⟩,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5208,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1427,Z6030,Z1427,Z1427⟩,⟨Z2637,Z6853,Z2637,Z2637⟩,Z3811⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5347 u32 32) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),Z6281,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2858 120),Z7037,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z956,(R (R Z5512 u32 32) u107 107),Z956,Z956⟩,⟨(R u7 Z1997 7),Z6532,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u128 128),Z7240,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4452 u32 32)⟩,⟨⟨Z1129,(R Z5696 u100 100),Z1129,Z1129⟩,⟨Z2336,Z6750,Z2336,Z2336⟩,⟨Z3564,Z7608,Z3564,Z3564⟩,(R (R (R Z4801 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5239 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1478,Z6092,Z1478,Z1478⟩,⟨Z2664,Z6885,Z2664,Z2664⟩,Z3864⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5382 u90 90) u107 107),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1770,Z6374,Z1770,Z1770⟩,⟨(R u121 Z2949 121),(R Z7085 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4246⟩,⟨⟨(R u20 Z986 20),Z5547,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2163,Z6600,Z2163,Z2163⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7355 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4584⟩,⟨⟨(R u71 Z1169 71),(R Z5790 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 Z2413 63),Z6770,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3620,(R Z7696 u28 28),Z3620,Z3620⟩,(R (R Z4824 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28297 ok28297)
