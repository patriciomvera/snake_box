import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s37927 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 891813891624452122) (lf 90117)) (node (lf 55528894341157) (lf 900814488574951468) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 9371927890719907987540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941677) (lf 138002266128458) (lf 1941677) (lf 1941677))) (node (node (lf 614411) (lf 5100699659) (lf 1071957877524906022) (lf 614411)) (node (lf 8707709976289488486564) (lf 109958276907060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 1103472077786349576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 7969741112153366380552) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 1144016568389681163) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 8043735279319965663286) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224362949183415074970) (lf 1130496975025029142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 7453205258689818394636) (lf 3227913) (lf 3227913))) (node (node (lf 981871590588432522) (lf 1117015860944044043) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 954873077803089992) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 101166210785318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 7453250299084138692628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3539321) (lf 828755800662294560) (lf 1335431)) (node (lf 1035927981061849222) (lf 1144008871808434220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 8412724223781565628506) (lf 7449731147) (lf 7449731147)) (node (lf 16040960177) (lf 7453115184498247565320) (lf 16040960177) (lf 16040960177))) (node (node (lf 385041) (lf 9329000500) (lf 101166881767472) (lf 385041)) (node (lf 11879702699) (lf 1117009263874179124) (lf 11879702699) (lf 11879702699)) (node (lf 999917878626533526) (lf 1130525561388253192) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 136905573990584) (lf 909801896486092808) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1252017190627065862) (lf 116557561364556) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1126003273486450858) (lf 9150593966940080570422) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123160135155924) (lf 1130496975293464602) (lf 123160135155924) (lf 123160135155924)) (node (lf 3293463) (lf 7969741114352389636108) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 126450951569419) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 8412697192288196706376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 138000118300714) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424585) (lf 972858890352525332) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630618117) (lf 116557561364487) (lf 828755800930730020) (lf 4630618117)) (node (lf 32438613270563) (lf 8486529189186280128556) (lf 32438613270563) (lf 32438613270563)) (node (lf 1843407) (lf 9150612004428334268512) (lf 1843407) (lf 1843407)) (node (lf 2056437) (lf 675614717875765256) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 1026920779659116598) (lf 130854232637544) (lf 1433759)) (node (lf 1466419) (lf 126450951569460) (lf 1466419) (lf 1466419)) (node (lf 1777877) (lf 138001058463756) (lf 1777877) (lf 1777877)) (node (lf 2007261) (lf 6051198665889813790732) (lf 2007261) (lf 2007261))) (node (node (lf 10805764233) (lf 1008922874092453972) (lf 10805764233) (lf 10805764233)) (node (lf 11732696719070564040734) (lf 900822187169611834) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612367) (lf 137999447212064) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 7969903243938975268876) (lf 3309863) (lf 3309863))) (node (node (lf 999887088878043286) (lf 1144050654123114616) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1646665) (lf 9371981927318366765128) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 1103503966308384816) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277145) (lf 909828289865531414) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 1026915282369413164) (lf 972867686445547556) (lf 188423)) (node (lf 26941055131661) (lf 100062672109620) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 134700107522068) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 720650714149552136) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 981886982408585274) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 7822320307239519846454) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909905947) (lf 1130496974890811412) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204511772894) (lf 7453160222693544607756) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 972865490509791368) (lf 1026940568519524363) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5570650179) (lf 9150566947541339553850) (lf 5570650179) (lf 5570650179)) (node (lf 15101272225) (lf 101166076616740) (lf 15101272225) (lf 15101272225)) (node (lf 3309873) (lf 6272613642368306118676) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 7822239236948668891180) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 123152416637004) (lf 14564270277) (lf 14564270277)) (node (lf 61030076801067) (lf 16442523710) (lf 61030076801067) (lf 61030076801067)) (node (lf 3514795) (lf 7305649328194964455450) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 909811792090742810) (lf 286731)) (node (lf 125355869642914) (lf 8412616112101741101100) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 9150593983432754987092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833871) (lf 1130534362850115672) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 116557561364532) (lf 8191264187117543702566) (lf 1663115)) (node (lf 8707709976289488437388) (lf 119852807847988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967054535) (lf 1130496974085505032) (lf 14967054535) (lf 14967054535)) (node (lf 2023655) (lf 7453250292487068925960) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 954873077803057159) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 954863183674900534) (lf 1515703) (lf 1515703)) (node (lf 6241869909) (lf 1130512368188047382) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301))) (node (node (lf 2214813717) (lf 1144037459983581280) (lf 2214813717) (lf 2214813717)) (node (lf 97926090784102505085681668) (lf 1035937872303718472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497681061) (lf 1130511269750145062) (lf 130307497681061) (lf 130307497681061)) (node (lf 3309887) (lf 101165002375188) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3391869) (lf 101165807681568) (lf 1597579)) (node (lf 2617548809) (lf 954857686116761644) (lf 2617548809) (lf 2617548809)) (node (lf 1695947) (lf 8486529214475047567450) (lf 1695947) (lf 1695947)) (node (lf 1007735) (lf 5903624711100845686792) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 139646432870411) (lf 972874283515314224) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 119853881704500) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568218308758) (lf 1103463281961631756) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007707) (lf 7969885227341442498568) (lf 1007707) (lf 1007707))) (node (node (lf 12282159251) (lf 125353386082380) (lf 12282159251) (lf 12282159251)) (node (lf 1126002723126591642) (lf 1035927976967716918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913153249393756454942) (lf 1130511268944838682) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 7453250294686092181516) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 9371927884122838220872) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1130522265135022122) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375437) (lf 828747003898052630) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 837764092583575563) (lf 828759099465662500) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1035922479409578028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843345) (lf 1144037459111002208) (lf 1843345) (lf 1843345)) (node (lf 2056439) (lf 828747002958528520) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 1035927979182309430) (lf 8191246189211708604484) (lf 1187857)) (node (lf 3557187603) (lf 139646433312820) (lf 3557187603) (lf 3557187603)) (node (lf 16711885001) (lf 1130514566540247052) (lf 16711885001) (lf 16711885001)) (node (lf 1810621) (lf 828743704692031500) (lf 1810621) (lf 1810621))) (node (node (lf 14563860617) (lf 1035944471588290644) (lf 14563860617) (lf 14563860617)) (node (lf 12685025441) (lf 1008908577555447866) (lf 12685025441) (lf 12685025441)) (node (lf 9371954918371161129118) (lf 1130522264463933472) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 6051207677487115059220) (lf 3195179) (lf 3195179))) (node (node (lf 1297089471455674384) (lf 94563100688428) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 57730333745223) (lf 1008922871206674508) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274597) (lf 1130534360165761072) (lf 7047274597) (lf 7047274597)) (node (lf 3440987) (lf 6125039693076896153626) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 94565113888779) (lf 7453250308979743342630) (lf 1237127)) (node (lf 26941055082509) (lf 954865381221548084) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 138000118751274) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 828752500516749320) (lf 2007269) (lf 2007269))) (node (node (lf 1450129) (lf 1008908580441292858) (lf 1450129) (lf 1450129)) (node (lf 34638307680279) (lf 8486403093894271664182) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961242) (lf 1103490770289606676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320413320) (lf 1035947770391609434) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161584323) (lf 1008908578226700346) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1130511269615927332) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 7969714097152671875092) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 8486322023603420708908) (lf 11476983971) (lf 11476983971)) (node (lf 972888033719779464) (lf 125351439925324) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 109412288176133265261609002) (lf 1130514570298343492) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 828753601236353050) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3473779) (lf 6272631663363885400096) (lf 548899)) (node (lf 125355869642884) (lf 9371846803936382615596) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601153092) (lf 9150611997831264501844) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503584176538181550126) (lf 138004682096744) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5167751181) (lf 125353386082356) (lf 7453277332776530870314) (lf 5167751181)) (node (lf 4228259887) (lf 7114162228) (lf 4228259887) (lf 4228259887)) (node (lf 16577667223) (lf 138001058430984) (lf 16577667223) (lf 16577667223)) (node (lf 66528440295513) (lf 7453277314084833198088) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5704425477) (lf 1008916276754251848) (lf 5704425477) (lf 5704425477)) (node (lf 34638576115739) (lf 8412697182392592056374) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321741) (lf 137998776467478) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 7453223273088327909388) (lf 3260687) (lf 3260687))) (node (node (lf 6241345549) (lf 125351439925259) (lf 6241345549) (lf 6241345549)) (node (lf 125907571876035) (lf 8043735289215570313288) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260004) (lf 1130525563401519142) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195205) (lf 909808493555859476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 8486484153190006341676) (lf 7046750217) (lf 7046750217)) (node (lf 13893198023) (lf 1035947768177016922) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 7231790284410349322248) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 900819990092513334) (lf 12348883006) (lf 1433745)) (node (lf 1369121227842879504) (lf 1035951066443415604) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426865737) (lf 1103466580496564236) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056379) (lf 909801898499457032) (lf 2056379) (lf 2056379))) (node (node (lf 1499287) (lf 126450682920971) (lf 1499287) (lf 1499287)) (node (lf 34638576148527) (lf 1144014369366818870) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862875) (lf 1130525562596212762) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473693) (lf 101164465504268) (lf 3473693) (lf 3473693))) (node (node (lf 6375596055) (lf 136347495776263) (lf 6375596055) (lf 6375596055)) (node (lf 12027736542807803314182) (lf 9150593976835685220424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 127008828350631) (lf 134701986070576) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539277) (lf 7969687076654419230742) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 94563100622859) (lf 792723701350400036) (lf 11074117765)) (node (lf 102815948431523) (lf 1144008871808679980) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107586627) (lf 9371981942711529554020) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 7969687068957837836296) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 100064887128118) (lf 909835983359918150) (lf 2214731785)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930389) (lf 1130534357749841932) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826975227967) (lf 7453151215494289850380) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14563942549) (lf 116555346771979) (lf 14563942549) (lf 14563942549)) (node (lf 12617908384) (lf 1116994970222952506) (lf 12617908384) (lf 12617908384)) (node (lf 12986944728738600517664) (lf 1130534359092019232) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326251) (lf 6125012668180596998164) (lf 3326251) (lf 3326251))) (node (node (lf 1319057) (lf 1026915279751774252) (lf 1319057) (lf 1319057)) (node (lf 48933166948361) (lf 1117009263874179148) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 138003206307928) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211615) (lf 7305631313796454940698) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4899086345) (lf 1144008872681259052) (lf 792724800862027814) (lf 4899086345)) (node (lf 11068532857727317475340) (lf 1116994970222805044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400518164) (lf 138003608412254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 7969732104954111623176) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 102261695397895) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 954863182198439990) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733439179) (lf 1130525562193559572) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326211) (lf 7305604284502109274124) (lf 3326211) (lf 3326211))) (node (node (lf 6107127827) (lf 1144034161180262490) (lf 6107127827) (lf 6107127827)) (node (lf 15235342531) (lf 1026922976736215098) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1130525563267301412) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 7231862348601457147924) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 7379535393577343860780) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1117019159478976588) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 1130534361507938372) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 828755800259641370) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 6494001599448057430048) (lf 1204357)) (node (lf 127005875298467) (lf 1026915279751970860) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285601103884) (lf 9371981933915436531796) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114718415) (lf 6124949611188743929864) (lf 17114718415) (lf 17114718415))) (node (node (lf 79174300680324) (lf 126450682724363) (lf 909820588183765034) (lf 79174300680324)) (node (lf 7449468971) (lf 1008922871206674484) (lf 7449468971) (lf 7449468971)) (node (lf 14966907031) (lf 1103490769484300296) (lf 14966907031) (lf 14966907031)) (node (lf 1693419988130267224) (lf 882806691161735176) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14295408773) (lf 109958276907019) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909018) (lf 9371927874227233570870) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761933) (lf 1130493676758532122) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 6272640659568023879692) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873855795212) (lf 1117018061242564708) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 125907571875973) (lf 954873079279550536) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 882786897804951572) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 7046832137) (lf 8412724198492798189612) (lf 7046832137) (lf 7046832137)) (node (lf 16040714439) (lf 1144034160576118874) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 8191020976244990836744) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 954863185889493046) (lf 108864000032838) (lf 1695883)) (node (lf 11879686289) (lf 1035953265466703924) (lf 11879686289) (lf 11879686289)) (node (lf 1549304248956297288) (lf 1130493675819008012) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2056429) (lf 1071931485487693832) (lf 2056429) (lf 2056429))) (node (node (lf 10805764245) (lf 136347495530507) (lf 10805764245) (lf 10805764245)) (node (lf 69823216705567) (lf 8043681238323460374586) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862815) (lf 1130494776672829472) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 909804095509348364) (lf 3244321) (lf 3244321))) (node (node (lf 14966595743) (lf 139646433312779) (lf 14966595743) (lf 14966595743)) (node (lf 15503794375) (lf 9150611991234194735176) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365720846534) (lf 1130512369932877872) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 7453232285785140805654) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 1008900883591462956) (lf 101166076461092) (lf 13221798021)) (node (lf 837764100167843978) (lf 954863182198259764) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 1117019159479009382) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 6493974564656153624584) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 900822189384204346) (lf 999917871512141912) (lf 10805715085)) (node (lf 12550824083) (lf 837769593363054646) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 1130491477332590612) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529086) (lf 8781316788803793485836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458889) (lf 1117009265149542484) (lf 12416458889) (lf 12416458889)) (node (lf 4765294659) (lf 9150539925943575281722) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 1130496975964553252) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506477) (lf 693635710636474388) (lf 3506477) (lf 3506477))) (node (node (lf 2885984291) (lf 1144008871808237612) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 1117012562409111628) (lf 13490512069) (lf 13490512069)) (node (lf 61030211084363) (lf 138001863180350) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342687) (lf 6125057707475405668378) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138699) (lf 102263909990452) (lf 909828290939273254) (lf 1138699)) (node (lf 95119232770189) (lf 981894675969933364) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 1103464381204840456) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 6494001586253917896712) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1116994971229945914) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1035927976699068470) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1130488178931875862) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 6051252709085342334988) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776339) (lf 1035951066443415563) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 9371981919621785370682) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 747678906165018644) (lf 3391803) (lf 3391803))) (node (node (lf 3557138469) (lf 8412553061706957799468) (lf 3557138469) (lf 3557138469)) (node (lf 99739700883462732043010058) (lf 1144050653250650188) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 138001997692998) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 7305703371390492999706) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 909828290133966874) (lf 155653)) (node (lf 125905692565667) (lf 7822320301741961707564) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 8412724220483030745172) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 9328754740) (lf 909818389160509478) (lf 1155211)) (node (lf 8707655931444491223180) (lf 1117002666804314164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783975) (lf 747672311913824264) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 1144016569262653498) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 8265096208204882935862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 1130500273559961622) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 7969714092754625363980) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621706) (lf 1117015862219309152) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55531042054213) (lf 981894675969966152) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 101166210834470) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211583) (lf 7969759133148945661972) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7453250305681208459296) (lf 1597575)) (node (lf 1035927981531652230) (lf 8265096202707324796972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 8486511200076538052698) (lf 6375989319) (lf 6375989319)) (node (lf 1958065) (lf 7969624018563054534664) (lf 1958065) (lf 1958065))) (node (node (lf 647185) (lf 136348502523956) (lf 909823886718648368) (lf 647185)) (node (lf 11879702695) (lf 1144030862041055284) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621060246) (lf 134699302060040) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056315) (lf 7305793433487435923464) (lf 2056315) (lf 2056315))) (node (node (lf 1252030385236402194) (lf 119856096297036) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1126003273486450842) (lf 1026920777712959542) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 747674510937079820) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 126453166194790) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 8486484168583169130568) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 56631493189671) (lf 1130511270018580522) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 999880488116797460) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 94567328546860) (lf 765702100767555620) (lf 4630683653)) (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843401) (lf 9371972933313251541088) (lf 1843401) (lf 1843401)) (node (lf 2007267) (lf 5903651732698609958920) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 1026920777309929483) (lf 108858631045182) (lf 1695903)) (node (lf 3691421747) (lf 1117019159478976564) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 137998105034764) (lf 15101272265) (lf 15101272265)) (node (lf 2007229) (lf 6124985642184786214924) (lf 2007229) (lf 2007229))) (node (node (lf 12416458903) (lf 1026937272333533268) (lf 12416458903) (lf 12416458903)) (node (lf 96114251522628260181950494) (lf 9150485882748046737466) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612319) (lf 1130511269347491872) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457321) (lf 909804097522712588) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 819749693805723692) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1117002666804592712) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 1130525564072607792) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 101165136936982) (lf 3342681) (lf 3342681)))) (node (node (node (lf 319495) (lf 1035922481355735084) (lf 1071946878650482724) (lf 319495)) (node (lf 59926672416811) (lf 1116992771199516724) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569923) (lf 137999045009434) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 6125057697579801018376) (lf 958549) (lf 958549))) (node (node (lf 1187977) (lf 981886979388424203) (lf 1187977) (lf 1187977)) (node (lf 1387172460461588500) (lf 8043681236124437119030) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 1130500273425743892) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204511707358) (lf 5903651734897633214476) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 972878685320429716) (lf 1026940571136852058) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 6644392003) (lf 9371927876426256826426) (lf 6644392003) (lf 6644392003)) (node (lf 1013431976714764448) (lf 138001058660388) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375413) (lf 828750302298767380) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 8043600165833586163756) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 1117015860944044108) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 16845176894) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539297) (lf 7453223280784909303834) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 972862187813453850) (lf 548875)) (node (lf 1026915284114751620) (lf 8486403088396713525292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 9371954912317672259668) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 134705073422430) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 119852807651339) (lf 909818391173873702) (lf 1155085)) (node (lf 1433647) (lf 123151745384500) (lf 1433647) (lf 1433647)) (node (lf 14967054487) (lf 1103478674856214536) (lf 14967054487) (lf 14967054487)) (node (lf 16577781943) (lf 7969759126551875895304) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556941843) (lf 954873081225707592) (lf 3556941843) (lf 3556941843)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 1130514567211335702) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 828752500785184780) (lf 3162383) (lf 3162383))) (node (node (lf 2214813709) (lf 1035953267681312868) (lf 2214813709) (lf 2214813709)) (node (lf 97926681079912863791333380) (lf 109958276939848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 1130512369261789222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 909828289731313684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3416479) (lf 909828290536620064) (lf 1335443)) (node (lf 7046750245) (lf 9150539918246993887276) (lf 7046750245) (lf 7046750245)) (node (lf 1695943) (lf 1026940568922259546) (lf 1695943) (lf 1695943)) (node (lf 974947) (lf 6051198663690790535176) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 837769590141796359) (lf 1071953475720249392) (lf 1187979)) (node (lf 16040452263) (lf 1117012562409111604) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 666609718919331852) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 891787499989942280) (lf 1007675) (lf 1007675))) (node (node (lf 1237139) (lf 125351037075467) (lf 1237139) (lf 1237139)) (node (lf 1548475) (lf 9150620988537844842550) (lf 1548475) (lf 1548475)) (node (lf 12913288357932668928030) (lf 1130512368456482842) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3375389) (lf 7969759128750899150860) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 1144040758250029158) (lf 4228112411) (lf 4228112411)) (node (lf 56629748359235) (lf 8412724213885960978504) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214755541699262988326) (lf 1130525563669954602) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440973) (lf 693636810148102166) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 837764098019508268) (lf 792723698531827748) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 9150620983040286703660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123159128375440) (lf 9372063005305799114848) (lf 123159128375440) (lf 123159128375440)) (node (lf 2023651) (lf 693629113566707720) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 100062672109575) (lf 891820485338775620) (lf 1140957193)) (node (lf 3959873587) (lf 1144050653250650164) (lf 3959873587) (lf 3959873587)) (node (lf 1777865) (lf 1130525561656688652) (lf 1777865) (lf 1777865)) (node (lf 1126034063100707004) (lf 666609714825691148) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14564139159) (lf 1035944469373550603) (lf 14564139159) (lf 14564139159)) (node (lf 12416589985) (lf 1026922976333365306) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 1130525562998865952) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7453160227091591118868) (lf 3244331) (lf 3244331))) (node (node (lf 1319071) (lf 954857684640104492) (lf 1319071) (lf 1319071)) (node (lf 48933166964745) (lf 1026937269984591948) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 16845832254) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473755) (lf 6272613645666841002010) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 94567328989228) (lf 828759099599880230) (lf 1368199)) (node (lf 59926403915789) (lf 1008908577555300404) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 138000521404464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007253) (lf 738665109840494600) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 1026922978950807610) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 900819988146356278) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357895706) (lf 1130512368053829652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 6493947545257412608012) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 119856096428122) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 9150593969139103825978) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1103490771363348516) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 6125057704176870785044) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 819749697295401004) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1117018059967332428) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 1103500669115629636) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457381) (lf 7305658335394219212826) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 828752502127362080) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 954857684640301100) (lf 1368103) (lf 1368103)) (node (lf 12249052438445024641036) (lf 9371972926716181774420) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114718439) (lf 5460866824533992112136) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 125351036878859) (lf 909828291207708714) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 136347495530548) (lf 7449485359) (lf 7449485359)) (node (lf 14967005383) (lf 137997836599304) (lf 14967005383) (lf 14967005383)) (node (lf 13872496543863466164312) (lf 7969786148149640167432) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5704687637) (lf 1026930675532202056) (lf 5704687637) (lf 5704687637)) (node (lf 34638576050203) (lf 8486484158687564480566) (lf 34638576050203) (lf 34638576050203)) (node (lf 794717) (lf 1130534358420930582) (lf 794717) (lf 794717)) (node (lf 3293455) (lf 8191093036038052151308) (lf 3293455) (lf 3293455))) (node (node (lf 2214764557) (lf 125353654567012) (lf 2214764557) (lf 2214764557)) (node (lf 125908377182403) (lf 8265096218100487585864) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 134701315325990) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342661) (lf 972858889278570516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3539325) (lf 828753601907441700) (lf 1089541)) (node (lf 3288637449) (lf 981879283881033772) (lf 3288637449) (lf 3288637449)) (node (lf 14966972619) (lf 9150621008329054142554) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 7305577260705321746440) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 900819990360948790) (lf 891820490707484740) (lf 1695889)) (node (lf 11879702701) (lf 123152416636980) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 1130488178260787212) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007725) (lf 8781559980984648679432) (lf 1007725) (lf 1007725))) (node (node (lf 10671546515) (lf 7114162187) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 9372062982216054931510) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321423) (lf 137999044902938) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 909828289194442764) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 136347495776267) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 9371954905720602493000) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 138000520953904) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 7453205264187376533526) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 94567328743468) (lf 8781442902787499622436) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 9372062976718496792620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586579) (lf 1117018059967381604) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 693629116385280008) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 1116992772206690358) (lf 8191327255104513048646) (lf 3288473609)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 1130485979774369812) (lf 15101272277) (lf 15101272277)) (node (lf 69826975096895) (lf 7969660049559096819724) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12416360585) (lf 116557561544788) (lf 12416360585) (lf 12416360585)) (node (lf 12349472928) (lf 1144016568389828666) (lf 12349472928) (lf 12349472928)) (node (lf 1585320401457348640) (lf 1103473179177041956) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375405) (lf 6272586620770541846548) (lf 3375405) (lf 3375405))) (node (node (lf 1843361) (lf 1035922479140732972) (lf 1843361) (lf 1843361)) (node (lf 57729259970569) (lf 1144030862041055308) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032805) (lf 16443179112) (lf 8121032805) (lf 8121032805)) (node (lf 3244383) (lf 7453205266386399789082) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9740205138888510980100) (lf 100059182432267) (lf 101166210334758) (lf 9740205138888510980100)) (node (lf 11068532859376786243596) (lf 1144016568389681204) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 117112149942421) (lf 138004682154094) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 738665112659066888) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 102263641948218) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578646) (lf 981884780365316150) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 134700107366420) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 1144034161448697946) (lf 6107389979) (lf 6107389979)) (node (lf 14161633475) (lf 9150611983537613340730) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 134701181108260) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 7969732111551181389844) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 837764093791649836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1144040757645852748) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 1130514570432561222) (lf 7315742821) (lf 7315742821)) (node (lf 3424615) (lf 7453250302382673575962) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 828753601639006240) (lf 1335429)) (node (lf 127005875364007) (lf 1035922479140929580) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 1117009263874359380) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 6272523563778688778248) (lf 17114718383) (lf 17114718383))) (node (node (lf 94567664820362) (lf 126453166161972) (lf 909820590197129258) (lf 94567664820362)) (node (lf 4228243495) (lf 1026937269984591924) (lf 4228243495) (lf 4228243495)) (node (lf 16577716375) (lf 1130512367248523272) (lf 16577716375) (lf 16577716375)) (node (lf 136905708437720) (lf 891813890416492552) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 116558232961156) (lf 1117002667811340360) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 8412724203990356328502) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 1130494776270176282) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 6494001588452941152268) (lf 3211543) (lf 3211543))) (node (node (lf 1279072873453092876) (lf 1144039658738401380) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125908377182341) (lf 9150539933640156676168) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391796839) (lf 1103478677137915946) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260743) (lf 7969885233938512265236) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 747687705076613156) (lf 4630585349)) (node (lf 1333122667527847972) (lf 1008900881645305900) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 16040845519) (lf 9372063002007264231514) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 666607518621007880) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 981884783653765174) (lf 1071965575314260038) (lf 1302663)) (node (lf 1450157) (lf 125351439925300) (lf 1450157) (lf 1450157)) (node (lf 15101272277) (lf 1130494775330652172) (lf 15101272277) (lf 15101272277)) (node (lf 2056413) (lf 5534689831825006821388) (lf 2056413) (lf 2056413))) (node (node (lf 10134659209) (lf 136348770959436) (lf 10134659209) (lf 10134659209)) (node (lf 69823216672815) (lf 8265042167208377647162) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070927) (lf 1130496975696117792) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 972854491232059404) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 139647305891946) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 9371972920119112007752) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 1130514568956166192) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 828755799991205910) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7231862348606289805445) (lf 1008900883859898412) (lf 7969876235535350530084) (lf 7231862348606289805445)) (node (lf 837765199679471754) (lf 1008906378532012084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916691) (lf 1144040757645885542) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7305631303900850290696) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 102263910137914) (lf 11879456909) (lf 11879456909)) (node (lf 837769598262853778) (lf 9150422830154240180278) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 1103472078591655956) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 5682272791614206427148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563942537) (lf 1144030862645379156) (lf 14563942537) (lf 14563942537)) (node (lf 5033730115) (lf 8265123232001670463546) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 1103478676735262756) (lf 15101321433) (lf 15101321433)) (node (lf 3522861) (lf 7453178241490100633620) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 6863008545114027376684) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 1144034160575987788) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030211084331) (lf 138001997414462) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408225) (lf 6272631660065350516762) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 109960223064116) (lf 972878685722574886) (lf 106507)) (node (lf 103915728511141) (lf 1008916274136809524) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 1130485978969063432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114800375) (lf 828753600028393480) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 1116994970222805003) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 100062672289846) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1130491477466808342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 6125039685380314759180) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 123154362876000) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505150531) (lf 1116994970223198266) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 1130496976098770982) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 7453232284685629177876) (lf 3440955) (lf 3440955))) (node (node (lf 6778363941) (lf 837764095804915756) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 8265123246295321624660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693613) (lf 1130534361642156102) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 7453277323980437848090) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 972878684917268506) (lf 548869)) (node (lf 125905692565637) (lf 8043681230626878980140) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860593516682) (lf 8486511196778003169364) (lf 119860593516682) (lf 119860593516682)) (node (lf 1957999) (lf 134704670769240) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 116557292929076) (lf 7969885243834116915238) (lf 1269899)) (node (lf 8707709976289488486540) (lf 1144024264971190324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352199) (lf 1103473177297993736) (lf 14564352199) (lf 14564352199)) (node (lf 2089207) (lf 8781397851398063046664) (lf 2089207) (lf 2089207))) (node (node (lf 14161240211) (lf 109956263641095) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685179542) (lf 8412670160794827784246) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 138001058545686) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 720652913172807692) (lf 3326217) (lf 3326217))) (node (node (lf 981886983751221386) (lf 1144037459715145824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042086981) (lf 1008916274136842312) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 138001058676774) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244351) (lf 7453277320681902964756) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3219847) (lf 7453277327278972731424) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8412670155297269645356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 9150593986731289870426) (lf 7449731143) (lf 7449731143)) (node (lf 1941681) (lf 630578721601978376) (lf 1941681) (lf 1941681))) (node (node (lf 647199) (lf 136347495333899) (lf 972874282441359408) (lf 647199)) (node (lf 16040468655) (lf 1008926169741606964) (lf 16040468655) (lf 16040468655)) (node (lf 1108004269683425430) (lf 137997836943368) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1040507) (lf 7969876220142187741192) (lf 1040507) (lf 1040507))) (node (node (lf 1252030385236402182) (lf 123154362794060) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1126003273486385306) (lf 9150611981338590085174) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 69825498701915) (lf 138001058578458) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276495052932) (lf 981894677043822664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 1130512369530224682) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 5903651740395191353366) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 819749699241558060) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 58827831861283) (lf 9150611975841031946284) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101141137) (lf 9371981940512506298464) (lf 15101141137) (lf 15101141137)) (node (lf 2007251) (lf 6125012661583527231496) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 1026920779927552054) (lf 118754235842622) (lf 1695919)) (node (lf 3959857203) (lf 1144040757645852724) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 1130511268005314572) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 6272559594774731063308) (lf 1941725) (lf 1941725))) (node (node (lf 14563942551) (lf 1026937269984591883) (lf 14563942551) (lf 14563942551)) (node (lf 12685090993) (lf 9371846811632964010042) (lf 12685090993) (lf 12685090993)) (node (lf 17114587343) (lf 1130512368859136032) (lf 17114587343) (lf 17114587343)) (node (lf 3522857) (lf 972854492306014220) (lf 3522857) (lf 3522857))) (node (node (lf 6509830175) (lf 837764092583641132) (lf 6509830175) (lf 6509830175)) (node (lf 57729259987013) (lf 1144024264971468872) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 134701986414640) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 909809593067487254) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 6494019617145101828134) (lf 581639)) (node (lf 24741897609229) (lf 1144014369366392884) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 137999447662624) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 6272631650169745866760) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 981886982677020730) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 134700107022356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 6051225687487578062860) (lf 3162371) (lf 3162371))) (node (node (lf 972878684649324680) (lf 1035947770123173978) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 137999715647524) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 720657308400746516) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 8264961094718503436332) (lf 12013838499) (lf 12013838499)) (node (lf 119310502109321) (lf 1144037459110920268) (lf 119310502109321) (lf 119310502109321)) (node (lf 58830516477995) (lf 138004682096702) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375461) (lf 6272640667264605274138) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 909811794104107034) (lf 286739)) (node (lf 125355399856260) (lf 900814490588217388) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710733) (lf 8486529211176512684116) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291535) (lf 138003608305758) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 24740152582149) (lf 119856096297012) (lf 972868785957175334) (lf 24740152582149)) (node (lf 3288719403) (lf 125351037075508) (lf 3288719403) (lf 3288719403)) (node (lf 16577667271) (lf 1130500272620437512) (lf 16577667271) (lf 16577667271)) (node (lf 2023607) (lf 828759097586614280) (lf 2023607) (lf 2023607))) (node (node (lf 5704425491) (lf 954873077803057163) (lf 5704425491) (lf 5704425491)) (node (lf 2039993) (lf 9371900852629469298742) (lf 2039993) (lf 2039993)) (node (lf 761947) (lf 1130525562327777302) (lf 761947) (lf 761947)) (node (lf 3211535) (lf 738667308863750156) (lf 3211535) (lf 3211535))) (node (node (lf 6241394715) (lf 1035953265466703883) (lf 6241394715) (lf 6241394715)) (node (lf 97926681115941660810297348) (lf 1117002666804346952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 1130514568285077542) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 972878684514615316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3441021) (lf 909815090625626144) (lf 1597587)) (node (lf 3288653833) (lf 9371900847131911159852) (lf 3288653833) (lf 3288653833)) (node (lf 1827023) (lf 9150612001129799385178) (lf 1827023) (lf 1827023)) (node (lf 974931) (lf 6124985639985762959368) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 837769590141796363) (lf 111063023042622) (lf 1187975)) (node (lf 1071953480082866342) (lf 1144034160575987764) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53332287332425) (lf 1130484879725854732) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 8781541966586139164680) (lf 2089211) (lf 2089211))) (node (node (lf 12282224791) (lf 125353654517836) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 9371981917422762115126) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357382577569822) (lf 1130514567479771162) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391773) (lf 792710504392294412) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 1144040757645852683) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 8486511190180933402696) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 108203214782563847118569510) (lf 138000118644778) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457357) (lf 7305604289999667413014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 900814488306286599) (lf 7453277329477995986980) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 9371981911925203976236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1035953265735155812) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 7305604282303086018568) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 100064618692662) (lf 8191327254005001420868) (lf 2214731789)) (node (lf 3959840803) (lf 7379535399074901999670) (lf 3959840803) (lf 3959840803)) (node (lf 2040025) (lf 134699570495500) (lf 2040025) (lf 2040025)) (node (lf 2089087) (lf 7231790286609372577804) (lf 2089087) (lf 2089087))) (node (node (lf 10805747849) (lf 1035944471856726100) (lf 10805747849) (lf 10805747849)) (node (lf 12617973936) (lf 1035930175722324026) (lf 12617973936) (lf 12617973936)) (node (lf 53332690018337) (lf 134700912672800) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 5903651739295679725588) (lf 3260715) (lf 3260715))) (node (node (lf 15100813471) (lf 981879282806980652) (lf 15100813471) (lf 15100813471)) (node (lf 57729259986953) (lf 1035944469373550668) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 134703329247300) (lf 8121032807) (lf 8121032807)) (node (lf 3490139) (lf 828750302701420570) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 1116987273641295883) (lf 7453277330577507614758) (lf 1630343)) (node (lf 11068532859376786292772) (lf 1026922976333217844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632852) (lf 16845283390) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 7231862342004387381256) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1035930175722176523) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 9150485880549023481910) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584816600607743361050) (lf 1130514567077117972) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293443) (lf 828747003226963980) (lf 3293443) (lf 3293443))) (node (node (lf 6107160603) (lf 1117012562409111563) (lf 6107160603) (lf 6107160603)) (node (lf 13624729795) (lf 9371954898024021098554) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 1130512369127571492) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 6493992585651732906004) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 9150404810258172526636) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 1144039658134208588) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288167125515646877738) (lf 1130525565414785092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 7453232287984164061210) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 7453223284083444187168) (lf 1106053)) (node (lf 6912663591) (lf 981879282807177260) (lf 6912663591) (lf 6912663591)) (node (lf 12249124504285601153036) (lf 1035944469642133588) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911055) (lf 5682227753418909384712) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743109) (lf 125353654517812) (lf 972878685991010346) (lf 95117487743109)) (node (lf 3154468903) (lf 139646433067060) (lf 3154468903) (lf 3154468903)) (node (lf 14967005335) (lf 1103489669972656136) (lf 14967005335) (lf 14967005335)) (node (lf 1693419988264583272) (lf 792708308187611144) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182981059645083369476) (lf 1035937874518523976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 32439015923739) (lf 981884781439172662) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 1103469879971020826) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 738667311682322444) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626674442252) (lf 1117018060974129252) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 125908377215173) (lf 8412670170690432434248) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 137999850209318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3359103) (lf 747687702258040868) (lf 872488965)) (node (lf 7046832165) (lf 9150566939844758159404) (lf 7046832165) (lf 7046832165)) (node (lf 16040714443) (lf 9371981937213971415130) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 7453151213295266594824) (lf 1007667) (lf 1007667))) (node (node (lf 1302667) (lf 100064618446902) (lf 107764488405060) (lf 1302667)) (node (lf 11879702701) (lf 1117015860944044084) (lf 11879702701) (lf 11879702701)) (node (lf 1549291054346960968) (lf 1103469879031496716) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 893021) (lf 972852293282758664) (lf 893021) (lf 893021))) (node (node (lf 12282159251) (lf 9329000524) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 900822185156345914) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 1130534358689366042) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 972878683977744396) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 136348770959466) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 8486529204579442917448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 1103489672657010736) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 6272631657866327261206) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 954857688331354156) (lf 882806693040783396) (lf 11074183301)) (node (lf 783720904639398026) (lf 900819985864507444) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745107) (lf 1144039658134257764) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 6125039683181291503624) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 1116992771199516683) (lf 972886378143219782) (lf 3288604689)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026697) (lf 1103466581033435156) (lf 136903762026697) (lf 136903762026697)) (node (lf 69826438225983) (lf 8191020978444014092300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563844233) (lf 1117009264881107028) (lf 14563844233) (lf 14563844233)) (node (lf 103366442483872) (lf 8265096210403906191418) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401323098144) (lf 1130494776941264932) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3391789) (lf 6493947549655459119124) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 94565113954348) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1008926169741606988) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258185) (lf 16845832296) (lf 7047258185) (lf 7047258185)) (node (lf 3277151) (lf 7969714100451206758426) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490004101) (lf 100064886702132) (lf 882806693175001126) (lf 13490004101)) (node (lf 97318390292645) (lf 109956263641140) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237781) (lf 1130480481410842632) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 8781388844198808289288) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570256915) (lf 102261695397899) (lf 5570256915) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 1008906378532192310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 137998642249748) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 7969687071156861091852) (lf 3416479) (lf 3416479))) (node (node (lf 50031738740763) (lf 1026943869403299936) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 1035930175990972474) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 137999715991588) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 6494001592850987663380) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 136347495776332) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 1130525565549002822) (lf 7315742797) (lf 7315742797)) (node (lf 3457383) (lf 7969759136447480545306) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 7453232291282698944544) (lf 1597573)) (node (lf 819750800901554310) (lf 94565114150956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 1144030862041235540) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712428351662) (lf 6493884492663606050824) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 94567463469188) (lf 9060565044) (lf 972870984980430890) (lf 94567463469188)) (node (lf 7449468967) (lf 1035944469373550644) (lf 7449468967) (lf 7449468967)) (node (lf 16577519767) (lf 1130514566271811592) (lf 16577519767) (lf 16577519767)) (node (lf 136905708437688) (lf 909828288926007304) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 1144024264971190283) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 8486511180285328752694) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 765696606900404250) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 828753600296828940) (lf 3227927) (lf 3227927))) (node (node (lf 1279072873855746060) (lf 1144039658134208523) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1026937276696404162) (lf 9371900862525073948744) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029942616135) (lf 1130500274902138922) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 8191246162823429537812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 8781397866791225835556) (lf 1409392645)) (node (lf 1333122667527847944) (lf 9150593961442522431532) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 15101190345) (lf 8486529217773582450784) (lf 15101190345) (lf 15101190345)) (node (lf 111830139851395718072385586) (lf 5682272789415183171592) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433735) (lf 1008906381149601846) (lf 111063023288394) (lf 1433735)) (node (lf 11879686289) (lf 1117018059967332404) (lf 11879686289) (lf 11879686289)) (node (lf 14564368585) (lf 1130496974353940492) (lf 14564368585) (lf 14564368585)) (node (lf 2056381) (lf 5682263784414951669772) (lf 2056381) (lf 2056381))) (node (node (lf 12416376981) (lf 139647305891916) (lf 12416376981) (lf 12416376981)) (node (lf 11732412989545260630046) (lf 8412616119798322495546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17114587355) (lf 1103478676466827296) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 7453376395475658784780) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 1144050653854679160) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 1035937872572366920) (lf 15503843527) (lf 15503843527)) (node (lf 1071983720075411622) (lf 1103500667773452336) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178841) (lf 7453250300183650320406) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1105927) (lf 1026915282100977708) (lf 891802893152731172) (lf 1105927)) (node (lf 1417261) (lf 1026920777309929524) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 1144050653250650218) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 7453205256490795139080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 954865381221548043) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703204) (lf 9371783759039157452854) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52233044189211) (lf 1103473178103300116) (lf 52233044189211) (lf 52233044189211)) (node (lf 1148555360443678942) (lf 6051207673089068548108) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14564139169) (lf 1144030862913814612) (lf 14564139169) (lf 14564139169)) (node (lf 5033746499) (lf 8486484160886587736122) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 1130500274499485732) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 7969687075554907602964) (lf 3178801) (lf 3178801))) (node (node (lf 3422904355) (lf 7379517379178834346028) (lf 3422904355) (lf 3422904355)) (node (lf 14564270279) (lf 1026943867054456908) (lf 14564270279) (lf 14564270279)) (node (lf 59930564976683) (lf 138002265882686) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440993) (lf 6493992588950267789338) (lf 3440993) (lf 3440993)))) (node (node (node (lf 221195) (lf 109955995041803) (lf 999900283486847014) (lf 221195)) (node (lf 97318390243469) (lf 1026930672914726964) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 1130488177992351752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 7305658325498614562824) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 1116994971498381370) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 1116992771199696950) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 1130493676490096662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 6272613637970259607564) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 123154631311456) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042021443) (lf 1144016568390074426) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162274341) (lf 1103478676869480486) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473723) (lf 7969741118750436147220) (lf 3473723) (lf 3473723))) (node (node (lf 3557072901) (lf 9150422824656682041388) (lf 3557072901) (lf 3557072901)) (node (lf 99740291233317385855918090) (lf 8412697198885266473044) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315497005) (lf 1130522267282505802) (lf 7315497005) (lf 7315497005)) (node (lf 3441003) (lf 101165405028378) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 101165405372442) (lf 155659)) (node (lf 94569074278532) (lf 8265042159511796252716) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860392116362) (lf 1008922871877861460) (lf 119860392116362) (lf 119860392116362)) (node (lf 69826438324327) (lf 138003205652568) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 116553870114827) (lf 891803992664358950) (lf 1400971)) (node (lf 8707709974640019669132) (lf 116553870311476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352151) (lf 1130494775062216712) (lf 14564352151) (lf 14564352151)) (node (lf 17114783927) (lf 6494019600652427411464) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 109956263641099) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 8486457137089800208438) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321755) (lf 137998776123414) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 6125057699778824273932) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 1144037459110920203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505150469) (lf 1026930672914759752) (lf 55530505150469) (lf 55530505150469)) (node (lf 107598678076773038304034852) (lf 137999849865254) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277119) (lf 792714905257377812) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3375485) (lf 792721502327144480) (lf 1335435)) (node (lf 3288653861) (lf 8486457131592242069548) (lf 3288653861) (lf 3288653861)) (node (lf 7449862223) (lf 9371954915616207143002) (lf 7449862223) (lf 7449862223)) (node (lf 15973843120) (lf 5682263782215928414216) (lf 15973843120) (lf 15973843120))) (node (node (lf 647215) (lf 136348770959412) (lf 891809490222497840) (lf 647215)) (node (lf 11745452199) (lf 1026940568519524404) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568620961942) (lf 1130534357481406472) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1007723) (lf 882780300735184904) (lf 1007723) (lf 1007723))) (node (node (lf 10256632915856606773254) (lf 123154631229516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224218816401005428890) (lf 9371972910223507357750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701903) (lf 137999044558874) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 765688906628022284) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276696404100) (lf 9150566955237920948296) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108203214782563847118798918) (lf 1130514568553513002) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244363) (lf 6051225692985136201750) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 819749699509993516) (lf 765702103586127908) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 9371972904725949218860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646737) (lf 1117015860944126048) (lf 1646737) (lf 1646737)) (node (lf 2007219) (lf 6272586614173472079880) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 1035927978913873974) (lf 7969885260326791331908) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 136347495776308) (lf 3557187619) (lf 3557187619)) (node (lf 1843417) (lf 1130512367516958732) (lf 1843417) (lf 1843417)) (node (lf 1941693) (lf 6493920523659648335884) (lf 1941693) (lf 1941693))) (node (node (lf 12416376969) (lf 1026937272601968724) (lf 12416376969) (lf 12416376969)) (node (lf 12685090977) (lf 981886979388571706) (lf 12685090977) (lf 12685090977)) (node (lf 17114587295) (lf 1130514567882424352) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 5682272796012252938260) (lf 3162411) (lf 3162411))) (node (node (lf 6509830161) (lf 900814488306352172) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 9372062992111659581512) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 138000521297968) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 891795196571336726) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 1035922481624170540) (lf 828755801064947750) (lf 1122439)) (node (lf 59926403964941) (lf 900822184887795764) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 137999716098084) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 6493992579054663139336) (lf 2040053) (lf 2040053))) (node (node (lf 1319057) (lf 1008908580172857402) (lf 1319057) (lf 1319057)) (node (lf 34638307680295) (lf 8412616117599299239990) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961290) (lf 137998641905684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320429704) (lf 1035947767908483083) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1103489671851704356) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 7453205263087864905748) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 8412535047308448284716) (lf 15235063971) (lf 15235063971)) (node (lf 14564270217) (lf 1035953265466703948) (lf 14564270217) (lf 14564270217)) (node (lf 109412288176133265261609034) (lf 1103490773510832196) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 6494001596149522546714) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 972862188887408666) (lf 548883)) (node (lf 1026915284114751620) (lf 9150485875051465343020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 1026937270387376212) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 1130534363252768862) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3020038157) (lf 123154631229492) (lf 1071947978162110502) (lf 3020038157)) (node (lf 3288719399) (lf 126450682921012) (lf 3288719399) (lf 3288719399)) (node (lf 14564253847) (lf 134702523547656) (lf 14564253847) (lf 14564253847)) (node (lf 2039929) (lf 7305703361494888349704) (lf 2039929) (lf 2039929))) (node (node (lf 3556941829) (lf 981894679258415176) (lf 3556941829) (lf 3556941829)) (node (lf 1531963) (lf 8265123229802647207990) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 134700241584150) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7231862344203410636812) (lf 3244303) (lf 3244303))) (node (node (lf 1812111373) (lf 1035953267949748324) (lf 1812111373) (lf 1812111373)) (node (lf 117111478853827) (lf 1144024264971223112) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099008066820260036) (lf 1130522264866586662) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178821) (lf 891794094777942036) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3473789) (lf 6272640672762163413028) (lf 1597603)) (node (lf 7046832167) (lf 8265123224305089069100) (lf 7046832167) (lf 7046832167)) (node (lf 1958095) (lf 9371972930014716657754) (lf 1958095) (lf 1958095)) (node (lf 974899) (lf 6493920521460625080328) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 837769595577647158) (lf 118759604551742) (lf 1302673)) (node (lf 1450033) (lf 1026943867054456884) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 1130485979237498892) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 8191264170624869285896) (lf 2056411) (lf 2056411))) (node (node (lf 1302679) (lf 126452897726540) (lf 1302679) (lf 1302679)) (node (lf 1548461) (lf 1116992771199942710) (lf 1548461) (lf 1548461)) (node (lf 15101321435) (lf 1130522264061280282) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 792710507210866700) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 1144040758518464614) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1008916274808094792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 1130534359763107882) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 7453178242589612261398) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 900814492802809900) (lf 7969786163542802956324) (lf 10000375941)) (node (lf 102816082665643) (lf 1116987273641803820) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 7453178234893030866952) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 100062672109579) (lf 972885278631592004) (lf 3288473613)) (node (lf 3959840787) (lf 837769591349788726) (lf 3959840787) (lf 3959840787)) (node (lf 123709622493385) (lf 137998105378828) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975227999) (lf 7305577262904345001996) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416458901) (lf 116557293109332) (lf 12416458901) (lf 12416458901)) (node (lf 12617973920) (lf 102261695545402) (lf 12617973920) (lf 12617973920)) (node (lf 1585320401457348696) (lf 137999447556128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 6051225691885624573972) (lf 3309867) (lf 3309867))) (node (node (lf 15100813471) (lf 1008900880973856812) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745221) (lf 116555346772044) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274569) (lf 138002266783818) (lf 7047274569) (lf 7047274569)) (node (lf 3539291) (lf 720660606935629850) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 7969786164642314584102) (lf 1122313)) (node (lf 11068532859376786292748) (lf 102261695397940) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726246480931749908) (lf 138002266234954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 7453223270889304653832) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 1035930178205564986) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161687) (lf 9371846809433940754486) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610379350171) (lf 1103503964429336596) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 693631312589963276) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 1117012563684425818) (lf 3959644179) (lf 3959644179)) (node (lf 14161600707) (lf 8486529196882861523002) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1130514568150859812) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 828752501322055700) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 9371765739143089799212) (lf 12013887651) (lf 12013887651)) (node (lf 58829174317131) (lf 126450951569484) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176132714901618730) (lf 134703328591940) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539301) (lf 6494019610548032061466) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 6272640670563140157472) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1008900880974053420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 9150621005030519259220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 5903588682303826657288) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 126452897726516) (lf 101166479114282) (lf 774698310208405636)) (node (lf 4228243499) (lf 981901273039798324) (lf 4228243499) (lf 4228243499)) (node (lf 16577716423) (lf 1130511267736879112) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988264583256) (lf 8781442887394336833544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408787) (lf 1035937872303685643) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909034) (lf 9150566945342316298294) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761941) (lf 1130491477735243802) (lf 761941) (lf 761941)) (node (lf 3195157) (lf 8781388846397831544844) (lf 3195157) (lf 3195157))) (node (node (lf 1279072873855795220) (lf 1117018059967332363) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 117111478853765) (lf 8486457146985404858440) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 1103512761730449446) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211591) (lf 7969876226739257507860) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 7046733833) (lf 9371927868729675431980) (lf 7046733833) (lf 7046733833)) (node (lf 14966972615) (lf 1117012562409242714) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7969660047360073564168) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 100064886882358) (lf 999907981276201030) (lf 1433739)) (node (lf 1450159) (lf 1144037459110920244) (lf 1450159) (lf 1450159)) (node (lf 1549304248486494280) (lf 1130491476795719692) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1711434936395595868) (lf 999873891047030792) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12282224791) (lf 136348502523980) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705583) (lf 7822320309438543102010) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321375) (lf 1130493677161185312) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 101164465848332) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 139647037456490) (lf 10805829783) (lf 10805829783)) (node (lf 13490512067) (lf 1026930673317609544) (lf 13490512067) (lf 13490512067)) (node (lf 135805189808295) (lf 1103490772168654896) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424597) (lf 828753600967917590) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 981879286095626284) (lf 909828290805055524) (lf 13221666949)) (node (lf 837765199746654346) (lf 100060658843700) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698586323) (lf 9372063007504822370404) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 6272613635771236352008) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 972888577166475338) (lf 9731940489)) (node (lf 12550824099) (lf 8486340043499488362550) (lf 12550824099) (lf 12550824099)) (node (lf 14564368585) (lf 1130488178797658132) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 666609717644263436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139157) (lf 1117009263874179083) (lf 14564139157) (lf 14564139157)) (node (lf 1597507) (lf 954865382698156090) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 1103475378200330276) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 828747003763834900) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 1116987273641361452) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098123534404) (lf 1026940568519524428) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8121032777) (lf 138004682702958) (lf 8121032777) (lf 8121032777)) (node (lf 3318163) (lf 720660609754202138) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 102258474123275) (lf 891813892429758502) (lf 900799099506311300)) (node (lf 97318390292621) (lf 954873077803057204) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 1103463281693196296) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 6272640657369000624136) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 102263910383674) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1026920777310109750) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 1130534358286712852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 693631315408535564) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 1035951068658057312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 9150620990736868098106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1035953273856082082) (lf 1103512761596231716) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 828753600833699860) (lf 3359035) (lf 3359035))) (node (node (lf 3557072931) (lf 8264979109117012951084) (lf 3557072931) (lf 3557072931)) (node (lf 58829979607107) (lf 139646433312844) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 134703462809670) (lf 7315742765) (lf 7315742765)) (node (lf 3539303) (lf 765696606027989018) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 747685506053357600) (lf 1204359)) (node (lf 1035923583015338118) (lf 1116987273641558060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (node (lf 1958125) (lf 7305541231908302716936) (lf 1958125) (lf 1958125))) (node (node (lf 253969) (lf 7113965579) (lf 909828291610361904) (lf 253969)) (node (lf 7449600047) (lf 116555346772020) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621060294) (lf 1103500665089097736) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1121531563521802424) (lf 101164197412872) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256632915856606773254) (lf 1144024265844047944) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 1008906379203444790) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 1103475377529241626) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 7453232280287582666764) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1144039659006836836) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 8265123239698251857992) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616103) (lf 138001058709546) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 891794097059708948) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 100064886702087) (lf 6494019616045590200356) (lf 2483134469)) (node (lf 1400875) (lf 9371954890327439704108) (lf 1400875) (lf 1400875)) (node (lf 1695945) (lf 1026943867457142880) (lf 1695945) (lf 1695945)) (node (lf 2023669) (lf 7453160220494521352200) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 1008906381418037302) (lf 118759604682840) (lf 1695879)) (node (lf 1450129) (lf 1144039658134208564) (lf 1450129) (lf 1450129)) (node (lf 16711885013) (lf 1130500272888872972) (lf 16711885013) (lf 16711885013)) (node (lf 2007277) (lf 5903624713299868942348) (lf 2007277) (lf 2007277))) (node (node (lf 14563860629) (lf 981901276328181844) (lf 14563860629) (lf 14563860629)) (node (lf 11732696719070832476190) (lf 8486403096093294919738) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14967070879) (lf 1130500274231050272) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 891789699013197836) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 1144050653250650123) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 9150620998433449492552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 1130522265537675312) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227993) (lf 7453277321781414592534) (lf 3227993) (lf 3227993)))) (node (node (node (lf 73735) (lf 1026915279751708683) (lf 909817291662245924) (lf 73735)) (node (lf 26941055131685) (lf 1035927976698888244) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 137998105485324) (lf 1728707) (lf 1728707)) (node (lf 991349) (lf 7969714090555602108424) (lf 991349) (lf 991349))) (node (node (lf 10805715081) (lf 954865384912748602) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703188) (lf 900819986133090358) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398212635) (lf 1130494775867523092) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204511772910) (lf 6272568601973985820684) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 14564139145) (lf 1008926172627337306) (lf 14564139145) (lf 14564139145)) (node (lf 5570617411) (lf 981886980462428218) (lf 5570617411) (lf 5570617411)) (node (lf 15101304993) (lf 134702523777060) (lf 15101304993) (lf 15101304993)) (node (lf 3211569) (lf 6125039689778361270292) (lf 3211569) (lf 3211569))) (node (node (lf 6644129827) (lf 819749695282135084) (lf 6644129827) (lf 6644129827)) (node (lf 13490512009) (lf 1035951066443415628) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801099) (lf 138003608223806) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490145) (lf 828752501724708890) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 9060319284) (lf 101166210678822) (lf 352267)) (node (lf 6936768500368374268044) (lf 1035937872303685684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 1130491476527284232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040055) (lf 7453232278088559411208) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 1144016568994218042) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675685277862) (lf 1144014369366573110) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 1130494776001740822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 720652910354235404) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 1117015861950873696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 9372062984415078187066) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 1130500274633703462) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 747678908983590932) (lf 3506491) (lf 3506491))) (node (node (lf 6778429477) (lf 9371783753541599313964) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233317385788735498) (lf 9150566961834990714964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941733) (lf 1130525565817438282) (lf 1941733) (lf 1941733)) (node (lf 3457387) (lf 882806692369694746) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p37927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e292cd1310aa149261198d188deb1bd49248d270d5e1ac447b8183023a1abc3588b5f2216194c0de8ddf0a4a441c2638b68a4af130423e4777895e2d5a37ac6f514c231b437a86410ca21a8c35c82c506321ddc41b876305ba07d40ff85911645495633786948deb1bd46e55253849249468cb874a8deb494c33b86af0c921a8c32992491a4e04748c681bd1bbe0c3492886f5155214948bd8ab28f8f20ac3e346f58cbe0b2c37a525385961ab456486650d460c643bb88370ec6190432886ad0d722b2416e81f503fe164462a52518d5a31743578c370c92194c291852522f6311a927d1b90e95493630286269033206c40c524b8e2602a2924cd270422341a923c1b503051ed641587b4a48b131c2b152438cca0b1416f52418d7a0d4291fc4091bb948f612d8da0a47743ec6985239897611f291bc2c505b948d66ee84211bc948ce04286b104b2095c01580c122d548c60da80f9030d48be0da918ca45b159c915c5c521d508460dd8210a4531abc358922781f20612912c2cb066a0c62911c0d9235520d641b883522b9488669085e31a5945de06f9176a207440c63e521f8952487635786ad21f5486e21780c6a4330a341478d7aa42f10ec2a451f18846107c8f852158b6a12a2909c2331aa9484606b91a6a41f0784103520d8472353a905c2391a65333e11c8ccea30702bc05a9182a3ff47fc9058cad031232ca905c1930316335a8a5c665058a452a306c0630e221cfc054860d042d1d1e4118746a413208434a52078d5e369c8938da4a40b204c39e520381a6033c63a5201844e08b464151ff996e33640c78d16a3fb062467051fb8e721c064098700a3f31abc64e9127193547de17291b2a3eb018409051f38d5e108421291f19b1a449c6c551b380c246ca8a5c2dd22960c628f7c8370eed47b62cf85a51bf147ae35791e9811210128f3c0d501a631fa8f2c66505ba456c34a51e39b1a16946f9516d8d5e346c69685a5224e34aa878c63d0d6e43c440646dba2da1b6a8f0c65f22da457237dc6fb106a45328efc0dd232947764128748a3b71c2c4118706a34f020c8d351cd885247328ecc421084a37ca379c79f01521bcc38a51d78e1e02a28eac8130f31474e03180651b1547460ea825aa39f16948e451cd8106472e3578404a3930d741da51c78d5e108421291c59b76449c6dc51c38bc60d7427183fe8423021410851c1a24e37d28dfc0890852031a8dec18b197d46ee0c58d3aa373204c38e51b78ca219248dac42b0b7146ce054870f0dd31ba438e81268ec302a438982b10ddf1bbc3b051b180fa01fc69051af80a2081a8d6c60713a546ae0419182a353208c38c51a7808e025a8cdc0612335461e05491870df935a66b48c83078e35b28d2c3d90741468e2cc83b4a34306a408f519f83c6096a3cac8230f294676412870ca2ef1af48bb5185a30a062c0418cd0a33703c48ccc0a90e1e465e374871d024146560288096a3271c7c403873ea3231c6441186fc8e2f209438b518f8dde1d028c4d12709511fee41587fa84231ac435791888413082400d8210a31b1ac4357918b810a060a8c4c0ff030d461e411870aa30b06240c58cf719a2460e0278096a3031abc211841f22ff37ec8938e02a2fb45e46bc517b898e128a8bcc1e1043945de0708354a2eb43843495173803a45c60178206a2df013487e516d906a1bec413c8270d6d45ae35886af22d302140c350e38cde438a8b3c6530c9212928b2c6130dbd1dd6346830902620b4c18046f98df21dd237ac3190eee1de437d86f50ec620543b882dd0d2a08ac178514ba2961dda0f5c1eb03da19728b1c1310605458633885cb0d25457e0b98196a2bb19bc8a6515b902e45664158764a29f1adc2a9914f1051455e346869aa2ab079c01851538cee1b6a3b7c8370edd45463da914f90561f6a8a6c6a50db5452e41b8762a2270b7c3b3c6b722261d9a8a4c65f0d2d203e407863c8f6f206c3db51478d5a19ec36f514580aa082a8a1c7b30f8b20dc3e2469b8cce1a6a37bc6f70ee60bca8a0c6b106460c9416b8254a27f1cbc89ec81b0ecd44ee1a89139857e0adc063513783e20aa412a5135854e0952372c44f08a60e24009878f10461b92899c54f2263206440d87dca25f19a42c786c508f544b600c802d073d44ae0f281e3224544a6197832b13e5449e044843106da1022892cbd10ba62f2a193c6b1065a0c9a891c6b1064d4486356911f865e1b2a88ec06d0d120efa88dc79b2233201c38f5117817202fc01851158d6e1fa4889c81b1059079e0f281e70cb9128634484a100da10c41df51118cfe1a6a887c64b0cae128a886c5250aa51a8633386a0a2171ab43588b7ca213019c0708076a20f192425144a7894e193425051058aae1b2a881cc9d09c63282880c4a309421a2487f440181120d9c20050ff885601b41ec8365077d43f603380e307c601da87dc1b90aba43e62168548a1ef019c21583df077d10062148400a1eb142c35483f30bea43ce27386b70f8a43c641b8826a1df0aa412b50ed8d5217d41f985eaa1d7197c34a858121d3205c3f3c82b0fcd439e35b8757101620ba872c6a90a160fcc27644458a0e13a221ec43d088a031a871c6950db2438640a90df906e20d286ec1050301436e32f85d709661a6222dc65f0ce61a5a22cc45908b600c2349c65f0d25) (ReplayFast.packedGroup 6 0x4a0494a51a38186030405d80b50d5e377489384091bb600bc1ab91a304494a5617280c3018202ec05a86af043a00bc20482371c014a0693382e502d6335c94085e3251e4a4e6ac9291846e36b2947c0c1017645e2940c2e5250145f617280c1017645f2940c0c10176017c10e822303c216648e4927f1af208dc708527f8b6a35b411b8df8a4fb0f1c1d7523b8b32087a6bac2111aea340c11c8d109aeb08440de8d0d2476341c3048cff24ce340414b81b519f603440cf805f00fe02a438987d71012030405d8d7519fa078410f859925021b543084d75842235d293dc409005a06126bac2371a21182610880b50d5e1ac43048d7524f649f46574d75836a4902304c1b500de35d430480d123ce34fa304cd7524fe05ac66b81bd033e030c060805f045a08a43048d5ca51b109c8c052898c4635426bac0c1036a08a41188d4f24fe05ac66b81bd033e030c02f8d750c1318244039288a517351c8938d44a5131c7c0cf805f024935d66ba92651b594a1e4038786a50b34ec9328d369a9f03446a749b7833e02d402f86af0d6226dc08f527fa4fe0bac941c2311bc549fe0da86bd24fe0d42940c6231a2549fe108927b195e02d435786b124fb061410881b519f603e40c98cd2a4f70844114833919f948ee357841f0846342c8938d08a45348ec12d519f833e017c8cf8ce701da04828cfc0b524511cfe6d982eb1a05182614a81db00fe1ab4388873f0152085c2cc86090c3a4604707519d802602a48ce86e69abb1ac46ae8d9d010e467a93cd2791a6949960f19264a4f30c4c6d75277881236ea93ac1e3050949ce1508d7a8f3f1e2c3cf527181061ac413b8256a3b7476c054526f80a209e40f18206a4db1c34054526b81a248bc69c52699b3a0c4c6d95267810e0cda932c6b1010e09d412c526185760a1292ec055241d496e31185baa4af062c65d47098e021c2292ac0f1023d491e035925aa47700ac0c24c2998520fcc5f3522780fe091a90ac65f24a946de30a91b6a2f70a8412d43378d620cda66bc1830e9e0c2410886550c920c02631d2150c3926de0758184919720e43bcc82b0ef11dde8dc87388ecb0aec103474f83060c2469246f584ba0ac219cc08301b609f48ca433783d20a9c12d41838d7626dc0c186ad0eee1bd419b833519ae19043298ac90226495c60e43378d7a0ce40e186bb136e060c66b8c63069e19043298a6102262c2423e814b02be33e419b8c7c83071abc35880850e9e06f40c1474f8dea1ddc4db83390e9e1d9410886bd03860d3c3248653119633c4638833724ba23360af84a291971abc58a86ad16621924329852522f62c7a3a7c6ad0eca2cc410881c3231a06f468686d524c2344a376c74f00261f5c376476584221af40e18351119a1ab419a8765244e33fc92d88cb19f9489e3b2918d010a1af40e183510d5e1ac40c280af0422334c04280191a92064c657827d012d352667e822b1a211d963b2918c99b30a8c10e4c658d2a233e35b8817105620a23b2c2eb010a233435786b101821d940c2802b043a337c0c98cba8ecb02bc04286af0d62061400c80988e87202c3a143398dea1ddc46686bd0d5a0ce419a876506a2345c1088cfb05d634e492d8d3711972b240fc82bb14a11d964db8765245e335a3b2c6ad0eee1bd419a89bb0d5e1ac492387770dea0cd44db8d250d761904356865302ba2b2423e811318391a5e32486530952051424f43398d5e1ab43588b31162a234419c81cb03a6060c58f852524750ce64db86bd069e345c6328cd9042233ec19b8c7f19b21aec3208653061a057c597847d1a922c2423484b11a860f8c575433781da1af437a834f0eee1ab45988339066e233c46589b70d4601bc08f830d02c21c7c5308b2f0956201c162866f0d2e1d3440b882b0eca1de416e831b03ee07e412449b78d5e1ac44db8085244d497665086ad16621b549308ca6936f1af44db9209869a053c1a849b78dea482c63e926319f204243bb88cd1a4a0c3490448cd8d5a26dc19a88cca413318c3bb86ad24122cc45308b2f058a0b7c3b6878d1042495411b82311a32496c68d520998c61ddc37a86ad05960cd417782eb1592317468d82df24b61db468c878d046e4822905c6bd029a054c1a74b57a416348a3bbc77724ba33e45ab92638d7a48e609e8139069d2d5e3bb925d19f21abc3568cd724c634c40df90f90d62499491c8b56a4cb1ac40898a6ea4c7497435786b116be442c37a86d50a4a34d45b481d324c148e635d86410ca648e2930c6bd24bf188c1a8525d8eee1ac447b86bd0d5e08440c18185015e06d400c80f906a233ec6698193195e0aec04b5231877212a23bbc6b115b21bd408e82eb246229bc3bb86b111e623dc35786530306061406081bd0056087466f811316ae130488347778d7a1bd491886b111ee2b6492e877706a20bac4798d1b054608748ff801b01b602623bbc6b1061a2dec47b86bb0c821abc32981cb03a605740c18b6908fa1ddc697525d8d7a1abc3588d25248e0d3a918c6b111ee1af4357925d16f60c346929231069d497637a86b115b20bac174910b0cee23cc47b86bd0d5e197c92f926116ae045c92e81850eda349468d878d02a6053c4108c7d06a2495492d82371a31498635884af09622da42218b40a4bf197c34b881710561d9492ec1090d620b7c537525b8546)) (q (ReplayFast.packedGroup 6 0x37ec20e8e02a4af377c0df8d06a3831c2c054516da4ce08e46d64ded8d7a070c1a84d4f851a0a446d0418d9a9e49ec311818c9aeb034c3118d3e9a9f063411682310c46371a688c6af083e108c6ee8785a24e376a0c6c18d04f309e414e829f1b0d09e66cc829b1bc906366888279036e1e1406080b50d6206346cc8d511bca383c6a78daf04b6078c1148d789a9f182469a807d033e017c8c080a90e1a20943a480af0626076c123825d2309063668887850c121abc0c68d911bbe34c46a78dab062635d421084251b4747046ff4d759a9e36ac0ed86091a6201f40cf80c3016a017c35780a90e1a1c3c41288130e921e6412685e31bfe449c2048df506ae0d9c2d2927d1bd9353e06080b50d62096c0f182291ae1063613c81b70d7a0d442138d110c12067c06180b500be1abc0c68cd71a36353c8d88d21244202a42f1912708121c3c8b68d2b06ae0d9c4098d290f3249f26a7c60905db49941148d18831b109c6888279036e067c02f807d01521c3c3888813100e1e643ea818d05da353c6a08d431a8d353e2138d11033e017c03e80a90e1e204c3cc818d05da1c4440387d5018235d436a8d4f09c6369c938818b199135d60608da124e235760c58cc29a9f067c2964d438daa138c2964cc58d5e1ab46d08da70daa138c61a42ed8186030405a805f0d5e1ac41f58409005e0d5c1b3825b1b4635ec1769206831b109c688819f00be01f40548711100e1e1c38788130f321c3441287a50e9209e40db80c3016a1abc0c6912708120d5c1b391cd1a86495c662818b198d331602f85a5075e0f1c0c58cc49a87017c69c8d451a860bb62d2927c831b01f4213819f0d5e1a8c35686b10ec20bb46c3923d18da377427185e316be092461c83fd07fe0c54367818c85db1abc35186ad0d621b541898b6306862df427184e109ba17842ed8d8d18de0b9e17682e721e11d8635786b10ec23502699c5e316bd344613c81b70f0a182406086af0d62034406980cb1a2e35046a58d511a7e32dc93891cd1a761d866a383130bc6138c5af427984f21d820c6c5fd06c20d8c0c690f08f0b09e40df876199fe08c4688460d8d5e1084212928a84f309e43b092a7023a195432483070c1208c46998231045208b4175829b033e030c060805f0d5a1ac403e8d5d1a7e353c94281db06262b7419e87850f0e204c403873d0c1a085c6ba8d509abb08a411682eb03724a7c0609281062635741a58d9f24ca358a940c6af0d624a0456852a7a5061d82952c5e31b414a8e0dc8d40a5431d043eb8721024d4a7e1188e0ca53b097412352979a6206e468b52818d5a1ac456e8525039a2b4a3b0c2791a7206e46c891790182361c3048d1b00fa067c05a805f0d624a046bd825704ba0aec6bf80d305221d82940c2791a72361c14b81b91b2245e49408d7f06963612940c6091a3601f40cf80af016a017c069876104ba098412f8cbb232a355293dd2971afd35661188dc684f3479c0cf927b04f2070c06080b500be1af4358829b045208c49408257253a495438e818b10261e141a8833d062632f419c8d58a53b1824699528183861af466fc2bb06a109e693d8609033e030402f8d1b1b0e4954940871d197606244098cdf0f0a460c13c8d7b052e4a6e189833ca4f7070c304819f0182017c93d8d1b1b0e01f407892811976062466f918304ba09e46bd82970626490419c8d5503b2494412352978472365213cd27104f2484c6bf52818c12062c68d527b85d6479a91ec0c1016a1ac40ea81db2479479e3048d27015e02d48cfc1890316339c6619189809e02626bac5990c3935a60c58cbc98c736bc9328d78936f18746e44609818202d435786b1037a18244db919f1b2126de0da81bd04221af493389b71ad2318c213925f230135a635786490ca601fc04091891b4d318e93381b5037a08440cf805f1ad2368469d80d118c649ec0544c63a4ce030c06086490d5a194c14f8c631b5d35a68f38d691aea067c06180c1017602d402f86af0d620614015802d01d6102408f871f100e1c443cd80a9052e0a6410f8ddd1bca16642da91c91bb5479e0da806f01a2479c06592811a7d0a3614b828d1b6549ee6b48d75033e017c93d870ea50305ac66b81b501a232dc8e692811a8d49ee409871d024926de9338d691aea06d40de819f00be377c6a58dab01a201fc14b927b01521c3c409871d136d49ee0de80c3016a1abc358929124f637fa948c0c301821ab420e84211bea383c944c5b50c3935a66b481bd05ca18246c8928f1ae208dc706526b8bc637fa6b4c609018202d435786b11ad2467e8cf92291af5467e30491791b0e49ac0b58cd7033e017c03f829701521c3c4098799233e36342f18d991b2a08e43118d7ea3e3017c01d83d300e5467e3049179018602d402f86af224e10246c5835706ce0eb41e38d88a2f31abc8f84d698186030405a86af0d5a1ac46b4841f084e108c8c0861d0b6a49ec6f94d699aea35a43cd88070e3e467c8bc926725124a4294ac29f1b5d4a268bc8d690f32204c387816b19ae06d40cf805f00de01fc14b80a901a2479c69f92952503178c94451799ad21e64409870f05ca06d40cf805f251e4a646b28d3700fe0a5c06880a89ad30b9406080bb25024a5c8bc80c3016a017c03786af1ade449c2048d6d06ae0d9c6b483aca533499c9478d58a52f) (q (ReplayFast.packedGroup 6 0x1ab4358831319d62d8c5af912719cf1b5493547159aa237948c2831304ba05dc00682468de7498c8fe42e98e2a02a2053c34104c618240c692672362067c06180c1017602d402f86af014e06dc0dc8ce705de33848e380a90e1a1c4441288070e4a1d243d2878723461bcc8938cf123060c4c351850d18e237fc63784e10daa442c174834298e3143418986a30d5a1ac42f184e309ca37b45be824b049a0fec63886d12301460e68684e31a1533c670784e322fd1bce9338ce106261abc6fd8df509c61b546f9834308120b943794ced9a2610846854cd3a4ce36946fc920c85df0bbc14b82991bb637e46f242efa4ce36846d28df924ed029e67881bf19a6468c05382ef1aa1029e0c6926706824834053817102e6098c30491b1033e030c0c4818b247e10848f58d0b19da332419c91831ade09740ec824724f31d2c409871d239548fe0b986b122fe0fb61fa83ed169d483690384211b5d334e0c69267241a334c67ed277247d334e678920d02e60d041318609031a499c8d8819f015e02d402f86af01521c34387882510261c943a487a50e3a35a4675912719a635449518d471bda178c1fd824b0122097404d8cb699a705c40b981bf04c618240c692672362067c0c4818b2396334c657833919f933ae6a28189031633ac6638339230649e46b64d69831a499c1318d6906724a4a906c34104c6063406180c10d5a18746fc8d450316331c19c927e99e30634131834119e2471e3578623251a37d49488d1099e30634933834119c2339c14b83130c1246c40cf805f0d5e02a43868711104a201c3a487872346471c6fa8e0f1a96449c0c4818b1bfe33c466585e32306097412551c799ce0a5c18984e322fe1b5419f517f8d5e45fa673c6af1bb6377c89384e31bb9338690384e31b550d06304818d24ce46c40cf805f2346471c1a08d351a424a0414c80a8868333848d1818d24ce1abc358834119ce2d7c6d08de5241a470e2f18ddc99cf470c0b88ce6a387470c944523f9b420a646f251c399c2471c8d18609031a499c8d8819f00be047492b8da11bca0a64054870d104a1e9490691c31bb94836304818d24ce46c48e3819f00be33848d18de51b420a6405480c3018202ec05a86af081248341b38dd886830ea4324865302de0d04673cce1238e468c1318609031a499c8d8819f00be36846f28d41053206240c580a919ce330c3868339230620946b2825d0dce1d2491f528b8daa14b2944c1b924914a068e391a3031a182406180c1017602d4357927d081248341b38d28a3fb47f469d42e98bb617841744cfd9a0232bc67e918324f3076494e51cb80be04828c4c0f702353386304818d24ce46c48e3819f00be468c93b80a90e22201c3ea91cb24fa4a046d78da724f234ec6b4818d24ce02bc05a818923123382940d1a3239649f41898609031a499c8d891c7033e017c93b80a90e22201c3c383a9018202ec32886490b724a02942c05f01521c4440387870e1e204c3cc83c706b20ebc2cc928184460b9419e527d831a499c304927b99ae488469a43ff8bc60ffa6b4c18d24ce34ec3048d691a4149e60cf81b91a8636aa93bc2972529472e06180b5239549261d4923b8c92194c254520d8e1e204c3cc8357005e017c1e3923b075d47de172821ca38f468c1d48609084a108c8ec8d351c1e47340dc91bd99a2062c6a851a38c46098a4dbc34b1b95098e1318db3031a098c3048d23018603044db91c71b9237e46dc8423083a370c6dd81b9239a46f469f49b7831a499c1318d9d052e1824691831318d646c40cf80c30182017c35786a30d5a1ac4054870d104a1c943a487a5136e36e48938dbb1bda37e46e485e316fa2d7c126824b07f61b4426f84e52303077c0ee917d8bfa43c26fcc6ad251137b614b8313001e00440bb83f7049926de304818d24ce46c41318d9d052e067c02f80a90e1e204c3cc80c3016a1abc6e383cd136e0ebc1ab835d24ed26de06180c10d5a16642ce89b68de700bc10e460d875219243298341836e06e425442638c12063493391b1033e030c06080b500be1abc35682630c3a16642da8341052218340dc86f301521c3c40987991ae208e48e48e01076a0d5c2044d71847237e2379c0c3016a1abc3798df5083e10146f946f3818602d43578423083a10146ff460d9bda48321a0cded2546098c0c680c301821ab430e85b50b32182493391b1033e017c6a78de31bb6377c1e684230de60eca131cded0c12063493391b1033e017c35786a30d5a353c131818d24ce353c6f686bd0c1a0bbc1a0835085df10841774341837237b40c692671a9e183430491b1033e017c0548711100e1e1c1a086d5252e36ac189833d05ca4a3c1198d70868318240c692672362353c0cf805f01521c44403878706820b9419f917d04664a628bec609031a0c4c94792488c1b18240c692672362067c02f8d5124f206e4707918101521c444038787067a08cc8be42ef8d5e183421391a285d30bbc17490f0a34710940dc8da29a23449c6ff4263a54635046938c6d1bca36846ef81b71a22341c05480f10e1a209439287490f4a468c2f184e307fe0d841fe8c39002205dc1b185190d9e092418a826321e1468e0cf8d1101521c3c409879923ee468a91fc18d24ce368430491b1018602d402f86af00720764009824906ae178c91f51d9a3b2) (ReplayFast.packedGroup 6 0x20943738cb9007208a46c6835d233d32e638688250dce01f402f8d6f19720d7401a919ea39f0a7c03e81ab00be02a438788130f32369c6bd91cf1b4a126493151cf80be473a691c33f04fa195432486b11b5e380c04383371b32348c8ec83f509320c1c68982eb02e62b62691cdaf010e0cdc6cc8279035601f402f80a90e1e204c3cc8d231bf612644798d129a47029c35786ad06ba348c1e58e09220f10b42ad85489a47017c1d64c639b5e021c19b8d990452318a13ec1ab00fa017c21d910724ce0aac6fc8da524fe348c3cc88130e1e09f40545107814e10ec3118609220d49fe63883411b4931c61d4841d18e149f6148829b1afd498e4798d008c130aa43044d238d5e1ab4053843b0a92017c691835d076a0eb42cc83cb0c3a0aa46d4c55b1b51348e1d48c718682369a479c0f105d646ca19fc5e1067d1e1e0448786867f348c19f8e0f014e194432486b11bfe31c406480d30196370c66580831bbe33ac6d585e3062623cc93182a3018e10ac6fa85b91c1a49c62ce8b74a4c7383c6c892630b3e3832931c6510c921ac42dd8b74a47f364470786510c921ac46fa85c323fb16945ba4ceb854249c2638c33f1bfe377c691833f1c1e108403e805f03560a7c054870d104a1c943a487a519d6499c6388daa99d7348c19f8e0f084201f40d5805f053e02a438688250e9236446758dab0bc60c4c0ed824c99d70cfc6c88d231c1e108403e81ab00be0a7c0548ceb045a370a8e1c5a5076933ae043870d104a1b9c38588230e0e0cfc03e805f0d620a84938825704b6332c12e81d5006a240e1a183f1233d202615184e08f0f10a420247139b1616746ca46119b1618361168db889c3022435784e0867f0cfc2f0c42923d5138621480e90c1a102226ecd99045a37221a1c03501250cfe2718ddd09c618446d389030516348c701928d035a01f402f83130daa0d0c1518dbb01a602a438888070f0e0cfa1a1cd2309c6380c36a86111b4e0c4c481828b251a06b403e805f1b1a0b9c05480d11a8e0d0c17591830286373a1a1c6550c921ab43588add060e050c17f42e789c6363435686d50d620c4c5be85e10bb631bc26e84e1035a1a8c38888070f0e0b9c1a146119a464a3403e81ad12060a2c02f84e3054236ec06980b7066e36347018ddd0daa18442cf8e008c2302a438987d710121842481cd2309c6380c05391c323fa377447fcda70d5a1ac418986d5120623fc06380e919d547f669184e31c06470c6d38ddd06261b545bcc42b1be61ab435891b71c0216745bc51e78e261f5c4048e0305324a3436a842b1be6380c308859d1c01471e70186510c921ab435891c6a387138c8e151c78b86478c5bc51c38d62021c19b825b1b1a078c1148d6ea35f10d48f551a3845a3642691cd230c46370c11c8e0ca33f05c400951979b6645f611c8de2997f034c0658cbea20f36746bac22d1af5350e6dd822d1b19348e271842f0c4647ac6914d378c46348e6dd82391c011826358808704b600843044ceb8d7a1c9e07383508c131af435c86b1010e095c12d80c703c61822376c00f0759183601180c68c130374144452d8d62021c154825b005e1abc21a840884fb0a4413e4341885e194432486ad010e0cdc131c2a9031b16fc30e40a78c12029c06980cb031a348c65991cd0c4649f20c6c0a701a6063406180c10d5e1ac413181b9068247ac37687610a5a18346ef8dff1c1e0c4c699460d8a5a1bb406191eb0d5e1ab4358860d16be2d8c39386d523851c9e0cf8609031a499c8d886ed04c606dc29680c10186029c06983410ec2467c39388130e3a344c3e9c0f12395183613181b9036e192432984a304c6030c1a0852d062618346ed452d8182030c0c680a701a60d043b092671b5e098c6d081b91b561b540db8d0101e21bb4051819f00be14b48cb87d28ec337e43118db88ddb098c0dc81b70c92194c251834104c6030c8f586ed0c1a37ca376c34104c606e40db865309c637d488380c30c1b02bc1ee856108950d06306826284fb188c6ce4263814e03440658cb7239a351c0c692671a76098c6a885e30d5e1ac46a0827d06262d7c1f88b4e84fb029c06880cb196e47346a3818d24ce34ec1318d510bc6034c69f80a10c1246c46a087610626352c0df8cfb01e20d0469b81e104fa46ba1a0c05f00720764376824c84c7029c0688d74814f063430480c301821abc1a080a71a56449c6fc927c814f0d041318609031a499c8d8819f0186030402f80a719d606dc0dc82ef238e02a43868711104a201c39287490f4a1f548d18df90d5e468c89386a30d5a350c8cf918501e205dc189831518da377c6ee85e307fe0ff461c801106c20d8c28c86cf22fa09228cfcd13233e37926a1cda1240e36ac6a18daea34734246d28ddb233f03c46b4c31302ed33ae8d180a70682030c35786ad0d6235a4675910b224e48d41898b6316be182c8bf83ef87de2d1a885d1eb23b133ae6b491a30182030c0c6834122160bbc0df80a704c6182493391b1033e02bc02f86af01521c3441287250e921e9438a8ceb224e461407881770626479c6a051859a0e342c8c0cded07fd33ae6ed831319d5442e0c6910b0182030c1a082eea217468c0c682630682471c053860924ce46c40cf805f01521c3441287490e4a46c40e0819f015e02d437987152216467c6a0510b8d5e)))) (q (q (ReplayFast.packedGroup 6 0x1ac47078c7318c610a48f38313251f37b45af8b6302ee0fe42ee85e50da6146407a80f321e14a263cb9281904a1e9293fc0870542031a376c6ed02ed49de1a58dd6a4331abc35686b11bea37ec36a8b6312e20c4c6d2921385421ac4043825723970af406351979b224a2c6cc43b380721abc35686b11bea362c6fd86d516c60c4c6d29265045235b219fcd7b19d632ea0efc3a9075a0ecc1ab835d1bf2478c701416d998633ac6d04039867e00e40b680d1237505b690991cb24ce05b40ef80390d5e376c6d9912707da353c91a9196a4270abc0ef816d23960a8c3b080a7101200e491a9212a41b208c39b81c8a397472c302816d00721abc6ed920d224e48d28e5c0391bca0cfc01c81df0d5e029c311816d00fa361c6ed8db32376449c24c8609243206846ee8d071b42465c1fa80f103b6472c38f88070e9a05cc126521385de465a906c279232f05b419f803900fa017c6ed84991a0e03c40d4919882db05b48cb51cf81521c2c387882310261bf43cc8073000a0eb28cbc039232d46ee35786ad21f635020b6c3a9067e029c0ef803900fa017c0b68809243a188c6f291d923760a648fd80a9239e37728fdc1a11a81473e1ae82a300d6029c02f870f10261e641da8599043e009c8e6c0e91bf946ee9338da082db00e41d481df031a3794212807d04f2017c19f8d8f0f32204c387816d0151363e21283a90d5e1ab4053854900be363c1ab835d1bf2478c62f83b29bf31abc204c0890811363e21286af0d5a029c2a4805f075a0ed41e585a51b1d35c63588cb79b4e0aec12b4039867e029c35786550c921ab435880390192034406980cb1a7e319c1898cb7010637e42168dfd23d643ec6a38d451a7201b424c8d71060e33ec6a88e0985d6381e2f18ad89bf30cfc01c80d1019632dc04180d31a7e319c18980c9014e077c6fe91cd1bf137f603582a3018d32de35786ad21f632da6fcc3a90d5e194432486ad0d6206342e190fb1a8e354469c85e323f934fe35786ad21f634fa633c6af0d5a43ec69d8ceb196d10166d78ceb19a1063632886490d5a06320eec7250e921e940ee4039867e00e41afc0890d5e10cc202403983560cfc053805f0d5e1ab41af841b0a92152c63380391be6126468580f102421c64411873721f607246a343ed855637e201cc03906be0c4c35883ec9ae3194432486ad054a187448185be98cf0ea420e8d3723b118468fd81c886bf00e414b81ab067e01f402f80a90e1a1c3c41288130e4a1d243d2871d06be18440ee8df30932484c685461186be00e414b807d0356017c054870f10261c7419f861118de319c1558df91bfa35c46dc4c6f80be484c6374dfd85460abc3b04c678d5e0cfc3568039052e01f40d5805f01521c3c409871d06261af493188f318de319c6a1d0fb06a1319e1528c6698df37ec24c8d1291e706ac03e88f298cf029c32a86490d62188c6fd806d0932240c1838d1305d622ba308c437087637ea1afc039052e01f40d5805f01521c3c40987990e1a20943d287490e4a0c4c19f8523014e1abc35186ad0c22077463781df0a92317c1af83ac98bf0f2c2ad8dfc86bf1d2403e801106be093428685db21e5077e216833e83bb0c4c14b81ab00fa1a8c35686b109ca137c6f685e307f6093447b824b16fa17f40ec81df03ba0974368809121e2317c8ef8c668c23350c8e78039052e01f40d5805f01521c3c40987990e1a20943a48725067e029c35786ad1bda46ec06282ab0c2215226a1ce091a8600e414b807d0356017c054870f10261e6438688250e921c9419f80a70d5e1ab46f6842d0a920eb41e683cb0ab6381a704ce09054646ec8e7cd371c0546ee01c829700fa06ac02f80a90e1e204c3cc870d104a1d24392833f1bda14b2704c3a9067e194432486ad1c12380c21d818d854a0632704c039052e01f40d5805f01521c3c40987990e1a20943a48725067e029c35786ad1bda10b42968549054a18461d6855b0c1b0f2c704452d814e017c35786ad085a15241d683b50796166430e855b1c1100e60d5833f00fa1abc35880390112449c2198409005e18346c483370a5a096c1508611084a13726c4c6af0d5a473487d8d23a37632f2306c6af08660224204836706ae00bc893805f0d62183419b852d04b609e415080a90e1e204c3cc84dd0c22017c1d683b5078e16946c4460d8d5e10cc044840906ae0fac02f92070c1a1e64409870f015246bc93b4039867e029c13e8d23007210948ec8421241a01b4043833723e608b46dd82a1120500e6691829f03560cfc03e805f01521c3c40987990e3a00e49338da7197236a66d284992426340265cd26706ba10b4306c0a700be1abc3568549075a0f2c6d440399a460a7c0d5833f239e00e465c833f03560a7c03e805f01521c3c409871d0c1a498e02f8d8b093233fc909c0f10241183614f805f01521c3c409871d0c1a126411691c380be1cfc0928d0299730a7c0d58d4300fa017c054870f10261e6405386af0d5a0d7465c8d7f233e03142a483ad0796363e2ad8d8ea33f021c358825b03c6484a65cc35d00be02a438788130f32470a01cc08700fa017c054833f014e1ac4150926519d6095c12d825d0042075465c8903007237ca481c4370e0f03a406340398e1a2094373870b10461c1c03e805f1ada331c01c8902997301f402f80a90e1a) (ReplayFast.packedGroup 6 0x2d7c5b18b5d0c0e1372518c0dd012d1d861a087d300720a34177807d00be09e40548711100e1f5438788130f320d042f28d991af61d846c78809a51636423b0c0c5233d17961168340851b0bbc1a080f30ec20a342f247d3845a361a3b0c42f068203cc4048d748bcb00e403e805f0d5e1ac4054870d104a1c943a4822d1b0e0c4c4728177001a091c12e826104be32ec8ef8d54868303cc01c807d00be36cc0d583411b920a7c054870d0e1e1c444128813100e1c943a487a50e3a1f542f28db918be1d8493391811b391d866d98dc9035600e46bf8a312516370a2f2c0f31b6606ac03e805f0682372414f80a90e1e204c3cc870d104a1e9401c80a70d5e1ab43b092671b3a17940ef83cb0b46441c6df47619b921f4c2168d8e868303cc6d981ab085e0d0493382ab0ec236742f283cd1b8d0d06079842f1b6606ac635803900fa029c02f86af0d461ab4358927d1afe02a4386870f104a204c39287490f4a1c741a08db918be18245188d9d24d24a3c6e1434181e636cc0d5803900fa0ea41a08d9d24d217940bb83cb01de03c46df8ce3027e340a631c31305d62b4262fc6af238928c624c91c29013029c30447d38752192432885c30d5e1ab46d98d7f1b92370c376c6d50b4a30d22f2c07d00be03cc14680a90e1e204c3cc870d104a1c9411f803924d21bb20efcdb306c63722079c039014e1abc35682af03be01ac93382a301e6106c2f28cd30ec21f4c6f280e9018e25cc305896a8fa74a3401c80a70d5e1ac436783130e16239448145e585460ea4270862323b103ce07982ef835647ec90e81ac81e703cc0ef82a324ce01ac157803900fa029c02f85e10ec20bbc054870f10261c7439e87d30bca1b4a39ecde501d2138451880c68bcb1abc35885e48da71abc3568daf1b421b540748973018d1786216842f01ea0d8429683630d9d14b62158dda86c71abc35686b106261b545b14361885e10ac6fd40f588563692079c1df0546499c01c807d014e017c35786ad01e6188c67e80a90e1a1c3c41288130f4a1e6407a83610bc2168c2a4880906c6317c1ae83fd0a590d8603e805f03be499c15180f30c4633f4054806b0072029c35786b106c2179618988e50e0d03ce0ef926700fa017c079842f19fa02a438688250f4a10bc0ef9267085a168a079c1df0546499c01c807d014e017c2178cfd01521c3441287a501e603d66d08de509c20ff46ee40f380fa017c054870d104a1e943a4872503be0a8c03580390d5e1a8c35686b106c20c4c5af8b63250a05dc36a86d31be2003c00680f501e631cc200824723ce17dc2f2873d07f128c639b8ddc8fa70a8c933806b0072029c35786b10d9e31bc404878506262d7c47285e3120637ca3c2c05f1b511b3e35786b11bea36ac7079127062634cc6ff45e18e1e204c3cc870d104a1e9439281df24ce00e403e80a700be168c40483ad06c6003c6b445a3807201f47078dab0bc237fc1fec35d07fd0d8e38788130f32499c65c8da686c31c4440387d500724a2c63141ad835606b46ef41df8072029c35781df01d20d8420d8623246a18343c2436183be03a401c807d014e017c1b08ddf237610b40d0862304f218340548ddb0e1e12644098d070e3a1f4a1b0c1df01d231b46c3803900fa029c02f86af0d461ab435881ad0b46188c13c8de501521c3441287490f4a18346ed806d224e377439b80c7054236840ed85e307fe2d7c61c824907fa0d841b183150d9e17f439ec51921e11cde3578087254a25aa306cde51b0e1abc32886490d620ea42d285c312ca25a46188b5d018e0a846d082b5048628c22d1c1df1b0e01f402f8429085610bc6ee8ddb04f237941ae85a501521c3c4098799075e0f346f141df8072029c35786550c921ab40d581df0836168c2a486230a961834385912709320c1c676873723e60bac58c860b16291cde35786ad18de43ec38c920d1aa11c2e20d910a8c1b1abc20d83a923d247622d1c41b0d5e188c9468e0f084a1084688921883bf06ac03e805f0b4610b4311827901521c3c40987990e3a077c6c792630b4610b40d5807d00be029c311827901521c3c40987990e3a077c6c7870b10461cdc35786ad0a92152c47990fb0c1a12640e48cfa8c1b3514114818b1ada0ce466341df8d5e1ab4053854900be31bc2ad860d03bd168e01c80a70d5e1ab4358873d0c46168c6c88d990daa03a45b1897112e6031c18992728b4706ac03e805f0e7a188c13c80a90e22201c3ea80390d5e1ab435885a30752449c6f6917f06262d7c6738b62a2ff01b4053917f0e294746074927ea2ff06ac01c928a9bdb06ac03e805f01521c3441287a50e921c9401c86af0d62318c8bf80e90626076c6f683f911ca091c048825d013633422d1c2790072029c35786510c921ab435885c32432168c2d2896516ba30d418991978daa1c569098daa8b471c3441287490e4a06ac01c807d0d5e1a8c35686b11c1e31cc63180e90626076c5af8b6302ee091c5ae86d30e2a03bc07a80f304ba17dc2d190f119ee06449118cd08e7b10bc13c873d08560eca39ec1ab00fa017c0548711100e1f5401c86510c920ea42e19197035601f402f80a90e1e204c39e80c5017200e435786ad0d624a442d28b5d186a0c4c19a86d51b56474410b5291835601f402f80a90e1a20943d287490e4a00e435786a30d5a)) (q (ReplayFast.packedGroup 6 0x321c63d8e09194d0ece311927b0caa19240ef830701de004435786ad191236846d38d7b1a0236bc03380e105d6108407983a9062223cc87d83df1a76033465e8341808e01da188c6af0d5a36ac67082ed8daa2c62079cdaf18d21abc32886490d461ab43588da50b8603cc56b8b13165a2ca418884e509be1b442ef85d921e10b9e32a8649060e004435786b1190e31ec649910318c5077e176862324f60d840a082ed0c4649ec1d983ef06c203bc1738d4107be077c6ae42e789320ea493d91b107fe10146c68d470682018c946836305ce0f7c05481df019a3322202c31309321abc35884210bc623c45af84e303ba352c412870d0152033466583df03bd0ffe6a883df03be062c66843ef8c9219442e1836101c21ac41ff8ddd1b0e376c6f2860d0b4a178c1f743ff8c9219442e180690d620c4c1ff8d8d1be6380c2d288ef22710ffe18986490ca2170c35883ff0bc62dd48f6871287ff192432885c30d5e1ac46cc8dfb1c2216845ae8b7507e62d321d9c2ed0c4610b41d943fd851a0fbe0b98b74876710ac1d98ddd1bfe380c18986d5238d0ece1d98ddf1c1e0c4c2f1923e8767192432885c309c617841d9828d0bc637921d9c6af0d620c4c1b18b5d1b321684708436180221abc32886490d62321c6498c9d194e0c4c2f18b5f220612642e191fd19350bb6176801102823222177cdaf0ca219246d285c301e63312176c6f31a4109f604180470131077e02380e100d201da077c0ef052e0a546c340ef81de36820c3c43b031903d602f80a900be1c3c409871d23ee047a053c1df1a250046053918d01ea00445ab40f58c46029c07a92670546463417740f581ea1abc8f4827c81eb004466b80a7018a0bb4933818701ea0d820c3c0c5017e188c93382ef0d5e1ac405c80a7030e00ac10f86510c920ea42dc433780fe46ca177c01119ae029c69a84e1244103d607a85e309c210ac6f942ed818a029c270827d8c46029c8c6801119ae34d468d82ed2441077e2f18d0081e736bc2d28d7a81df0a6c6bd40a38f2a1bf201cc1af036634341088d308023004406980d1007203bc07980a31a7e077c6e140a380fa00e400880a301e603bc1778de5014e09f4151806b0e7a14b42708ddd07fa1e9c409879906ba017c03883ac85df029c01c801104fa0a8c27080f301921abc358831316be23946fe842d05de0d8c93542ef814e00e400880ef019209f435886af11ca37f40688d51085610b434b427d84fa4a0c6c3428d9b0e379435786510c92170c6ed85a5186109f6079823f0072004407780d10d5e1ab4358831316be09f41d49127051a0d8c2f186cf21f6351a146c0ef1b3203bc1188e1084fb1ac4357803901e60c4c07786510c92170c5ae80ef0d5e00e43588b5f0d5a2d8c3038d99002203446a886550c9208546eb8ad102860c1a079c01101a609f465f8d9d01060cdc079427d814e00e400880cb01de0344633816d04fa01ac93382a31a7636ac369842b0d2d09f600880cb067e034463380ef080a029c01c80c90d5e1ab413e828d243201b438a86d512e6031c15082311b590a3635786510c921ab41d485a50b8625948cb8c3484fb00e407786af0ca21924356842b0b860ecc2d28c3504fa1b541e68e0c84fb1abc21f8ba281df004406980c90072029c35786b1085e188c0778cbf1b66020c18988e1018e0aac079cd7f0022034c6ac4011802203cc01c86bd0d5e1ab4358827d05de4a341f7831316be2d8c305828c87df004417786af246a449c38542ef84fa004420d82ef07da46bc1f78ddb083a37721f7d1af00721abc35883131a6e0fbc5af42ef81e61af435786ad1a860ffc8d182ee87ff0044177822d22f10d7e13089f485df03cc00886bd0d5e1ab41778c5f083e350c6e142ef802203cc20e84231b760d7c6e1427d802203cc35e86af0d5a09f494682ef084a10846a183418d5e368a177c6bd0d5e1ab4146cd431c1d09f600880f3014e0a346d082ef240e0fac20f827d1b550bbe2118c711b1236aa146c41b0c1103be3048d9c80230d04079803900fa017c35782ef051a499c6a780a90e1a209439287490f4a13742d1876101de37946ed91271bba1cdc2f183ff0022092412e82611986037404d40ef8bc2353c177807d0d5e1ac41898b5f11ca05dc00680ef01e2091c12e826104be47ac2f2918506c6178c36784991be51d862d184dd05de01f402f834101e60a349338d4f01521c3441287a500721abc3b08de507fa1e1c6ee47618b461374177807d00be0d04079828d24ce353c054870f10261e6438688250e921c9401c86af0d5a1ac41898b5f16c623940bb800f001a03bc123825d04c2097c2f286070769179667b8cd11af2015451845a389ba0bbc03e805f068203cc14692671a9e02a438888070faa1c3c409871d1b42168c6d780390f0a4a2c36745a3851a499c6d084dd1b5e0bbc03e805f068203cc6a780a90e22201c3ea870d104a1e9401c86bd0d5e1ab41a890fb2516168a26ec2ef00fa017c1a080f3051a499c6a780a90e1a20943a4872522da45f4155806b007201f405386af0d620c4c4728177001a091c130842f018e0374667428d86821f4c26e82ef00fa017c146827901521c4440387d50e1e204c38e80390bca3664931880889bb0a341a083a90ec2137418987d289bb192432885c301e600e435786ad0d62) (q (ReplayFast.packedGroup 6 0x1da0b6cdb3045e378a053c6af0d5a03cc87d80a682430044644910306c63282053c0f30066004435e834d014e056464e40a780661af41a680f3014e0044090816d02b2321a0b6c16d035a018c123815924de4802123c421035a49f40d5807d02b200448818ca1240602a438888070faa4a2a0d6c01102b23232090c0330d7a0d3409080330d7a0d3407980a70caa19240db81ac8243029c07986550c9204840d6c30702b206b2090c0f3048e036404180a700660ab403480c7024209e41b0412188560482123c2e701e505b60088159194d029e12b8033048e021c15486b104b6078c07986490d5a194c06181b703721874053816d05df00449008c8684af1ae435e8033048e021c15486b104ae096c0f1828901e60364010921a814f16640ea927d035635fc681873f00c603c405341238e821f5c390812285cf00cc17783410621091e01980f305de09e435786ad21f600cc1738143048d0d0618980330d7a1ae41428279067f004435786b122060d7c63a4311802209e464642ef848e0bb6008815919110a3638880a884f30564123c6bd069903ce0199240811b09748d34033802219243588653006602d4060819f011a349c6968c7d1a360204031829b0c4649ec69a926519d6095c12d84211a3232cc12e801b007e03cc01c80cd252e345c29181b702db056c25140f3802231f420590fd1a51023601980c1016a004432886490d6203cc0468c930c4605b46d0825b005e0a320b6c08d0c4648d46f282790066361c91e8ddd0022324c079819f015e02ec2f1816d048e4a8c1ef834100c60044649807d19860334054870d104a1d2403b8249009609946b24247936e07020b6c0af036e03ba046c033018202d432a86490c4602346c6816d060e342c1758d711c06194432486ad0d620c4c56e8ad90c0e16ec56b416d811a004464e81471b9d023631180f30066030405a86510c921ac404681b9048e33ac12d802f051a05b2123c033011a06e432a8649048e0c1c31180f3015e02ec17783df06821954324830705de482c8ff408d8caa192412383070c4603cc1d48033018202d432886b10382023412d802f035a0a362dd90f6835b004435786ad190e31ec653910319420bac176408d851a0c4c04681ac851b36bc6bd8d0105d60c42123c62301e60ea401980c1016a1ac40db81bf031a0f7c123801b008e096c0934247815e02ec03b41279a46049c36783632379049e2718126835b1abc3588ad915a2178c678418d8022329c8818ca118fe0d8c6448ceb031631d20b6c01118ea062c63f41279996062c6a540f380fa00cc06191d3031a47640798ddd1b0e37946ed923d06ba16940938d0701e206b42f18da102da49946b2803f048d06b63248d87018606346f28ddb0b4a19442e186b107f9049e061818d1bca04740db92571a82138c14685e3031605b2079c6490066030c0c686510b86030405a86550d6203cc6c68e0323c60fbc061818d1c06478c32486510b861abc35681bf1bfe1b548e38173186903ce01980c3031a192432885c30caa049c18381ad03720fdc079823f24ca0ecc1fa8d3903160cfa1fac2eb1a910ece1d9871323da0ece35786b107e903ce32486510b861ac407983b31b1635ec6ca83130bc649c21fbc6490ca2170c35786b11b32344c6fd82eb1c2216841facad702e62c4a1f7c3071a160bac56b8313196d0ece17583ff06263402079c6b101e60c4c70342ef8022322418983ee835b48ec093c0330186063435e81b7037e049c0a3834e82430bbc6d540338d6200cc04382a104b600840ef8033010e1ac4150825b004200440908c7d01c2031c3118d351a36349c32a86510c921ab42e18d2b0b4a06b41838cf905d62cb436a842d1a6106b6090801118fa051c69241218d6200cc04382a104b600840ef8033047e04840b692651aca00fc6c380630c4648d46f28ddd00fa1ac404382a104b607546ed835d0b4a06b468380f1048f004c37388250f2e47220d6c011192600cc67581ac82431ac401980870542096c010812103bf03a421580c682431ac401980870542096c01081870c92194c25486b10066021c150825b0042061c09041ad827605048ff418781d205d621680c68243188c09081278c9219442e180110d5e1ab46438ca71936440c3768ca08243192432980938292127a01cd1db012500ce32886490d6200cc01c927b035606a40d68ddd1b0e36846f28d070932178c2e18ddb051a16940ba8b748073049c69381af0072048467c4127835606a40d68d07024312640c34033a36200440ef862324f60ecc2028033192603846e5834b01df0044649806d07be01dc024804723fd00ce32a8649060e03bc35686b1062600cc6c68d0b1c06018c0ed80f105d62b7456c8607014f4a8410b403386261954324830701de1abc35883ef01c200cc0908b5f014e178c1758d9882430c4c1f780e10066049c6cc8cff23e6077403080f1104a1c6c090412781c201b403182eb1a2633b468281dd104a1c341a580a919f60f7c0668077008e32ba046c08d0d9e0d8c93b408d89c6460c1758d9080670c4c35786b1115622bc5688ad907ea029c2f183f701e236640ed88f3024e1c7c40386eb0e9a004c1238033011a097404b8cd0880b077c91d842d0d5e192435686530a92131c25243ff8d620bac6848d13014e47f21f7c0110d62) (ReplayFast.packedGroup 6 0x1abc27d43bf80da0efa04bc083012d026e041809a8b1f19a42c745978cd2165a2c9c6690b2516563348594890719ac241447f8cd611fa23dc66b08f51206335848080ef019c03b460d8cce1a72305c6670d3d0ca63588328864b1ac419243218d620c82304c08521b90606042818082ff02140bf4185810a0612281c6af0a0517961f58032814f021c05345e1802247e22d1c67d0d3514b6025910889cb004464e44e18022325a26fc011191913760088c88880b004464343ff802231f21fec01119250fd60088ca487db39740c58e20831b38d40c78e20811b02340c68ffb213e050c8128189027a3e12125c7690423202c3ab418d849602340c683ff07fa0fd41f6813d04210ffe7f6901d03123dec09e907887fb08b472743f7809e02621fac189045a39721f6c22d1c690636125808d07da050c0c643ef865e0a021f6c08d028641e21d9c0d90133020c04c424b849602321b1c4c92221092e0a0824a86c33ccc0c5902a86bf0d7c0c581891da10d7e780818f1ecd092e125833f828e400a125c1470276075681581891f1502360ea824b2106428c80490991f8a0b9c816808d03163ce2046d00901e206a403e833f01ae023219fc1db051e018c92942e782b242b2125c24b1ff641b48488fbf00fa06ac18980f100c60a6c0ed82eb06c1092e12582e7067e3fcc79483110316408a19fc33f1f5e3b847e081590683062c7d9433f83b601fc148833f1de6033c13082490e9220943af82b0867f0bac0d781db00fe018c148831306c50b9e7f68f1f0316063c80e814d1ef5092e12582e71fe63ef406b8291055a1c64411875d0622408c06a86f5234d0c460ac909285cf0b9c7d782eb035e076c148833f10260c44801433f80fe035c3a5808d04910c46031871d0242054c7ad42ed82b2400a173c1db00fe0a44189824d0e96204c38e82ad1f8205647d9818902a63d2a156c1ab00c60bac92a424b9fda3ee40788061035641a418980d705220b9a0eac31105da0ab483690691cfe3fb47dc8313035603c419f901d03123dec93c804f00fe0a44126824b03aa076412e8207206d0cfe02f829101b20b9e928807f0106093412581d904ba465481b42ad855a0b9c14d807d03560cfc18981db049a1d24412878325350cfe19f909085db0c4417682ad20da41a473f8fed1e3e0a4403f831301a609841258749104a1d7c14882b085db0bb4188807d03560d0483690691cfe3ee478f82910626017c078826106be092a1a0c1ab00fa018c14d834121223efc18981db06c703c41b0c24d06bf1ba43a543418536018c0d5807d067e0c4c0ed824d0e96204c38e822d24aa38fa19fc22d1d110c4684190a3045a3a82176cfed05cf393c1168ffa855b0bac7df822d1c7d09e63eb878884af1b241a64211a13e06361168e9c807341e41758fc0806700cc91786bd00720d42090c0ed023d00e6019922f0d7a0d3c01c806b006608440b586490ca60c240c18cd9005645ac0de88cd0072499c0088c9d1912188c2f18ca6814f1ac48bd4039806648bc01c40938022324201cc0330072377404286af0d62024c0b582110caa192418381831b42178c3118de481270a8491440398066084432a8649060e1af401c834e807f07fc87540398072057c10886490ca646340de84a2807305ac0c18211010a004435786ad0d62321c64e8c7f18f6018c14d8081034a0bac3118ca70842178c644923324ca33ac150825b04ba320c63a802b019a00fc01c916b07e606f458c86d5194100ce049803324823494008815918f900ce049803324ce188c93d4093814e372c05380930022056464940a78126029c0c68278814f095c189818d012600cc933812100661af41a680a700360ab2090c0110d5e1ab465390fb02410ab693382ad01b2020c35e86b9014e07841408096814f029c155806b0c92194c10e82f9243d0ab60088c8d0d7a1abc35686b9050a43ec19f4257812600cc93382ed1b3d06360198093031a0d2c07282a300d6195432481410602072c66c8223004e46dc6fe41dd836e031a0c6c01106963242049c6bd01260d42093c1e1041903be09784a4812700cc933806b0022190432886490d720a8c049862301de324c6ee8da11bca178c0938ddb0b72378c10f859d0036078487e8d650b2237642bd8c4c81df188c04980330546499c03580110c82194432486b90d6203bc64e8da71c060c4c0938df30b72380410f859d0036078487e8d6f0b2237a42bd8b6e81df188c0498033054601ac32886490ca603bc07081270b72087c00d802700ee061c0df83e70949049e21680e107be01dc00b89030a6e112a079c3b9094903be9338cfd054601ac00886410d5e194435c86b1194e322421085e306262d7c0ee8825100a03bc64d860f194a166410f90ff03c2325c2c78c830af62dc2077c4210022183c2ce8ca481270044324865301e6324c07080ef1bb6024c92440a981521c4440387d50a5103ce01982a324ce00440798c9d1bfe369c18981271c061b545bc88ff1b9e051c0e04127802232743248653014e127c0a484a881e700cc311818d0546499c03586bd0ca219241a780f3024e0ea42dc8309044503ce07082a300d61944324804700ee0c241ef85b90445029e21c83ec806703cc0538033002209e463e416d810e43ba053c0a7006605b46c34247855218720d6c0670096))))) (q (q (q (ReplayFast.packedGroup 6 0x76c189824d0e9646e41568ee1027a3cca1f6c369073d0d2601c818d01a21efc0468349067208a480a4349831a1efc046822906960fb219fc3490d950bb621583be831b00e43df808d031a393c804833f1de603341768fd283ab115423d418d831a04243df808d03aa20943fa8e2102a63cca3fac18d05cf013c3f941d585ce0d2c74e418d8f7e00e4050808d03b606343fa8313049a1d2c8dc82ad105e20c40a381d4831b06341a5882302823a72411c1db1046076c7508e3f06260ab4927824c90473ccc908825d04921d2c85688231f8120c671a81891cb920be7d981891e951fd67c8818920591ee630c8640807300e484980391fe61efc3dc808d0452411419c87f4905b1cec3b547f59e52062c1a590228f7300e474490931fe6054c7c081590fe91d363b382e087db0ce482b403987da00e43df823120190d861a286ca86831a1429a860e80730fb43df8231045202344168039215a3ce41a587b8807302343df83ed045208c4416829503b60c4c126874b23720ab401c835f068204f41b0434186823b8201cc7bf052a076c189824d0e9a4a1c04683ed045208c441680390fbf0d2c3ef482d8672417a40dc1931de50fb6046881b01c2036c07283ed1c9d206e3df808d10364024727833f1de620ac7e9882d03263d6a19fc82b1fa60a540ed921104ba09243a591b9105e0cfc7d7482f80c60bac0908f5b105b054c801482b8696400a40dc7bf011a206c0c688249053141c374482581160a540ed818b06be39748168313049a1d2c8dc82ad02763eca0c6c08b052a076c0c782e71d420634189824d0e9a4a1c01c42e785ce0a540ed8313049a1d34943834b00723e2a40dc08d0f7e0a540ed807f00c6206c4158829104a3a847108313010609343a591dd237249b4156841b1c7e01a406381bf1d5e109c3118eb2904b0a540ed827d104920ae40d87bf052a076c03f806310563a8471083130356020c126874b23ba46e493682ad083638fc0eec06903b920ae3df829503b620ac79c8313049a1d2c8dc82ad02823b82415c29503b601fc031921104ba09248ee808300ce05040e580c7083649b40d581a91f89206e3df829503b6023440d882b1d4239741898189049a38d43a591b9055a38fc09e8e9c90570a540ed882b104b209479c482b856a4842414c1ab034240b2412c35f062604ec1268ee10e96208e8dc82ac90370234159834b1e66484474e48138c4a1b2a408c5670b092036062844a8f7f1efc7f68f1f011a062c406901c80730d2c36f813900711efe04687bf1cfe0ce481b8237211520361a590788f7f3fb43df901d101a41e2407c359075920360a981891ef5202e1628316901346a41414807805e0832402c1e704191ffe8fa86e3a2321b8a3fcc42b08951fd60c490228fe7037404c47f1a3de209a3f5c365073d1fa601783a08eef1ddc8fa47e183123e023efcf33031e3e2a3ecc1e7041d1f5e3738762850706a407891f484ff0a0c363827e8fab44542c247d38f8a139a1b5c36507450da61b583690cb91f3634285350c811f0e17887c18ede1d8a3dfc15920f11ee60c5902c8f5f039c22547ad80a20eca3d3c04f07650c16346830685fb0bf4327830481eb01ac07a46db8d4a1b6a372c4510dc9128625084a28f4b0a6c47947a3883e47223d0c6a523c11e6635290e28f27199c8884121834604820efc06d03bd0d0e03d83428f231aac8a5478d8d5648923c5c055040d1e26352915280e7017c03945ef8d4e17ba2f5c6a70bd517b635385ec8bd31a9c2f445e78d4e179a275c6a909d5139e35484e68b0719842c145858cc21612124c07f049105de03e8176876301941d843af80ca0eba1fdc08107f50eb603283ac876b01941da421780c6085a092c0610249047e030811e87f302041fc42e18cca0b8216fc66505bd0b8e33282e288e3198c238446f8cc611ba236c66308d90b7633282dc849b01fc12646958cbe1a5236bc6a50dad0c5e355831689db1aa427644e98d5213a2222c6a908890c6e355831a86331aac18c46998cbe1a62235c66308d51b6635286d88b0f19842c3457f8cc215fa2c0c6610b010d8e33383628f0b206c407478390361fca3c0c81b0f411dce40d87728edb206c3f446ed90561bb23aac82b0ea91cb6415872c8ec3204c3df475f904647023aec8230f451d6e3c687808eaf1e343b647498f1a1d6a3a2c78d0e891cd63c687348e831f843ef473f8fc21f3239ec7e10f711cee3f087ae8e671f84399473790161ffa392c80b0fe91c7e40587ac8e3b202c3f546e7906e1b9a38cc8370ff11c5641b87f08e271e2c3ec47118f161f0a387c78b0f251c3640387d48e17201c3e046f5900e1cea370c8250dc11bce41287908d6f20cc35b46f190621ada376c8290d6d1bae41786b68dd320b435b463d902218f2373c80d0c79004e37880128dc71bac00946e18dce004a36fc31303560a5c19e46dd81e201848d046d380d63362368c665246d1b3e35691648d47021c89b469f810e44d204ec083013916463348590843b01ac10e44038112100a203c089080d08960358224844301ac110421f80d6087a111c06b0445096e043825a84a7021c1294255810e095212cc08704b11a7635686e28d2f1ab436f43238d620c8a320c6ad0db9183e35686e088fb19ac23e44fd8d5e13f227fc6af09fd1406357850089f7) (ReplayFast.packedGroup 6 0x17ec1ca8bd68e1334fc24381730e12042469d4709827604e409e8709090d35062fb88d09a7f121c2868173027a04e424382cb247204ec084865f0d560cbc3849113010a020c77688430122220a384c0851a1a1c2472483d5200d34ee32f86ab10ea143469cc2c5222534de01280170cd6046a69ac52509d134ce04480851a63117428047098112020c04380851f9a400c7768ff11c9210340668267068700d4039870906851f0633982cb05be1f041794d2d927e12bc4af4d2b92a612bc4be4d1b917212bc45f4d0d810e02148029095062642ba243c8af0112021468d8d2311fa19cc68684ab090e122c26384c10a0623a446f88e50a26113c8a488170f6a11b4089887886ab0cbc15d835498e731cc3744d29934211aa693c083010a341a686cd1b1a4623f44578d270ce6020c0428d2903a604e44748d070a263432694c879002e009c1a7832f1096081c0fc90129a4f020c00b8027010a070c1a7832f10f2212c10381f91e16062c7ef4d238cfe183268dcd1b061a23f268dc8af0ce621e4161813d028e050c05b8027010a08746918d271a36063c7218fc904623f5a68dce2905be346c7af4d278106385c77d82311e09348e43c80831a4606240c582df1c26346c7614d2390f2020c0428d2303263b9c70a82311ded348e0428d219c4e0b7c7a88d1b8eae08c468cc8210d29345e7ac81931ddd344e0c4818b1d9534460c78f029a1b197c25984af11b2237c4818c7d11ca0e5446d86a911d6174c2fc8c649a173ff4798818f1f113426798818b2051341e7c69005031e3cd2682c2a703d2087a681d1f12322047a680c2a319f133fe33291590dda09ac1714cfd8bee090c41391ef062d33ee0f781f10cb933e60f0821e99ef08e483f4cf1853606cc8eb4ced8cea1b62072c0e50372031a675c6890ae616ea41ac8351029339e874869499c301a46704ce38ad216123efc7df0759338603684a699b3138c1fc43fb8bc60fea66bc7410de1334e2008ed099a303b40788ebc8dc31b8437f4ccf80c24662665c059006133260ec8265244d331e2b9868b0cb920c628c8091083220c40cd4cc58bd208fc1904cc38976130c1cf4cbf85a20c8265ec33508b643848a64cbb81320a1265cc1d3069d32de2b38580907b1d0441e4cb38ba61a4a657c51f0d95326e28f847a934f03e40bf41959936065426689a6994f115c23d4ca58e6a066a650c76d0ff932762ff86ca874f1994375439d873a00741d34c9b832a1e4c4d34c8785861d5c16e49ad8d4a268639e86f0931b149428385509207147422b847c832b268440b8903135a48540ca85d3131926860ca898d0ff6268456cc5f311e525e63da87e70afe18dc235493188aa12ec23e4195832a24c248bc4570901065628c81951032240c4d6865f0d4a321c3744195832a245c48189ad0cde2b644bc84b32291325e2fb85eb904e1c642f54c9382622dbe34684a892971a341804195920626b43378b6f15b225e40ca8903135a19bc8a484af129632461ca8c7d88aa11fa638c39509052b662218903135a19bc48b8ad922912c4e37587370bd92b660ca84ab0962252c28f896788aa11f23a9c7190ea506560ca851912610656084807d00f606540cd48ed8ef644f492147a98cd61b2a0cac19512ce042403e80810e5e1ea439548998d1a219609883008f531f1489e84ed0c7622620cac1950212240c4d6865f0d4a1bc43998c7c832b17c40ca89790a361abc56c898d0cd21b2c084807d00f6066c39591ef11da2c4c43241958212065440b872d18f9065648189ad032a252c2578c6e8e631ccc37844138e321ea20cac455021201f4040807b032a066c39787310e56206438f87c518e212ac2a684eb082532361bc847a8fc71a3409884c109450656084807d00f61f8c0ca4c89a26245223f1c903135a020403d87310e6a1c7c3f18555221a12ac209c9670a3a11ec49883790825321e2fa89a099070e548974c7f85820b7a63ec07d00f6066a63dc52509d531d639e881f229131ce3db846c98e3240c4d68c6f8cde4522636c81908da18b48a4489985be2262635c5710ade00c2634c1c30aa9319e22b84fa98c7117427e48ed80fa01fc19688ec98bf0ad48e54c31865a1b2a419c50910652de630d80c69207240c1a0897896eb12ec2b14b6f895645225aec11303352d5e342860e969b1cdc3754903920626842fa8930962717dc4d04ad98be62682481c513120626843538685010201fc41387190bd62b5e302869695a31adc31491489463209c16291ef063527d634289b78a7a183a4b2c8cf0d25240e332889891db23b444c88ff858a0c6a479c08100fe20da478c1fb04e1238640c87fc919b233c8a448ab885a112406348378ad217b2419c44f09d920c638f8730905f020c06c80c690570064103482580a60262411c1b901ce05d23d1c0610f46446c08f47f58cd2083219ed24b04f20cf23f0c03b078e0ebc3efc0a300e51efe22e84fa8dbf06ec07f817e8c4313d430445778d0a1a5a1b7c45d0a3614bc27d434981f206d40bf43118c421b2a156c1e70f1509362bb865c831b0bac36f408d86e20dbc32e4039811a00e40c6824d1d120344811834b212509360c6824d055a054c84942ada0461f847f9424d8622063601c808d031a0344126882b1fa5093601c818d0196034405087bf011a0d2478087df1e72)) (q (ReplayFast.packedGroup 6 0x9c1038d3f02e634dc6c68d9f86261b826abcf0d04c2412a496c92d068a121c6cf8d571b1b097400b8027040e0d1405b821d1a76054c3c888bb1b1a22326cfc25d002e009c1038da102e6220c69f4d9d83f207ec44a488383f2220a496c48704ba365400b802719aa24b46cf84db1aaa090c2ff820b1326367449a4da38ad216026cfc4871b2a33544968d579aaa090c6ab4d998112021429884fe9aaf0224042896b09fe14c468d86e09aab021c6aa8d570316063c7b04d579aaa020c0438ec503123bf269bc083010e3c240c5901099ab022400b8087004e021436586451a6e1fd42808cd5111a25ac0fc82431aad3356041808502e632c466a81931a2936560448032925b34ec3c88153004e09743c580b7043a020c042892d117605cc45b80911b323b92496cd3b0f22054c013825d0f1624b46cf8d949b43020c043808502e6024469f8eeb04be3ba26cfc6b91a6e204a6cec083010a34b46bfc09103f63b92496cd3b0f22022404385ff125a258c6bf89929b333b9c1148e149b2b021c0fd8d3f1a5a090c81f8e65045a40ba636c50f0cbe12bc37886e90e7a31b26c8c5f71269363e1f985e69b1b021c0fc8d3f1b160c4c81a8e6b045a412a6c5d0431f6a0bac8174d89889e11b26c3c4bf0f251e4604480850a3a1e42686c36f117533f633f84c50d35184624388fd11ae18440b9896f1a1a14744ac88a705960224042811305be1d8c86f8d2708ba2704281833519f9343647e84870c2205cc6864d7f84860fcc84c8fbd05d641a26bdc569048635e61f985ec9aeb11b46b8c2df0f771d5c3dd4d659dd209a47f74d3f8106021c0428ee51fb609847ee479188ae1402308cd3f0c22229c0fc87909a7f184446b80b7004e021469f821d1a3a353e0fc88a69a7f0974699c017004e081a308c8d7016e005c013886f065e184419a89c1043a229c699820d0c0634fc6b84d338106021c04282870c0626640ff8d1d9fb20bac7d34d0985d638f41148fa698eb12441758f471f4a064c76d4611865e020c04388a70f2207d40ff82870c062662243c4870c22020c0428c751ffa04e46844d0d9a6625ba67ec5230f1118460a1813d0dc1124604180851f923d440c98ee6890f18442438cfd09161334248860f1a1933f624386111a9e33f40b9879311ae0cd44e086851aca1a5a3f8c6ab010e021418d8d1d0fe135c61978083002e021c01391211adf1fd41434d658c0a235c16580b70106021c01386cf044a26a44da856b1aca35a4437832f1adb18041424d698bee090c18d85e90efb1cdc3be4d65810e021415d8d65042a3f926b2c86f1ab3090c4da4d4f8112021422e8d270a06122c3c98d0d91ae0cd44e04cfd92de1c2626687928c23353c243861119fa14143648d0b0e1235646868d69066a21c46b28087010a3fc40a18d549a1b022404281731a1935a632f86ab108e350435b875b063635961218d1a9abb1b2412b814306a13566342869724be050c311834c909f216c259884e9aab020c04380851dd23f2c0c98f529aa31cdc2f44d4f9a7e184268dc8d1066a26ea686cd4f1a36343422e848b0a05353e4b983351175346e044836f0a3a346c19a8989095e25726a4c56d0cb9351e00b8027041935165a685e89a7f1b243628083010e498267eccfd0c2134b60b9896a9a4f0224042845d0a7a140a690c6ab0dd9345e044885706de216a689c8430bee228267eccfd1a171b2491c4cfd8dc2050c63ac083010a342a420c6ab19f91b860418085108231d2308c4870c2204fc0a586e1028a3552384c2cb058a21d2370c6110922122c2558d33090e047445d82cb0f820cd430789728c23121c38486110dc11f063398d4e8dc334cc45d89670f820cd44b9834112be34b468686e11a7d3436041808706263cac0c78f828f83020c3e0884103a634b47c9818f1e7521066898f65031e3bfa3e0c083010a402c7ac8eef1a5a064c0e98fce8c231c244b384870c22074c2b18d0d0a461f040b988411a7d1bde37b883a9083020c04281731082257419a8c759a2e3f3a420c1730a1a113c25884e90f9e1d6c3c68443123d1f0645c81731a7e12c422188b28c231c244b384870106021430881430f82346c68347c192ce050c6a88673059605cc08e8d470dc302140a0814312ce02240418079066a0cc41998d27095e12cc420895d0d0a183c24c8e4920063bb47ab9001006e032c039841d230d18463848967090e184468d81731a7d18464b3811d016e020c01380851aaa051c10e81731a7e1b844a0888f0962044c75e8e270f823d3401a80cb00e60ccc30846e182e634fc04286730596259c08e8d49066a31d4420888912ba1a14307849909661b846904d198eae3462370c089010601e40438085021e042c6a28ee31de63b9c70a8ee91de2071c3704d45811201e4043808503263f2c7e98e431f923f4406586e180e6076c1ae86e09a7f020c0428d3f1eb931d62578c751a8935560b98083010a3f3477681931ead35460428941111e05cc0898f569a9f0bcc8a48d4b8df220826a4c673059605cc6a3c3190dee1dea6a2c5070106021422784af08da34fe7ea81931de934ee01280170235343629a85628e13009409e81091a66197c24386ab023a005c91c870911760b2c19788570236223422a847b0f820cd468682df12e61d5c1a0895f0a2612cc35b890f0bfa) (q (ReplayFast.packedGroup 6 0xcd40b9895d1b3224fa27fc2430bee0b2c04180870a2e1fc427f8f250316074c81044ff859617dc12185170fe205cc32f8841066a2624693895e84df023c4be8953092200e412b80890106021428b89350bfa02447768d2d1b3213fc4dd8d1b04dd095e01c8491011e184428d86e10596197c12185f70a0a1aac35b87f10e92095c6d046e18922023c01c86110a3624d469686e08c2300e449380910106021c0428f2511063bb2199c73d08d5023e248865f0d5600e42438087010a144c308808f1a8222e435b87910e6a22ec0b9833309823fd43d0c24311a10cce28984ab116e02440cd819902120cc60e18162811f124401c8487011d09be29187a084af095c04882af04dd023e33985130a96197c3558089010601e404380850f521bc43768741102e452442382cb0a26090c4208ff11f763c9484983330662023c0c5919b083e154a423c083010a34ac3c88d2d10ea3bb23d4c5fd1b21184628984910cbe1aac01c84af0c221ea43399149102e1bb42fb85fb13251ea625785130cbe020c0428d41118a1bb4636881702121a6468385d1099622ca308c513095e184439e84670d56020c01280170f52044c08d846d0c5a45247648cff102d1ea625785130cbe1aac3d480870cbe1aac6a088d10d6e090c3a490970b9a23242ff856d0b2207d41388091116d1ea622d88171a261bb2308c65f0d56207c378845b1a81124601c8847092218423bbc4cb0945184642a85170ce61aac0418025002e0214308885b1086046c08981d31ec63d5c0c58ec88dc302240418029002e0214776900308163ffc221839e8c23197c2579149102e213c3764491807202dc013879110ae08744238487010a05cc7d48fe905d63ff212fc777039100e66ca8487061a184412f8d571a6e211c16580b7002e009c042821d007212443d48347040e210c370810902a634ec16f87910ec6215c8f78173063234746848fe7046639123d4c2cb0d56022400b8027010a1ea4427887110aa19ac3c886cb10ae05cc2ff885310d6082c1f98fed1fc6089c7fd487190b6145c68b81730d56197c35b875b0f1a0d04438484f881a214a3d4c6730a26213c2f887a910aa12bc6d3484f8a9619cc32f86ed1b4a205c08491490d2a12ac257884f0ba62154638886089230b2c33986ab0cbe1b14282849110aa1e4442b885302e6103437686b7102e1d6c34a878d0b9a21c4313861310cd124600b8027010a119c69d8da7095e216c0e98d17040e210c0b9811309223d541138f4e9b4f210c0898d3f85be1d5c4109148807302dc013821d1a6e211c1a580391b4d10362fa886a807302240418087010a1b8469d879110ae214c0b985f51a7e103401c4da79a6e02dc1a58027043a211c16586ab0dc2042469d879110ae14346d2c65f0dd244f416f88429b3f1464286892298eb020c00b8087004e083414346e19aaa1b841898c749b1b020c043828504fe180c6a34d8b899e11ea6bfc67321d535b62c08d658e3a1da26abc25f109634de1978083010e0aec6b6455985860b7a12fc30d0c22365424380b7004e097c457821d0f32197c2ac8cdb91d2144c66d88170dda23de35388f699b719cc22d90db0d2a12ac25788d90b9a237c477845511cb1a2407947998bee23da2acc0890f3234ec46f8d570ab20dbc472455999b6097400b80271a6e1b2c46d8091040e21e40fc8089010602147728f111d82138c0c48f130ab23be266dc017004e19a43fa88791b3a044c66d4d5784ba005c0138347040e21e437081f902263d241758f6a8f3309740418017004e19ac3c8851f11ca34dc3658345040e21e40fc87991aae236c0488edd05d63c1a69bc25d0112020c00b80270bfe23dc475820b11b607ec66ac09107e63c42498c51f126121d6048893484bf097c013825d002e081c43a80b7004e0874043902f19aa40fc117904699ab02140438fdb069634da43ac0b7004e0874041808710ea359466a8e771e3208cc832834b0316405a66ac083010e08a466a8e1b0696062c72b4d6582b2054c6aa4875810e02147f2822b1fed1e660438d8a84d3197c19a879884bf09a4243830d0c2202dc013821d0486097c1a588749a7f3b6c77382eb1ddd21d628286ab0cbe234443a8c75021224d42fe8091194b329435b4c758106021463a86e09107090c43ac5050d56197c4688d2d0ce6147428d8d2b126a17f4466425f84ba020c00b802710ea0c4c12f82071aad21d612e8017004e35fa134c487061a184412e8d95002e009c134834b02b221d46b28d9f1a7e1fd44414d65816e009c10e8087010a3f947f7822d1c8d21d60e9887499ab08a41138e8684bf099412f8f2c91070d1c3658017004e17fc1054875816e009c10e88751b1a220a43ac6ab0cbe22fc6a088750a2607e4496c7670da1220e12e8017004e081c04180871b16220c0488f191dbe0bac7934269890e0c34308825d1b2a005c013892d040e35941348d8d19aa17fc6ce8d369b1b090c6c681f9114136860b989229b1b234469686730f2234ac8a488a11a3f205c8ac86d084d3359413482431a3d35fe6cf82071a7d347e12e8083002e009c0428cd50bfe24d41058d7f132509a66b2825d0106021c0428d1f1dd234cc7ed826910263fba6b2c083010e02141a28da11b1a35946cfc083010a099412f8eea9b1b05cc6c68d9f1aa936861a2825d002e) (ReplayFast.packedGroup 6 0xf341e590ce801f13146f88e09001e02f442283c1078e0f2c431827b079a00448678ddd0d9601ac010814f20c208a484648639c22155c86648459c12003c05e83cb079a01ac846822d215120d62fd820105c60c766b2858684f738546f540bd9c12003c036806b017a421411890d4829f09ec3c540bd801e37a400783d507a237c42628e09017a155c00883c1015a01b400a90cb1bee0c246ee86cb01323cfc861806900da3f1c035908705d622d41168229214e024482e827b108902f61e0806d21a642dc1e890c91c22053c2b1405d906a4852007cdf11c12338403480670aba059c6f884c51c1233842ae8e29078202ec036806b00ce007c05e800f07920f3c64c8e7d1cb63a8c7218ddd1c3e441402e86230b7a3ab42cf892f0122062c4318e4d065a05fa02ec06700da01ac73e822f1c35003e00780671c863892007c06b00ce3a0c05e806d00ce0c74755807b0aba01a4033805d1c8239840d180cd1bc6188c75c829d084a16940074de380ce157473080cd0176007c74a852f0302100471a431d80da019c129ceab07863a9a007cccf1c06003c1da40bd80da019c75480bd1d4a0f1475a40bd80ce0f047218e23004600541d08eb51c52155c722855d00ce397c05d80bd065a269c72340bd80ce38a42ab8e450d8e157472f8c9f1c4e01ac0338e8100da3aa42d080bd0042378c1308e8b04a60c74723c18b1ca1378e6f188629c8b019c64f806d1d520f043658eb51bba0f147524e43815a005404c4e3f88aa326a70dc06d00ce386a71cc67b0d3538d6035806900ce0f247208e831cc23ac4729828f0346020420e919a9c5301b403491669c4f01b40338e0f220a0d1470dce951d1e0f247494e179a32156270ac023002a19ac33483a29c23008c00a8479073d383e05f8067004637e4272c5e509c936262848d889c1337c426284bb1bc9381e74f83c51d31380631782de9af7205c8ac8558898b3804262806700da38cc7ce8f9f07aa3e6c2ad8d7b12fe172c70744c5878202fc05684c5079a0f2c7d08fa30ab6112a262c0671c1235ec2628e370786381c7184e0980ce01ac7168e391c0238244bf8e3b0b42383e2e889771c1b378c4ba4e0980d2019c2ae84c702c1381e1e08023002a24c41cf4e038f36475488c91d7000e47d2700c54b1be137fe2b485f30b0137ee2b685909beb195c32584a49b2b36547414df38ace15fa6f8c3c11ae917068ac82e28b7b170432585bc9bdb37b41e983c7217137b685983cd216937a6036806b20ee08c485c4de5803e005408d4c9d8cd232726f1c6891a55377e33786d69bbb008c00a85ff074136463418d909bb702fc01184029bb30d741fc4dd78d0a36926e7c8171b97456416e4dc983fe1b426e3c2010bf6161a6e1c5ff0b1d36fe01d807307161bcc37f43f18bf60fc26ddc11312151b6e28386da9b731bf43ca83ac9b671a04185860c9b5f08346d6c6030d951f861ac87e09b5701b403484a48faf1f5c16e4da9844e08a47494da79aca0b726ccc0bf017601b40348d990a913696036806908aa12926d0c8bd042a25da6ccc45d0949048e09182169b2b089c74a4d9180da01ac30985c09af70d8c6bac0bf015a112a6b7c22f1ccd356672a822f1cb1355e11882392031353e19583509a833e1c71782311ee934ee3dd92429a5b08b411490489a5701b40358d238ada16fa68ec06b00d20bf268dc6c31add345e346808c9a27096c12a82d11a1b0cb41914d0986b20f0c1d64d07a04e08b480f4cff8d0e1a5a27ac4f522d1336e0f5821c99af0a5410b4cbf835e047a638c0d700ed31b621a8375080526ee37587370bcd1f2e39b87ca93071c643b1495d865632fa49ac06b043e009c063492d902e1f9c2bf48db8ad215ac5f348d78d620cac36548d18c261a0c32048c98ce21a4a462c455116f1a3432e48b38ad215fa457c62d0c5e35d2441c6870c1d21d6337869290e315b42c7486b8e761fb2429c5fd01221bac38f841890971a3424f484787220e64018484189a6240a029c053013920fe332892c906739ec83a83c720ed1fc610a907e8f4315b43ccc3b90b7d124669b808e848319f430641218dd244f416e408f811e048447e865f115e212c3cc848719b6023c09088fd0072212c04188db01223cdc2eb844311b1043632f84b30a262332047c03904820434047803910de24ec0488d590106021c792424184820b2c04781210922260c4da879112de141c43785f704861e444b781730fe11b3e34186ce89ff0b2c19a88408923023c090886f136a1ea449d898312b213fc12186ab09221846048827089ff023c6a7886e8923143c33190e687e307ec2c3426f8bea35ea133c5670cc243c212bc0270439090604788d7024300e4691411199ae1542086c4c50d41023e01c8487011212440478257117e099c68688b90a2e350441f865f0d56020c03c8087010a05cc35b88270e6a1f1441988b701220fc47748edb033606641208111021a1b8c09042678f2222ec0b98087010a1e847f84257890e00e4248808f0ce6095c3c8826712be1ea43c8888d1b3e197c35586b70dda1d5c40b92432292042425581d302c5099e32f80b70106021c01380850a1a05cc16586ab1fe23bb47d482670d6e1d6c18c82eb043a3fa212bc491011e00e412b865f04de13fc4a086110dc314644904611848617dc16588410fe2)))) (q (q (ReplayFast.packedGroup 6 0x1cf435b863308dd3eee2fc892c9f732a3455d8f2b15713bc635b86f10eae1cf47784ea39d4611ba7dacbf5095e2f827d9cbeb095e2f727d7c1131e913ea633288cc9e5717d479549a1934211c27a4c8af1e913e9e35882d1198d3e8e7d185ea88630db421884029f4b2c4c7d1c5f51dbe2a325a6cb4d0c1d3e8630289ba9f3f174c7cec6a70ad217cc7cdd1150b01373e1618dce93771a9c2b485f313753e662b68f958d121972618c6b118613e4e09c84a69f231ab4342865c9f1732846714c8d895632327c4c65f0cc22af27c3c3490ac5246e007891a91ff05cc47f4f859e260a227c1c0e300ed3e0608482de9ef70b0c1704f67987a12ac344849f0cae38c241bc5f3106d3d960988e769ec719cc34a4f618d12127a2e1c6890b853d7e33f849e9a731aac3328d389eb31cf43f64f578f9613b2780c37506ce163a0f8c1f103c6164276dc2a11db520ee780883a9eab11840184f53895e12c45d74f518cae192c24f4f4f86023d360dd8f4b81fe06027a4d1491e8f205c8ac87b51d4d3bce3528ef29e77205c34a48f38cde23cc3fe4e018dda1ba440b913d1c021a5279cc56d1e613b8e771846c9e6b26842374f339b6608742de44c98cfe132424f4f318cfa16e2796d13d05c53cae2b58b128b83170440b4f2980620b64793c4610cb93bc6793863b1de13c9e089846e9e4b11840834f1f988e149461b4f198956127a01fc5d3007d3c4e00e820c9e23183c31f86ca9e1b12bc2384f098cce1b2a782cc5f051117be2b586070bdd35ee6bd845a9e0708142ca4f019032485277fc6b716261d5c31c82de9dfb1e143fe4efb8cbe198c5504ef9836a031a779c6ed102e4852778c11305bd2c4e3538b129ddf1a943768eed902e21d243dc00f10f5238647088c89dd712b42578bb89dd3205c3494ee782260b8a771c7bb05c5242e007890a9dc32a6c54f8edf8cc23a8276ec6651d41397e2558e5e9db70aa43134eb383d20a9c12d4eaf8cf6183a756c0f902353aae0f1820c91970cd43c688cb0db13a8635385f31d413a9e2368ea38c760b7a518c6ab14613a862b48b12994b198c0898ca49d3b1a9433788cc9d33233c34c4a658cde19cc5324ddd8d561a9c53745eb8d4e17aa6abc4ad095e2a0a68dc6a50d4e2b22429c51910a532f633b8cbc925b17144964d078d7e346a678cd571a0d1fc62e687f080c7018c67848318bfa20c23d1c1b10f4502f62f98ddc8023004405e48c58cd6231263dc50718f53a56283910c9b17147c6c54e33837a38ca749c1bd1c45375e4988dd699c717cc6714e8386560c8a638c6af0d620614016918b01861024019427d837a09f2206c5fd081923de35588f690fb011c6384621837a18823acce891d22025a3a9ce830ea601ec04086010bfe21f43ac82091e211d662ff86010eb11d4e3a98e8300f601fc43e86010bfe08243ac8f089d23006c00e888b84aa0314201475390fa180434f87531d220314154840306da222a748c69f04aa00bc20184350862222e35385f1010201fc2de8195111615ac2f64e8381ba180404d491989fa196c891475983fe07e442f47538ea61b142f8808100f601fc74185ff1322080413887590e76105c1bc83850702254448c8e8f897a0752745c07d00fe23fa744c0b10166095401784029d0f10ec15480c69cdf3a1c737822d20993a1e11382291d213a0e30088689cfb1a943754b4d8c9e0c82499c20104e123ce40c8694913f078410e488b8cca2d32443c6eb0e3e10523a9c5ff125618042f8807b00fe2144100893304e21d4c479488185a20bfa43ec6c50be201f4040807b0bfe227c440889311e6200439d873f1cfa105c1bc8381070a21f44438e87111613b42268e829d0f1b142f8889f0bfe224c47988010e76020403d88811cfa105c1c0887d070a221c1bc84571d0712f423d4e7d8a32220273bc4cb094d39ae15182228fbf00ac00c820c8003473c000800b0fbd399e0f0822087630d641d84e6581ba026a66bc1db19ad397e342845d0a7a127a72ec055023537761c28ce29a2337746888fd49cb7147c23e4e5994fa044c5ca4e579cc238940c98e3a89eb1a3424c830284fb041427a40d781ae09f272aca39070a288a727c1e30415392622b84fc9c8f06f44d34e458a1a457a721c65d06d239062ba80309c6b19bc8ba86d68d3f07a434f4e33886613dc2a44e318d1216e2714c2a3043d15fe2fc857e925b19c42b3892d0d2911ae284844f08d5389e08489309c4713dc0c04e1b8c8a18fc2544e1583263872708c2070b2938260d1825e801f003c1e084c71ae9381e0c98f229c07064c78d4ddd8326062477a4dd780d201b425380bf0176240c6eb8548801f003c6ee810900d2019c0b04ddd878202fc0568ddd089537c60d18ded81da47d26f4c1b123e9379e2008903073d37762ae8ce099870f4c6f3486381a20722007c06d00ce003c4318cc31bd237740338ded02ae38c26f6c067078a055c71d4de99986218c03680671c0e3a6a6eec1571c65330e6ee83d31986218c007806d1bda01b40ab8f9e9bc71a242544ddd80da218c66190b3001e055c7ca4cc390c601b46f6800f10c60f1c1e681571f31218e00783c10046005405f80ad1986112a422c75705c5003e007852319c1131634a827ba2b60b7a0a7c3c9079e3a8a05ec0bd218e0f5486540bd87a20f4c86a4011878e) (q (ReplayFast.packedGroup 6 0x2cc43028a1b1e6238461ba8fce99cb198c3538ce90de21cec35b875702260fac2ac8ce50d9213cc89182d11c223b8419e8af69c2333a43318e1099cb33a41f58ce50cc61a9c35b87570de21cec1f58f190cde33bc0488edd9dba3292677c6630d6e1d5c0898cef1f520b8c25882011fa93c66089833d1dff2fb4770c20105c533be0898b2905c608045ee4ce599de3392708c9e7135a277a677c66f0d4e198c67486ed102e1bc439e86b70eae044c6778e111cab198c378873d0d6e1d5c7d482df096218ec2378443070a2822708ca19242a0b8c16f857b1f9133be6748cef1652285a677c6630d4e1bc439e86b70eae044c59482df1caa3f22674c5f3200533963318a47144217cc4d6441584c6105464bcfcf190f00bc00e8e1098c319a446b4b318ad6181c2f348378bee17d44e4441583e220dc20a49ad870a1a9c7e24415882a098c3588fdb0d4e198c1f586f10e760cac7848abd1526275c1c2888b8122105a20ac1f1082a20de36484f306491056218826307d6235c20a86430c7e3f6c3ac8663152a3d844dd86050b7110567ed86a70cc610523acc3850ad21a9c33186e90eda174c2bf44158de22a344e8873b067b024420a41f184c60fac11f888b03e20cf428284f10eb21ad428c8fd91fda284c5438bcb17a215a441b82010ffa1db42c085d11fcd1d6628b833c89e3199c46b433d867a098c44581f1047e26b433287590cca1a7c11f843107d613c2308c2010c2126b61f58263047e222c0f8833d1dc11d665148c1d179e303c2f582011ff513c63538edf179628947958c97181a18142de446d990e1ada19ec263111607c4748823f02360cf423687590bd6044c195866308621ac41f58ffd20163c2427884f319ba2c7c1c28fbd135a1a94378873d1e3211c24d6ca51135a2cc258fca1d17ee2bec10086a505861d323acc23f07d61d624d6c2011ef51d6635381130cc63a848018efe88db0fac68d8ff50cc610c41f58fa31f4a3a8430285651f723cc455e433d8d3e08fc21883eb1ffe11b42f581130cc61d6434f843107d6402c19e851b09e631841c28fbd0ab2337458f8b31135a3c3266ec32b05a20c8a630c68f1f6a3d2219ec30f11ae19146308ce919ba33bc65484fd0d6e0194211807b02d61cd43ab819719ca15640d380cd05360cf2805c5eb148631545f486a51ecf024444345eb8bd617ec2fc8a1c8bd7290c2fe8be888db044c11f86a70cc63a8480186f1162617ac39e86370ad6181423684ab095e3d9c28d900983a6158a801c5f70bea28627ffcd1b1fea198c7d18fa51d4218142b285c31f713b6e76d82549ffb293c62e8bf518a608042fe8ffb8d4a02447fbd0e704e13fd63318ff4911700ac016888a9feb275455d8a910bfa0e14788c0910de21cec20b41f19d2207c40178e1186ea0d9c70841f1880607c488b4b29895e3eba131c2630a0a0cb43588f1116513fce28b8fd98a2614645e44b29865a2ca47ec4ff180a20262594c26307d608fc358832d0a0a3c2428b8fed16523fbe28c8bd09fdb14645e74b298d620cb42828f090a2614645e48bd3165219a45e588370ffa206489292149fcf110c5c04fe58fda1fbc3ab873d1f920b8272fce5f1e913f8e302869c9fbb12bc7a448c98b8a23227edc5f50be62a32131c32d04c63f6615d8fd785020a1402887f29f9b11b41bc863b05c207d42cb4ef1870a3bc27e4c63b08dd3f1e2fa85f317b93ece2fa85f317d53e162bf90e910e93bb64bc8eec9ec32a345478f338c0e26ea753c5a309563a9a796d15b0d253b760b58c6284c7098c689c4291e02100a594c51b18611326232817d09f9098e128824f065a1ac415d8fc104c613222f7c1ff196d13261f585ef09920cb47e08f330cca0aec5948c1d18362f3c352866f0bf23f1c35b86ed0eae205c7eb8b0905861a542bd82dc9653199411f83eb1d4117be1968fc10576094412786b10bde098e78484f31a26098c7e445ef89920cb4127825105763f0479983eb086208fc76e8f2d0bf20e1433281131fae3ef42f78c5d165e1a9416186f105c21cec7e645ef8cca0e142fc81131f7a156459886a5125a1bc4594873d08e217bc2374f2d97ee2fd4089866f1e5a2bec16182df0eae20848a484b11f6a110c5c54f2d9a260d440b581c3032e1cbc0ff8f2c8bdf11342558f6089930cb47e08f33057610c435885ef181e31545f481131fae2c8c33b8f8518a63c2427885590ed61cf42648f198cfe3c62264c47106fe13245db4f85822615643ab8821229212c42578bb7088630fa2f7c32d1f823ccc33282bb047e0fac2f78bcb0bea49342f545ef865a3f0479982bb04a2093c35883eb1f663c242798d1304c63e145f68be7022617ba131c43104c53ece1968fc11e660aec1288f851f653f5e1968fd09f0b17d4353866505760fac378873b08521054201808b1f093ece5f58bed0cde044c7e88af705860b7c3ab8821229212c47d98fd588862e1a7e8c309069917be11f85ef0ffa200c89e873506a2070c0cb855902d6344c57b4fc18d623c4430784f31d07193c7414f33847e0fac68d8fc084c719f41318f329f9f10a42014fcd882e07d404582889f97171434a4263886a31b410e82629f93189c21482469f833b843318fc11dbe2a441c28fc78bf23f16378873b08213f0633182bb157649347d14fbf870a24b27dec76b0eae) (ReplayFast.packedGroup 6 0x3a844dd8f33047e1814798865906412a3e353866518262f2c6088519104e1c64598901918191eae340826303e21a9c33285ff0c0217c41f58a8f1f821eac1f58bd30cde3182672c7fd0eda32da630c2010ad243ac2e88b811faa110c7ec4a8f8be218042ff87ab0d4e19945168a130a321bb43d8c8171f711eae1f58bcb144a14647ea468183e2180413189cb1a362a1c28c80910bfe2a6c3308a870be2221a131c1f1086217fc30086c50be20fac34088d11d5e098c3d58e5f17ea314c3d88a4e867b376c30086c701121a745a684350c363a2406342638a2e1a9c0f886811106198c2ff86010be20fac13181130dd244f419e8cef143b3b847d044f185862bf219ec1130a2e220c3318fb51fc626ea131c5170d4e234433185ff0c0217c413186ed102e0cf467284f1151d0cf628b8663067a3182131c51711a2198c2ff86010be2098c4eb867b0c82181480642638c0217fc46885f104c51a060f8843107d61a042ff86010d8a17c450e47b18a2e1ec250ec5170cc639547488113143a08047538f0917ed3a9e08985171ef5287628b8a1c9d23145c68d8ff49cab145c5f48c551576290c04886a51db935c66b884708eb31b1426c90088d031d6434081f10be233be04885150d4e198c443c3eb110d1d663ac868103e217fc2f88e5519de080408985170d4e198c4224cef8226145c353866307d61bac37886e90e6e1cf489e8b311e3219bc6774e558bfe180408985170cc63bfa340ce551d2207c434087589d2307c430087591d22376c36286bf0be2044c28b86a70cc61324374913d09f215644ef4e5583e218043ac8e910d4e17fc2f88a471432198c28a86e9227a1bc439e81131caa3a9c5224e558226198c28a86e9227a3ed47fd866f1ca93a461f58e911ec21a062f88fa686170b444ae868106161a7c17f4fa78a2a1a9c33186eb0e3a07fc05e4f618cc6180450d8a210c0e145c4dd4e918d4e198c2ff86010be228645238fa714811d6635381f10bfe17c41f587591ec24054748501380361b4a748c3eb1d22145c80990191525404e3318f9f83f63e7a7b0ca8d0122145433188869d23404c74886630bfe2a5428b8f60a0271a9c33185ff0be22a3455f8ab91f4f145448c4e918a2a1a9c67244f98d161ac40448cdd12ba13e47488cfb1f4e00c23acc1f10c0217fc1f589d113920e14809875913ae406633e830d0c19405e2de85750da51d660f886010be217fc4e889c90a2a1d6280ac51519c9404e30085ff13a215a44e485f11c22274c2f387fd0eda17242bf50118e2a2052806c9bb18c1402e2f985f713a1297e3388a5ea00712bc5584f33944a3ccc5134fff9aca0b8a6a4c68d1a9134a63318d289ffb08046e7cdcf08b53fee089851716523d242588bab08ba1a3409887769fcf1a241dc849e9fb708fc4ae4e11a35a27620f8ce1103e13f2e28c86a70cca26ec3748605227a190433d8b0b1f4628aa7e4cce90d4e19945e58a251f8314647b34fbf8cf219842e28c6490d7105c43585849ef702447bd47b1870a02443d84fb58ab2279a7d0c55915ed397e08985171cbd38461958fc08f57145c54889d50bd62aec56083850122159c20b87ab0eda15fc2e285c7158e0d8c5404c618d4e2ae455e856b0dd619ec39b86410c0a179a547ca93151a19ec7d08640867b33a435385170cc6098c37886ed0e76205c19e84f1951e2a3420ac6711f95098e4e889c91f7e274a0f8c1f10a0a31840f882630a2e14645e98a8714263fb4282841509e22f4220acbcb040215a435a868f0cde449487541f184c610540f88a29179e024460e8a9f07d617f43528c978cca221a0f8c263192e10540f882631c213e96028809c9c230fac2188fa519d21a9c7e486651f6a1adc37886eb0e921cec39b8b311c2225747ed8201137618143138429055e100c139802f01221b4c2de8bcc9fb70fac19e8bca9c2310c41f58a251456289c4dd867d0c0a38442dc4fc999d21a9c4e58a871536024433088869f4b197c6748fa51f6a3f247eac6a70cbe1bc439d833d0d1e197c5e58201224a3e727e4cce90d4e197c3768817144a3ee633785d30d293ed63538ce90de21cec5e9833d14593e9632f8ce90d4e272c7b38a869f470804795c2c305b933961c285f50cc61bc43748ea10e761db420b8265017910561318c9704c607c420a8ce508620fac7954f7b8cc608041c28fbd082e0b8438f86350dd53cae2f581130cc6287479580911ef61a9435b86f1194a1d5c39d816b0ab2105c1c28b2305a2448c3648c629ef7044c3318c5504020e147de82e29e5717ac5f48bf704023c263528845908a1ada50ec5eb0226198c50e8a4314a20e143528fbd0de2156439e89eb08e211bc255844d109533961f58d1b192e3fd220ac263192e105263fc6a7143e2fe45f885f712331bac39b8b30882b10540f88263123126b61958f088f63044c20b87ab0f621edc39a846f16ba11340b584fc923333a408986a70cc61adc3ab8ce512321b242798c7f224524664d686a719d2044c7958091194a05ac19589189e57198c3538ce90dd61cdc378873d0d6e1d5c1f58eff16623b8478ccbeb1d4e2f9a77fc6a719d21adc3ab8efe935b044c33186a719d21bac39b86f10e7a1adc3ab83eb1e3226b45238a4516623a9c52049ad8cc626b278cc6a719d21bac39b843107d628645108a1f1376))) (q (ReplayFast.packedGroup 6 0x212e3548c148d071a0c72144f98d6200c416b8e428993485420bd0eb102e18e46e5433d8c5e369a185c4ab08fd00fe01f878683e3170434c403f83e219ac28e830b03e200fc22b8c7e807f07c428e845709fa05ec0b5803f0cd60fac46b85f10c0217fc19e841715223c244ea8f891a363ee220bc6650a3a115c27e817b0cd6235c19e86010be205ac1f58887082e2fd462e8a4f1e661a947dc44178cca147422b84fd02f619ac46b833d0bfe18042f8843102d613241f5851309f212ac481847b02120de442584170d4a3f12425c66517d2212c58f44f98cca19ac28e88d70bfe376c30085f108ae0fac27c8e9d082f19945288c5501220804672810909020de420b886b0e3e18c43754ce58cca066c3978735227a1adc31a82e089f3199428e84570cd62fa45fb86a51dde33942e28afb09f22fba618c6011861221e6248be114761a944434bf38bfe165a278cd65196d11b62fd846c86e71ac4278403f807e07c46739127080e0dcc5f94ce783e2115c01f8c7f88622fce25f8f5e97bf0a8c313446d840211b2598c68b0aea197257ccc2d0a0e310250ec5130a1a309201fc03f0f0d27a6289850d1549259632f88cc91e7197c4b248dba4b24522278c2d1118900fe35381f10cd60fac22b851d09fa05ac46b85f10c0217fc01f84f11f122a4c4eb88878a323ee2185c8d70bfe0c2a278c665007e07c422b851d0cd6235c30085f10d4e0fac46d88870ad213c43748edf047e25744f682c303fe23ca278c1f1007e1474264866b11ae17c4300845709fa05ec19e888711b619946ed83eb040235fc2b486650a3a115c353866b07d61ba463f88f309f213c2479d13d0eda0b847c28584910f236c332851d0cd6235c2ff86010be21a9c5228beb0122221c5f548db8cd6147446b85ff1e660c2e22184bb11e500fe01f88db03e2115c28e84fd02f619ac46b833d0bfe18042f8816b0d4e0fac18589e90ba62be40f8866b0a3a235c30085ff07d61a9c22b84fd02d617c446d830b0ad2287433784bd08f60de46734a1d939223cc4e384ab14392be61f581f10d4e115c28e84fd02d619ac46b85f10c0217fc46d830b0cbe3e7a4f4c65f0c0217c43538a951ece2762185c65f1ef62f7c546403f91b607c4185865f0cd6147446b85ff1bb618042f8845709fa05ac26486a707d619bc37586b70e3e1cd467289e909f22be42b4803e95f3279c7d38af693d31a9c33588d70be2339432f86eb0e6e2cc435b87350e3e1ba489e85ff0c022fcc76f823f12ba2be46bf89e899cb197c374913d0cde156479888cc95f32be47d18a1a97e72f9c7d38a408617197c22b851d09fa05ec33588d7067a17fc6ed86010be205ac26486a707d633945f984f90ad2197c1f5830b1afe27bc339803e8617197c51085d306152fce33588d70c0217c432f86a70dd220645f98d7f082a29326bfc6a71ecd2fce32f8bf31d5e2882672cbed1f72291a5efc6eb0d6e1c7c39a8fa091b7146446d4a1d8ba2397a46dc1f108ae147427e817b0cd6235c46d8f090bfe110c47984ab1e0215a419e86010be22a544e48a750cde174434988170fce07ec2c048f38a3a115c23d890306ce015c1d048e18b9623cc59848db83e2115c28e84fd02f619ac46b833d0bfe376c30085f1099214645ef844311b613e4470866f143a286450089df0ba24854673881706f245642408aff8212156250ec51d08ae28741b383a100ae24c250ec51908f6120425581092292205c8ac8a1c91c32fb45108b8f15fe15a410085d11afd236e2f8851d08ae236c7ea8ce511c22f9c50d82011712174487548e18be20fac59887fd103223847dac3671f9d238623d8d8b095623848b08b8699cb3f5446d8bed14422fcc100922a97bf144c28c8be517ba144c28c8a17040219ac1f5866f19ca2f7c27c8af505860b747e08769102e1c748a484ab1f6933962e28ce516613f662ff88709fab19bc3388bf29f9715c410185909f930de40848fc89f83147422b8fc09f933ffc6714fc18fce45646718f8505c53ee637880910e661cec7d04fb599d2147422b847b06f2174c4594fa781223e8620b819b1f0b0de408484809ef72a3404889d09ec335b41714f338a32144c5f14bdd8a2614645ee4f31821212ac23e4f198a2614645f24f098a2614645454f018a322a3277fc51d08ae016402a8480990f17fc643446d8cca11b2770c5f50be62f2a76ec5ff1d4d3abe2e2830a97f714342898bfa9d4f3c042034ea1a26621d2748c2d10651339e2f98ce7116523862f98b310b8a238272fc3811f0939562fd86ec86670ccc3f64cefa22a22ca3d5c7570f55325e02c83a298c3181c33a86d6982b113c6944a8f83f643aa3d5c62f05b91d6628485150a1e2f52340c02b04a90c2e1008f9c83e307c43c342638c9e19642dc41f187d607c42f886010bfe098c18588d111063abc3408a29153e303c60a8b091836080433c922c8d03234435386810eb22f447e58c108eb31a9c4688fc90eb214647ea8a271f7e27823acca13179a2bc433c8c608d032a1c54d8a9d14b22a8428c8fbe8617098c0f886010be20fac340830b183a2f3c7f686a51452024464b430b8f561a04353866503e2098c2ff85f107d62a3c6778fc1040218042f88bd106162bc41618e550eb23f6272ac6a70cca0482677c665086217fc30086c707d628b45098a2b0a32) (q (ReplayFast.packedGroup 6 0x470e2da90c4a18717cc86150958be64252459c5f3116545d628d91749f97180c7e54b7d8d4a2df2653c51d194d3e263328f88a383012c8aa4e558cc239528dec50b0dd1182e089924289b31364305513f81ce486a722ce451cbf44fc9214e5b8d2e0aa472f8325020606025bcc4d31cb5186630c8b7881cb0a9407251bb89a640228d8c32b069d3d4e7a98b990966301a75ac5250f113aa64ae827506a13a960088ea51d523ad28d7c135094a44d425151ad826a0c0a8d3d1051e4d468e32d894aa3430ef430a8e30a33f0aac313519b8c9a193c08351998ade0e4c2c751978a12145449151958b2e16442b7839e9097142442543018cb2192c18045b38b6619728c8c44f08dd46363038a9c9f731a2c2df4b219f722c828c2c4070065460e60b860718354606406825aa2ff47a4019517d8ae22fea825c68d209545ee10381e121cd28c61218a30a2f3242c00784af122109b6121826ca2eb14bc6314265a0b23cdc1329096a2e301dc0b04983848644344c185e896fb1aac3538b7c969f17f42fb8b4ea2db02140439122a2bf02248af48b788ba22da8b5cc870805459e2ff8fd9208e37ea82ec0af20b9437686e8626a2cb01642c7516383c60962830c65903ca4182406c0b1101920ae015882aa2bf0d9c0184c898cde3222888d111167612c45aa5111895e4442777c65f1ddd454e10a8c048ebf001c3af514d85760a22889d10b13ad37e66fc80329f733ee42599112a29706fc0b04efb8cca3bea89bc1f9208144d621b83be9d530f14754512fa0861402889cae115ca12bc5765107a20e189a746c68b220a1972139c5fd04e534b67468e691a5a40ca888c4b3166d44360fc86d0a21729c41218ac69e4f1a347934a03940e12bc50148cd8cbe2cb4466510585a64412884ca0f147a12b451550dd816202cc30e4e8da1ba3a32883c42f0895441616a8030a20710b422550c58556087a82fc66f20bd427684e90c50626403a87ec5110aa9437611982271cf5428674f90a1045a41fa7eac68d08c20b5432e4c4b989643747ea43058a9206fc18250ef825a0582874c12f0381439e3469162a1c704c417e50e18cca28c2590cb211615312e5e38c1f095a312a86ec4b1095e2eca746d06b1a5a3a3286ac2db06d10006032800081fb03ec07e865ca197432c83582311d190dde22f8376a1a717344bb50cf9a3e4852866c537026e12a27e0c695242a3f02865c22f047239ea41dc83b1bbd008e00a802300ce01b41d283e8889b19cc22650c9889e142482450c78d1216ea264c2010991187e30f8640a18715a42f350b7870a42da824d049104d42de1c18b8c9cbf397c19046fb8a461bea85ac56b0bd142ce161886b095642cc23e41218cc204823e5c5e70f9613aa6edc6a70a16376a859c1091ecd0cf619e85809d3b1a2432e8e418ae63902274c63b09d1369e2fd90b2991b171465b4a8f8ad217cc54747d78be6198474e444d840217ec33087d7089a080433982c305ba1da43ab871d10421614646914899c70de46d38ce2a167198410090990dd140be291902ea1331db489e82e305ba042431c9099090142be25e8966a15b01643ec4a8f8ba62a3a854c2c30cee1e12853c5fb0be6293a80cc7c52031428e2fd85f314511eee3dd846e8fa71f4c3f247d785861f5a84fc1ff13b142661bc8584a12b15a42f4509383fe368a677c6a719dd371e1008dc704e21d243f75091895a0e0c2354da39e5635946d1508d8d521a9c519508b9b4e368a843c6a90d4e30aa6a8c6eb0ad23542842c2150b51420e3e585e682430804090441187e61042674d13d110d17ae67485ea9f3b19847ce50698d4e198c88a80bca0cb128c25284370a91336e1558cdaa0c3163c02c82069c871ac4721505fa292438436c505d8186112a7c8c45f1f21415e32f8e9ca09b10cc8f4504b88be1972824c7c509d1411e02c9171073d1b5e37688390dad411635286a718b9410e2198402a05b148c816503f903a1c942d450358ada4082817c6050c8140b641390df1bbd1e663448798a0570aac10e502985863d9a813c1e31e6140962b68592a0470c2444c5021877238c280fc5230c1d40762ff8dfa97f717fc2c847598eb22fea7d1d13322912f3e5e785fd0bea28a25e7cbcf0bee284a41bc8371f46275280cc44f088940560988304a01b006c017839e9ff718b46944d498cd23522568cad10eae0b7431a862f119934d62278d3497c32f842fa85f7142d2f865f085fd14753fd62e685d7172d3fb63398671160d3f8e0fc81209fab302c2598b9c96432c842568aec9f8b0b0c33982f09f8319c45624d579aae2a0c55a84ad1541355e7e08d57096629da7e0ca7b09622a627dccb0309622b92786c50f1e193ea67c08320965b19bc339867116593e9e35486a715513a6632f8e989f4717f45484fa186460c940438f809f3f021404383249f0b11547c84f8185ae0b640184eaf864a0c8c043864f1d5d3d9e33291129d073a0c3074f5f8d521a9c61b4ad190422b42798c2a104a93abe8a083251cbf0aa434b4e4386421a8c32e4ddb904e1f148724dcb8cd21ac416b85710cb935fe6bf85f50bee28826bfca510bfa2fda662c56b0c0e3312673cce70bea17dc50f4ce7949e17f45fa4c15889a18ec60a4ce583f20b7263fc2ab0b7d30567c08480963f079c103488783f23caa435c6731f51) (ReplayFast.packedGroup 6 0x3a0a18fc31f0c42390a86ac0f91d25434e28b8f66a0e307ec6ff4ee99c8e13ea4bcc20106790c9e4bc8ee884a309441934c7f98fe16e23f4c01b0fd13de67bc8966a0a307fc19e50058c061642800d1a70061039621d80e49ff31a142a3860e9a970cd433985cd10fe352c90a4eed86fe14542fc85d11dd939ce0de832290ff085443f4d959ff236547394ff99ff208b411490509ff340ec1199070899319bc2fd84c89fd7265467f835303a218627f0c4551fbb1a3409884a49f7719ac357851d0d953ec62928dde9f5b1b1436482849f5727e40ff89c49f1f37e41b380329f1b04f44b347e388aa1f8a3e9c509089e15a41c2857f07e61f4a7bcc05708f53da619a82cb062d3d76027809c9e77021c154913e9ca30aa412d4e4d8c0a460c34b8c1e9a2b08fc0b58313064a2d6265ac6630a2e1bb2658ccb51a2a064c6584cb5831e062465a4e4b803a01da724ced31eba062c7b44e3d83f207ec55e4e0d9c1a29740fc89e69c1b07fc0fd89c29c13012c58f4de5933221bc10088a684af095c0634c15845a3c8a409c223043e0bec0f5402980520e820e4c4db030100e60e4818b22de070c28f8039069e0cac49884770ac6391c6f281c302ce126480040398386147c5ba8931038619ac28f916f03160ffc3b083510656391c0e1866b0a3e07241e0916f03160ffc216876106a2015c239832f0d8e156c007854b182a0e4c6f2803910561644409856d21fd00e619786c707fe00e42b8859124ba079c88e8e4d1ff208b47f54cdf85d60492409c0eb01ee204a01cc32b00620c2401c4c1580ae003c1e083a1005e00a40168365182a337c6f2cde507960f247294de59ca20f348074813819a38244094cdf9c9a3f841198ff8902738f47d883cb1f591d861a2881287ff31c41ff41c983921b1c0e1876106a11ce639c87028ec3072436386b90a3e19ac40947398e1612d20e4c51f019a062c0e1893108ee158c33588d71c8e152c23387391b761c0c37a870b039206940d18761096a337a3b0c13d1f551ce628f80cd22de062c0e1893108ee158c33588d71c8e152c2338e511c9606940e487390ec212d26ebc35d083a0eba6ddc03500e5364600c8d909b430b2c18c4c1580b200c41c98c149b2300b41d04d75805e00b486a4d518096083410386030b1d34ae0df90f89a3b07a4153821c987b30f460684af189d33b61ef80769337109c2a743ef8c020fba371c2f5133601843714ce18556088a66fc19303163e347239004882f04c40b3433d882e18ac19e4417882e1a5265dc1130a2e3d2260ac059041d26ae4d58a1f0b9a174c2eb8a1b143228044dec3b90d1215b47ec89bd203926ae6c38363135526f61cc920f0b7d26ae50085cf0baa286c8b38a18934b15cc1dd85be86eb195c27e850106ea410a4cdc2f105ea06bc8fa499583960d4a4c5c32b064a0d440da913e930b16d41f4497f8a1a1bb24bdc65f0a323bca134c5690e3a1cdc134858092ef0cbc66f495b8cc235424a7c5a50b3e42e237bc6770dee1e224a4cc530bf22fd249bc8230856127a497c1eb044124a60d88dec8e2f108c68441158e361c5c08a4915883a0d741d648f98852026400e840291a706c408f48c787ce038c2ad9102918303742148099003a102245ac51d1c9122c630091209147143c7ee489782261562448c2c5063122162fc8ef290ff0b2c178485d82d61e3213dc3951b8502fe33f888504f6228c33f868d11a60b0c0568685137a1a9405f80bb123612f46708dd7126e15240848511194e0e544ca85f91ecd09ee44286850d121a3432680ad017e02ec43f800f04f626ac46389150d4a12f4670892f0a921444653851d072a262c2fc90b284f72214344868510fe35d405686850d1a02fc05d84bd19c2375c2a48109194e0de41ca889105862174494827b0829217628e863f0c9a383c2888fbb13361a9485985f10bfa447c42e4891916a3eec460487f817e02ec44b84c119c21524653837910f60e5443f8fbb1121221633f80ad1162338429188f911462214336806900ce007c00a895a91f322c467085230d1219b4056806900ce007c00a88f9129e25244adc8db0386256a4a7c94f12eb01a4033801f002a256e08d8160929f338434281c30a4619b446d895b0b9a20ec303894e91b7143c25788da91f302fc34280bb116233842a4867f015a25542878de50cfe1a3446982c30d0a26f43528689134a338431f864f1c1e01a4033816102ca0d1c0898f6711f217c419184ef0d9522c633f88b10996246a47cc8d3137a01b403588f924860cd43b18f791f1e437c2d28cec916322c4265887a91631a340078975099622c24bac66d0956452440b9159001e15642658dba89531a14036806908ba12a2492c4bd1b4912a629e84a89223456435582c50dce1bb42828c1490b3147427d40ad815a25fc0078363122109a684a81f5047e0a02056c26912ee19c48698f3b04d225dc05680150ff6216430082bb065e22f4302892512f615ac2fa85e9047e32ea42cc26921a602b4035801510b2249404b8d1d1b42024479148e78c0a22f630082bb0c4d09a613485d31c1909a6036806b0b7a3644302898512f6485440b87fb239222f413488e706561a24035806d0b7a18142df8d2b0cb225d4190823f21294726036806b00d21a2c7dc8659060d34761848d1ca38f17fc8e2c39510e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21540898fcd1341215604388551172090c4ae88de928f1e448288faf12a524f604287910dc2414432f893d23e6254c2578946927b34dc00b8027022647b449e494d822647ca4a3d17512f924f682885cd1299178e3c890510bc624f40898946927b41442e988948bc734441af8d550f221b8482885dd0bc624f44a3c5d3128d24f6353865f0112021465a86f110721cf4693845d22ea140c2918ddf127a267c4c483851e193d6e0448087010a0c9419486c90cb61402724c11321a5344682885d31325206e6888e488dc3145c370435f8112020c042835f1eb6206c7e951f39eb635542ff86a70bba1bc47b386e90e7a18ec16282c3227a0b8c0fa859706f211bc46f8e4d11713d6e0448083010a0d7c7ad4867a0a2174c2e68861203a219a8f6c207203910363d4840d1355465e8cb893f0a162482841c3951d1d139e1f985f52106139a8f5c3d90ff1479e11882391ee9473e0429174a31b0cac8b649bb8cc226ea89dc091083140c61188239046e40c289bd1d51229424e168916ca0a337346d989b51b9a021466e8d3711fa21bc121830910de005c0438027040e44dc4534f4b804e34dc1034f05840e19642c84f038bfe189a748c2432081398e0c782e09c9b021c0428e909adf35bc73144cd899a38e26e6c4911b57021c0428d9786560c92683c45d0a0517062e981ff0b824852666c6a70bea14643764cb18be6424a63fc6b5182f174c8284c0d8d5a1b2a5adc50d0a262d6a586c60307363c0a4c7c28701b60262164c2c902160b7a37cc5130dd909de13b921084af095c55041dd887207722e1c1e12385095e1c28a92830f191c3618027010e005c041916d1a0e023a007c2571ba6061c1a5800e8a7717e419e400f830e0564007853b04ae328c6878dc5006e034c03986fd2352477c6f0400f8a76170c0c382570956190c31f86670cd61afc32283c1001e355c63f84a5094610dc37c815919460f446f780e7239e43fc4c7862714d337f42dd46f98956042436186bf02ca037c43e91ed00ee357c00b804d1b9a11a478286f894b319cc68c8f2a8b87074c0c3453b830e050c12b8dd2830f095c334866b030e11a429d8443073a37ba29dc4ab021233340b08131030e170c29d8a590cce19ac6ab846909560424666816100d2095c31f86c30c8a30348f0812f093e10b45864a598cd2199c52c84af157a07ec4eb4a598cd2201e55781fb139d14ee08484ab199a058412b8669026214ec1048d728a77061c23482570a7619a433584431bde35cc1d1c059100e0e8a29dcccd0cce170c3358d5714b212ac0848161181a01a431f86c30c8a04bc24f8a6919623d2c29d8b0d98be0d42534c4ab23cd29662e1818704ae11a4333866b23c2355a3fbc1ff03f228e22e1c113030d16ae31c82dc830f12ac0848ccd02c201a412b863f0c8a16ac2e187f702623034097849f0cd619a458281ff0cce2c2c31f86c306a2061c34b8b0d242a205c3f38dff16111fde335813114b1170e2558257021233340b085ab00d2190c31f86470d86199c335864505ca30343fb8aa1025e127c33985230d2a205486f8c171546457419a883b14d218141908d1d0b86463454f4c178d860d4431f81870d2d1fde2558109199a05842d587f7025e0b0c1728c0d00d20474322863f0956127c29186670cd60b9432186470d860d440c38697183e1bdc6d583211a3a170c7268c17042a365a0c3c2a5030d1fde12b86730d2a205c8ac8f2b12ee1be60fc86690cd647aa2d5d1f309560424666816100d2047412b86690d86199c33583a923ee04bc0988c0d23f230246018a99160619cc16185ab077a44ea2d5cc0522a6159c2d582f50df21fda8fccd4d0a9a382a8fbc4ab0212333424c8160a3e712ac0848ccd02c21b042b1854b0932333412b8d4d194637dc01b80d107961ce639c8072999b095c6a68257199a051c6e94ccd84ae12ac31f8645094a0f7c43e8ccca3db19a4025820d03c6082436186bf10fa14b414247bd8f2a1ef2666c193199947ae0ff8a248147028c48a48cf919e10524bcc5fb12f1479e1f491e381ba20928f0c3d91bdd477e0d78deca3bb1b048edc1cd0a6e158a677c5f319dd47662a287b89dd730447758c40a39712c48e551d397563bac5ca51cf815602e422551cb8966300a6d5c6670cd62c2c60f833516b131fe31f8645037206dc2514c0d8c8e1b0c4a149558c7e19146d54943a2da121a12bc4ab12aa250c2e485d30baa303433486670cd610fc223802304ae044c56142578c8618fc32283b9094a16e42df8131025e095a606c66702262a0a4c7c617227d256630b862684af185c12b49558956250c334866712aa12c44ac49558956250c334866712aa25660898abc92ab17344aa898f077225624c7c6690cd639624aac6690cd63964322863f0956127c25281bf0c86111c216895518fe256633486670cd6110c61e495580d219a4321863f12aa031c2df898e92ab01a40988256928719a4321863f0cce19ac3228955128e30444a185cd0bae30345ca91cb239d2556321863f0cce19ac32285c90ba6175460b895512b22e6c1dc91cf894a16e424f81bf0876185c22380c6a39719a43358b9507723032876c68b060d3d5e3e583f321da18dc7ab47cb8bea0fcc28587caa3930b14121831aa34f07fc86750858cf242128c1cce11cd6189a87cc1b9036a) (ReplayFast.packedGroup 6 0x7747614cd18056088265fc01919a232fc7c18e1299a30f7c7098cbf997e25f64be8ec6997f04ac75d80eb19a20a9415182a11db23b0c7658ec51dae167c65f8cd3a326335a668c025000a077a4d0c02b13411ca6172822084f30b54792418d8e5209e40c6417782ee107426d84091da1332e1168e12982b007c01280050192486a3afc25b1a1a09522dbc5b10b6e19722d9c0e901c61d7a2d7c2391c250a3e1478c151db10a3e145802b051e096c76282971d950a3e012828b003e0a3c0168019005632b46548f8108c2087c2d785b2853b343434f8328851f3b0c00f829d1db20014217828e99570a9490d49a381a201ca49ec93d1d8e3b5c07181ad046a3b0249ec42d01c6001476b81111bfa125c7614125824a038c7254125886e04947618ed70222001407181ad1bfa257a24bc22b045e3b042968ec6824b048c75f843709323aec0d191350b32019c00280e3092e3b6476b8ecb02220bac063812505521c8476288eda31e335a24bc12311da3afa002c0051d8602bc24b8e1302463afc76b822b1d923b040d68147127a3aec3cd9119000a3b0c0ee88b8927b3b5c24b8e13000a3b0c1e083df07c63b3c76685a10761125e76b800506db08c476141dd85d63b2a0e0c0d501a63afc0918e12800b0774060821d003602bc002807707be030410e81e11d820db476b823503810db6060821d03da38c411140059dae384c060823704723b047648ec7113e0be475d8005127903d638b852b0e1a1e6a05dc00b1d8a0ed42cc8d04800b384c0688ecb033e030405d80b5195a32a407a8ed90ebe08dc7608ec903c2227c680849705f60bdc17285990b5e3b3c32e83cd06da3b540de8ebd19a21b74681872322323b343cf870312c601cc2328005075e1074669475f8ebe384a07ace1301ea1d7e11c8ec681eb384c06880f51d7a06f476a8427182a3b2c0cf80c1017602d402f8cad195208dc7608ec903c2227c1b68d0105ca0bec17b8ecf0b62197408289631d9a47c4681875f0df9125e06085b519f10db6068819f079a108c000829f05223b640e0c6231d8d03d660a8e1303823b3c21280f5046e078476041c1838604740b581c1195a32a424b80f1182a384c07a84211da2268c1b6819f018202ec0888e13195a32a444f82e51a063b3402c90ff22be44142d88f2681eb03c403e819f018203d260ac29f1d95268e11b8ec093430b9410e4217887e37f20eec3091d91048e0ac8ec8801b0aac0ee400987be392c87b4007835e0184175800723ae46cc902800d042d001e00380090245267e14582a31d863b2c0ed82eb042e464c36e4993834a3b2a4bec2391dad23b675d81a322de3b344c983df1d9e23b44be879a9327038c0d68ec104563b5a4bed11919be3b2a4b4c07f052e475a147c28f052a3b1c8e88ec492c70da4665495f9d8208d476349539d8e0d2c76444f3855210d420191e9005e13cc12d8c3104a925368098076928f08bc76b494182be3b2249fc4f7224d24f61a58ebe924f051c76448ed8b4a0d6421283b4912323b444848ef8d4e23ba246c5fb0bf22882242c48d090a197224bc493092e07aa491d10512952486097816491ef1a3425148ef8d521aac5af4439855616d421c8ff90c3923ae01781ed17f60e9246fc049023522e60d181248687032c1a1489b80ae046a44ac04f0235223e64f800f18ed2226444905920fe08a474f4889911208c41158e68911340cc11b8e7a8abf157c3d7487990f2222470e822f1c31222611882391e3521e67978c151c49219e86590a089df06f4277918a90ab210c43088671cae381c116885490cf219c11882391c05219e70a822f03263862430ccf11ab2398242dd0610411215e11582311ce9210e6a088431c7608b47bf485583263cba421d1e7045e38b241ecd95107a40c46b7483d9b2a08d411b822b1cf118462fc8610903729ec9218b3a8e6317e450046e1809a01da2f1c5170a322f322eec5f51bb5044669b81110bfe178c04783090bba005c0438027040e407443389a3113623bc0fc8e908bc7005c0138f05231917762e69050881b11547ca435f907a3a52088d0510ba6225408886a909b6414400b8087004e08344c98d3710c236741af88eb011e090c184904086bf264c69b88610bee197c8c68d9f05823f8a088c025002e044408d90510f22206c3c88111021222344918d9f20a2197c4b586a70bea0d7c0fa884486bf17fc3c89051203a165c4b483950bb90446828865f011202141af81c310861e448e78d37081a1b84693845d0a06148c2f18889111e346c25781108bc70224042845d0a06148c20690510cbe178c398914e8bc710343c890510cbe25f44a0892710b61a9c2f147319eb623da2f1c7310bc5044608885110a1e2482421cd371b3e2234421835f03864144206893112be215442b8dab11ed215e4af865f10d6044445d85230fc5215682884ab0966243c63e83951035210e491835f111a070c828865f010624fc8cb81131a6e215c20680910bc632ac39845e38122044c0ce435f86be41442f1881b8ba6258a2f1c35f111a41442f1881b095624c4648895f0966243a40dc083010a130440d45e3a0a2197c4b58d9f129a24fa2eec5cb121d0d7e2f1835f1142355469b884304863d6c43c435f9a6e17fc3c886e120a2197c6aa835f127a251c35385dd10d61bc4374873d227a)) (q (ReplayFast.packedGroup 6 0xbee6b2858285d71b248ed42a78ae60eec2dc42a180aa012c0b2428f85d619bc26382a10ce62c643388c350ada19a44b989710cda16e41de83b91752175c14790bf054e3f62147c66f0ce230d41dc8ba9077a0eec4b98673163225c433684b1051e300402c82a708aa44146ea85b685d719bc338901d18690a863378671186a15b4863428f89620a3c22a8c00851f12ac2588c9b1801096e337825b184e19bc55686050ce230d430a8c39054240747ec805903ea15b433489730ce62c644b8862f0cda18ac14784431752175c16e87690e6e0a9c4d2910505d600c41018a370bee17a41218b630d620dcc1f642eb9e4e45bc1fa42a785ee08647c782ea851f19bc3388c3518720a8480e8fd900b215b433489730ce62c644b8866d051e1a442eb8ba90772130c1c88d231ba23a34882821908c2258a147c66f0ce230d461c82a1203a3f6402c856d0cd225cc3398b1912e219b46ea828f043216d415382eb9e4e258a153c65b05a20b548668b631ca205fc85890970626401a147c66f12e619c461a8673163225c433689a5220a0a3a150c66f155a30bc2f9862f0ba607fc845428f8cde19cc8738b1884b7184c12d42798d3e43b212dc6710682308a112c6c70699085e3328a3083bb0aec1a641c1858a17cc10091c90486398c499418d8982259a0bbc517022634ec23841758bfa3c42092c5fd012214647fb41238c961934641411f910e2a62083c767110d04161218f6881771aa433190c88017196432582fe801303e40c0400586b60fea000c0091c2625f40748ed7000200242d740019d8e3b5c0008599017500060048e13000201ac1b64001822200247098001000a32b46548231046e3b0c7608ec91bfa491c0f082fb08360bdc00589631d9a10ac3f08ece819307ac10f40bb8012384c11882371d86340476040099dae03240048ed90222019c00280bb000e3b1a064c0091db23b5c0888067000a0aac07180c702ee002676b80c90b32167476780e3001103260648ecf084a3b5c8b78ecd078a0d641d7879d231e04140838ec3023e249c0ee8eba823f038c76b8067000a335c1178ec51d8e10fc93f4107820e065408280c91d9e109476b916f1d9a0f141ac83af0f3e038c032811102463afc0028d051d8a0a644c982e90382085c763410781923b5c302811100ce00042de81070096078401885731c61041e30280c90b7a3b5c08280e30222001410b895e820b3b5c0648ecf22de3b341e289411da610941ac83af0f361c340918ebf127a3b540d3854d0a561b5476540c988563b5c088806700020324763822f046a3b0c760804b03c200c41b283711aa1032676b8111000a03846fe8ec307be125a005c0d11d7e07044a9400781d232aa000c02d024a3b3c0838ebd0002106c211841d1daa3b4427b84088003002c76a8007000102ee4a38ec2800f02ec76181251d9e04ac75d828f020a032476c85a5000d041606280bb1d860494767812b1d7603ac04f81c11d8e337c15282a1023e3b6476287210b4a23b2064c0bb1d8604ac75d828f01d60aa47658ec5035e0bac19b40bb81760a9c762807f051e0a8c76381c102563aec76581af01d6333a05dc00b1daa000605d812b1d76007c0128005104610b475f80c70346038c709800b1daa041c75e81251d9e04ac75d828f01d6333c0008081078e3b4476684f7080102ee00f8025000a03240ba400b831a3b0c015825b0016070476382a304f2166410f400b9d9602ec0928ecf01d604ac75d825b11a61c8c3cf91b9031a3b0c0d881071d7a040c030828f005646cc4b4800b1d8a0ed415385991296089205dc1251d9e03ac0958ebb04b6234c391879f2372063476181b100c20a3c08291b312d202ea082c1071d7a04146568ca903823b1c15188130b3209e212dc18d1d860b9409581250a46041c75e81050056378c110418d928e3b1c0928ecf031a3b642d2825b02563aec07582a11d8a3b2c1758cd311a5096e0958ebb0f460494767818d1db216940958ebb051e001e0038eca831b251c763812b1d7606c414780eb054a305412d81071d7a00b4015807f01023b140c68ed084b707748d9418d886a096c0be8408820f3b2c0c681071d8d063636e8ed9003e009400282a50e0e1b740bbc42f1db1041e0bb81c1020e3b0c0958ebb0f4a007c01280050836031c0718cca82ef070436e8ed9020e3b0c0958ebb0352049476780eb005a03141548ecb1d8a0bac189818d02ee16ca36ec1071d861ca436e81251d9e041c76185a502563aec150899f1d891b760928ecf020e3b0c2d2812b1d761b743d1c1dd04f11ca64a38ec68dbb04ac75d81071d86077409286dd1d9d09e60928ecf02563aec075801f004a001406480c7085a10a476a87a31da1041e015810704f207047148ec684f305ac083827900561ca42d94279824a3b3c095802b084a3b6415582790449041e0838ed68dbb10942d9c12b1d7601f40d480eb051e46ca083c16b024a04ac00f8025000a041c15586dd083616cc06346dd825604940b581070556305475d81a900fa0184147828d2232268436e4107a336098c2dc8657020d04960928ec302563aec0ee8cbe824b04947098cbf05ca00ac369897c824b33441dc812b005a006409280770166447423089410945337e0958ebb004a00140748ecb1bfa0bac7614cd1997e0b940958ebb19a2) (q (ReplayFast.packedGroup 6 0x184e0e68ab30aa22b2429284b3061618142a88ac90bae38d2185c5511592153c55d86130fb62b0433a81cd1566346c632889d114222f46d989d5158e197c2e6892f105623246e188370cae31ac1da88f300aa0c2c54f48c9917a27543098db3158e197c2a88d1b119124be2a88d1b0a9e2aec2ff859711930de44298a908fb73f6480e856d0d16016445e920f0b75184e2a78abb0bfe184c80e856d0c4e491c863461394c2153c55d85ff158208543098ac723060d8c54085cf061a41fa309ca610aa22b2433b8c650cbe17346a586951de629bc40f87410a9e2aec33485ff11ae15443f881cd1566184c25584b3095e2a04091ca9f1922048c22a8d0b0eed184e0e68ab318ca20dc2e5cc6912ed15462bb8605114222743838885057e1b3c5608447150224bc0e68ab322c2207439288170f8e172c34281d106a60c2453090850c6e183c1a885230a7a0cac5548a6f02e611122a7cc650cc2153c4978a8106c62b1c54885f90aa2232437688170fb6184c20a8ac08fb715dc2a8c54f125e2a041b18ac7152217e43308c651a361bb440b8ac9242a153c4978a8106c6174c563454f839a2acc6328c83119226dc291855113aa39543ed854e8aa3320c4648709158e31942a887b914c219cc63949b7990623243848ac718ca220c4688a61158219cc2e28c7091931a144db8fa68aa322f43848ac719061a140e68ab318ca184c56088c9103e1d0480f855099071c245638c651a362b243378c738ba631c647985f915211ee60e1830906a915062a087b88e53180415d8729229924be0e68ab3096622163848ac68cfb19f479c8d231bf60aac44f423d8b9a085411e47f18a461fc2432c16b0a011fc60e68ab315921c24563865f18ca31c425584b3095e2a0454f8a910fe21a240918ac11576171444247f18e122b1c6328c710956073455984b3150212bc54f8455072e2b244328c7314c21d3c22a866b0e122b1c6418ac1125e1fc2641c4550e122b1c44e88a101e60ee48e3812b1576390471885d30c0a20ea639c455072e2a4438481cd113a22846398ac101e60ee40df812b027a39047188903242d31ce563865f039a2acc5648d1b0b9a485441d88170c0a257c45e89d490cb1c245638c6518e212ac0e68ab309662a042578a9f08aa0e5c44e88a11fc20edc882830910c90e5e08c839708fd31c60e68ab315921c24563913318dd31960e6851315653056286817320912f6e1dc868908aa127a5bac65f1de5267e0e9924490eb159c84247b38cd236b230fc6710d2907360e68cfd158d07362218a810682346c564861f0a0a147c28d8a9f15222aa4258837f1dda113c55d8d291dba20dc15d81cc8c3f110c54087b30bae187a3d9c7b30956402230fc74f06822b2468d861f0cbe21d440c8a910a321ba441b85f9223e19a455d461f88862a042ff860115762a444ea899f0f661a1430f499f9a36197c4cf49a18a3e46ea235c66b195d073630081cd15922dd443a88170f6a2a444d0846b06de2aa25bac89d1142110c3138a81089211042e580c70c2e2b023a7c6b10d5e31c43a78a6f02e62aa20e6c1cd153e147c3d981cf16e907360e68a9113430dfc2218a80839b0734564866f0f66452440b87b508d62aa428d92448f6714dc3d9852f15511ece4508441113a319462f8a9108862a0460a8a9f06fe2f6c67e8ac71342148c23587b321be14d4564924d1bbd31965488c15153e110c67e89d50a6a308e540837f158e197c68d8852982b19ac2ad85570a5e14dc498845508f60de467e8ac715222aa47d38bdb0ab6155c32f89a10012214c4ea8c3114de05cc697911e97b7110c5408a910ab6155c67e8ac70cbe26842588a9f0a5e14dc49884550cd63e9c554800908f60de442989d5186229bc0b9874f223d28c641b8964934314d468d85ff1576198430089d51522110c540899f8702214a3ecceff0fb1077619781dc9327044c28b8196925b45bc0b04911925a0de420a8817122220524bec689094925ce2b586070b5125c633086631729040608082da92bf17f437c495b8ac21eba4a9c82b1cb9251e25f91569283159c1b6493d8cc631ca0f5c1eb218924ce1688898924f19cc476c65f18c91a7e34f860e91a704c48b982a1220a45ea42bc1ff0f491f86871877521891e9633286eb0d6e1c743ab87a48f7b17ec10087e722b21e962d585808f47347c637479d8c0e42d23bec00b0b751ca6104820d0c0249d2390c5110a9d1c3632c82d505a6211c6e145278966149c75047079ff2186236ec5c50ce2479234fc34f069a039434b44e9a2ba20e43bc87c709d20c62348c17f030a06f427d400588420012341ca7d14ea0e1453b463181b2026a2d9c4230a9a0eb43de84b48b5f107c2a685288b4b107c66c43178bd21df418b4583848e0c822b9c5f90bea3152295c32f0c023eea261cee91a61125e07c8471836a0602230c4ab0aa910d60ff85d31ec1106e2e98bba81e7132c07943fb97b217f451a42fb83fe0bec17143b5895e23ca1d7c6ab12c90dce2f9895a86e30dc4847906304523ae21b8c8571d0a08dc81e40ff99ba257407f8d05060d0db61c2857e866f18c487542ff8d5a11544b38fe108f6046408b83bb220a1a0a147c25b051e19c43678c2284b70a3c12d87cc851f096c337862f0c56309c1478c2f155a174c0ff82dd0ed21c742c085f917b5) (ReplayFast.packedGroup 6 0x212c32689ba8fa71e1429182cb11062b8218ac56900da13ec8788605062a0dca3e6c3f3070a1f4c8178d9c8c9b1814326476182e60244772464d8f9a444227dc06d076a1f345c244f38ce223b2254c51d11ad01b6352806d0d4e2f1205fcb9b216e2ee2056c4c1120501b635489f50d4e2e92035c60f0c7e193434e832b169a3a0c28d84f309f501a629e84a280cf147465740238d5243ca00ac7090029008632d8b30802b005448d80230042074c26389748047008400a80ad1216143c8bc8faf10f5008601084c116b9008628f866b1c1e01ac0338dd500421d8441e401f8bea363a00ac44300da12a422180bf124a00542218520802b00542218dc6802b383c0348067003e005426589550fea046c0b0834700451fd603484cb18d9008e01186ca804300540108207065e383c00a80210fea36ba114cf751c5e08a47b64dd9a06e41b41198e7e9bab134c034806703a6059a011c5ff0045245e28e89169ba317d44764d998d5246f2036c0bf00da01a42658d991ced027e04f8072864f17e41934dc7897a2d726ddc567207d36b61198e8099b707d47c54c4f8fca1fbc8f787490eae070232ac655189e17545df46558b9e17245dc42638cb2193c32a865b0b7e336c131489d913a0b7c31a863b1e69369633486b11b963ca26d1c66b01fa11cc2a74d9f8ae207842c847078e0e15da6cec8b31942430a13fceb304fd36560248076844b089431348078aba440a3fbc7f7100d36460428ef88b6f30b42928c4088fb11f435d85b68253012c0948f8286530ca48b44d598d1a12946fa86530cb635468259000825345bc0f08d911ab2078402580671cce087c094820d016e31ac6a84d9187ce45bc0f083df1adf37d46a84465956611fa1c6c46900860e32231c6af0cba11942314d6581e6117c7aa446388c600c26acc04b041a15b46a84d55880200ca6a4ce5d113616525bfc0510419092635286ab16fd076e0ed829504913506332851702262112194c181065134ee88790c69a6b021c7434d1f9a3e1a4a697c32b064124be01f892e991332248874d29896212bc5034d11840220fa685c1fb213d341e28c8b869a0711742514cf78a2e3fba072c69701ca183a678c2010db925364a69289122931ce3018c731f96211a13ec27d1c8e13bc23e4cdf8c9e19642dd4cd9a14e29142fb8c5299af07fc669cdc909e31724278499382e6264c305854d20321d8a668c66119dd0c663bc87c7063218ec2224ccb837a462a657c1090319237e22a84c108f6275465787e281f7132c098816311be03ec44c4cbf8cbe3802657c365226932b622a818d09822754559836508f52aee55d8898995717342eb8a7e8053005c0144ca98ce2173434a4ca58ad6421264dc52509d1105e8b7841698e731cc2c74c93805a007408d4c6d802a007c0338c6c91bf04c40b188df082d322689a8df499071b0c35e901d0ada0e4c07e854e932705cc089899298e731ac102859689d305cc28684e898e302dc4914c6d82360592175c4c705d531a621091b2958f12ec5638930894311742504c67980617cc6034c658be62fda611cbe50d462f4a4c9ce5f1325128625084fa8def148c08e86f690bb21748ba429b9b22120214bc29b052e419a5aec0bf1b49128622e8c630dbe1282598c64f09492b461f090ff1be92b263518c0e958f45d42978f8695831a442804abb82060612559c117023200c2554cf9f228125ce33a897281e71a2407940ff85aa03fa206c66b081909b62fb826c953f174c8d347f18d4a1fc2548c51716b92a061168cf6929b10746ec439789ae0e5a12dc54b04b50a9e34482a681c303844a64a6f898e4772530c0cb1b750fbe15d83ee93ab13047f049a58d1226924cac309132926de25e8c908f7318043dc492f8a3a319a479c68523b1232e03391c09193078c8c0430588760c1245bc66515a122862fc9068913b198c7de48858a2e329243fc32f1d5121662f98da28fe3199485447dd8bf6371a3edc6af116d1ee6197914c8f270cac75747818a1234d23a7c2d316611a8e28b8b288c27082410681e31f59172e06c88248b07197c3328aaa8aa3115442c81808a9f01548aa445b86ca4692193c511070a12bc19343d78ba6303a1afc50f1ff60ed2185c4ab0f25073633c887e824722142a88123039a0d7c6328ac914c219dc68d8a30839b0c2c2a78abb039a2acc44e88a1095612bc54f827b08aa0e5c648811718d5048e2a78abb061615443f8835f14c2073455985ff0cd21d3c632832f0d960f5c25584af02450f5e22d881f0e82172a185c1cd156615445648c65150212cc18589d512ee070c644855486172a043098aa90aa21fc4347830b0a3a2a446118a9e86171544564835f14c219dc18586050a9e2aec2ff866911ae318c537816b11950d7e2a88db30fe22a441af83d713aa308c3f18a9e87af36cc563835f1502184c5548551039a2acc6328a9108ba12cc3f887b90a56155454f8c930fba0dfc1d487810bae0f5a1afc5510a9e2aec6d98ac70fe20c2c30281cd15662b243a7889d11421c34351832f1f961ee4217858315520d7c7d845838d1a19a422e88b71a9231b42c190c51a0e1b7c18346a3914222742a78abb0e1a2a442a88ac91b662b1c3f8865f061618140e68ab31a3619a43a789d512be20e47d88aa90d1a117445b86a318da257468386df0eed)))) (q (q (ReplayFast.packedGroup 6 0x4245d4850d032e1cbc40c8cb2832f065c01c819a8b03004c5ce82cb177601b45c785f91c922a122afc5591509150e0b591751699150636286268a7305ac0b99175175111b619a8c6f102e1de453c87a31ffa202c0fa846d140912fe54f8a7884d317cc134446d847e0fba188c01315de2b9c1888acc86670cd486f91ef0f12148c1998da086fb149436d433382d622d2167c1730a1a0b3a18ac11309890c4654f8a54859f209c8f7878c853b181469d429b8a2e14345c8425999f60962035c2d1037e06f414e8306808b3d3418340138026011425f8e38808b004c3358045177201ac367829b0f262f0c541824515da1954658424586561a1c441824519fd0a6e0228013171a2ee42958c83174e2bb45418bc305860fcc0ff81c185ba1da439b8333117901ae62f8045802619ac022832b038201ac343888319fe3374122c31f12b901ae0228013177e1b3c0e0806b0536258c036865f0dd2206420a8cad04890a6e0098045038201ac4b1832b177e36ac32f806d14121ba489e8a7d156609be4438ae680d719ac28f806b0f2609bc304818100120a6a137c32b0d5a14e487c869d06220d420e0c1c10089091632f806d119e2ba20e0c977002619ac61888f30abd01162a1837d0a86197c0368341008a09144418c8304de144c41386eb0dd247bc108913d059e0c5429e8a7903822e9218ac8830a7a2812167c8d90a822ce2137cb3b140e0c5453d8baf0ace17141008c4f0b01091602283410a86197c009806d04de0b3c3728513104e47bc3e582cb048a11b453c84570a3a048c2b4824316260c6c1f58864848b281428e82448f9701b45718a5513ba115c28e8da68dcb31cc57242cf80da2ce45668a671316115c28e90b284df004c2958b3914f22444137424580da271c5028457216501162a1865f00da0b3c489888319fe1b3c2918605190605cc28688270dd630543e291ef0e3a18dc31d84eb063602040228d6902462ef41008c8c808b18dc4268a0d141609143e585c51be61b940228580990733fc30d88831a6e13344bb4913859e150c03689130a1a320c3678fbf195b01b453f846d141531ce16586cf18e5320e0368a551a222772639ca07175a33c453d4913859e150c009866b116214140b989130ce601b45cfc5d311d9244e15d832f0c0231cc52a42cf859e150a398ca090bee2eda2a1cb9f167a244c32f801300da29f41a08bab19062824289882723de32b45d084570a8214748598ae68a831a1c44183090a82150c22c8730995b05cc8e48bb69907004c335852b0c020cbc15d88b1174214140b98c73a1c231c611f8fd698db3fc406c835098bf2ee41a08c5f18d717e45c64c5f95062d0c330806d1762144c35b87571b912efe1be8b9f970e17d45db4b838a2623b2488c5670ce224425aec379021231f2488c65f12212d360b98ba0966317345da4ae184864252226c56908992ace34383090d3d27c616284c49377144c572498b8a262cea4bac50d1671258e28c8513170925567288284926f1514063492583f207ec53e43a19aea0e8242bcacd13e23ff4533472798fe215a009c0130c4336ac298c32b11e63fe438384590e4d0b66310818105b2390a035c53100d5248e06d809a802b00546d1491b802a34d2486c0151b21242e00a8d5888c700542314909802a3542232c01508c9241e00a8d64920b00546d248d3802a32b22a7c0150a9d039600a80e491a3005455948ab802a320a43dc01518e5212e00a8c70908f0054469469f802a1a7a17fc01505fd1c3600a870c905f00547204823802a3a72383c0150e0d1fd600a91be8fa700544b14007802a001a3e6c01512451e0e00a8e8c8edb00546354731802a3faa33cc0151e75193600a8fa88c7b005489f462d802a24da30cc0150c3117b600a898a8bcf00548af45a9802a44122d3c0151f0115fe00a8fa089f3005427c4509802a211a27dc01518bd13b600a882e89cf005445544cd802a208a22cc0152271031e00a80c6887b005421e4031802a00c2229c01508b10e1e2fd82011a81004e4fa801286fb17e42f98b8a86f7182c53d43338c0a430a193c515070a0c9c315862d066615fa18ac6cf17590b3e60b8a66859b394434b426f8d9e2e8a133c5fb0e61004e266897104de2e045c1844f170e2cd4036801311a2148c5c585f31829004e5c6844f0a122e1c483890500da2e242b385c50ce22e2c2f98f9d19de1bc4413826709f60c54022837d0e7e1c5416782cd0c0a004c27685a70f3e2452137c64d0d9e179c1378b91174e2e8c2e28671064e0d045cf426f8bce25c41378b9b172e17143388577173215a41f98909121a17e430287f521860dec1c387fd0eda1e0c65b85a70b52075c273845300261e7c1d684230b3705cc3e544e78a1601b43e984e684df01b422785ed17862efc2b4863d0cf218142cd8cff117a2bb450782cb1dfa09ba33cc56907e6142c03684e72186148c3fe888315da0b2c33c87848c7b15a4227838500da22cc3e687e50cda1a1c37382cb15d917b62e985ed0d0a1f322f6cbbd0ce20c9c1a08bae8bcf25c45d08b95176e179c3678bb48bcf0fcc2fa844f177201b42b586710bce181467f8ae7059618f439b85ed048622f450445e787e617d4285806d09ce179c29187fd11061e141658ae68feb0fcc6ce464d967a2d0c59c8b37070a14542fc8b4107e6) (q (ReplayFast.packedGroup 6 0x19bc35284c702ba057c1a8805b0da611640458cdf02f618143ac89650bb62a441eb434f869e0d3227ac4f50abe0cac697832301f2482415b82550036046a2afc2190d1e175c02e44f58432191c13182c1021219bc352868f0cbe13d42f5843106de1df47b386e90bae157c53c86830f6e464227ac5d11a7e176c27a434f869e072c22c4aa9864a2aa468e82a90b752b960a88157069d036e06d83f6825304a469146e59ff223cc3728ac78c3633fa397c3930e5d1efe29e87be94f71a943538c5a83ab13040ea472f8ada0e6c397484d91a22de2240c019073612044264a078b9a2e224cacbbd0bee282a240d1990cd204442c786570ca2192c240498b8d4e1bb466685f7135525f618481dc92eb17346224919843e43145ef49138bfe04442cb917d0a11244609a8306825b04b417e490b8b9a306246ccbe1095e2f3a467c5f50245219634691ae807f410c01f485d9fe20a12409c5a91189086610c85ff061207744094857a33204442c786570ae21192426c1110b2e16441cd876c90370c042c8481386122264405c65920c216423f0c57111a11f662b78c888faf0a8c40947cd8bea0fcc48c412982520fa23e5cc29189913a626b890309d2329a3e0c23f02491ec628d86ca8f0b173461e420b805e007410546db9a0a33e4140469d885e188c223890d06a112fe28c8bca8633174c25f42258d560c6210cc22504320c243f04433916a10cc3d144bf8b9a3142175c5cd17cd08961848225056e086408882a70e26089415b813702220bf410f801b005e1f32153c5d30bae2cc210cc11106120864224844103a612fc06382eb069d08661848111054e08621a9c16302ce01247c14219861208641a987c089eb259469f85170abd0d4e18484f504361a2c0888713039604b436d4219917a0864367843f0f09086618481110f620864153c6230c2e0d4c4ca863c84330c2408884f504320a9c34e88d28f83112c3d780e906a50a9e18482a68f6310b43f147a388ae1474261478d8c2a46d23c4c11108b22564063478588361744352866f0bd63fcc4b2477f948e02445f6477d8a2e14648924729865e1ca213cc2d104f11d2e22a874a84f333744ae8f4d04f11d4625e8bda8e9712f423f465d8cd61abc22b865c8e5f19ac229878289eb1a2c3be42a788aa12f47f383b912fa13d422182a68db70c042dc83df0db51c4e21f86e5888e031a36dc3dd02cd0a4e14f829321491b6619782868d3b04442a0905d239918261408b7f0509124e32b84930b71106e2eb841a87af0f5c63385f31f622ff22edd00b02450a9e10c82a708aa044409a80310d9e3de428e8d2a89eb16f466f84f48ba31a3c2eb85d323a5160633785070a4a3e8a240c54f0901157e53b85d11535128622b84a08a87220c21d8cfe8a730b447a78cdc8a5304d448544bf843612fc1a944e9871e234225fc68b054a1df225dc2191f71128633586af0fb111b635286a718a90c663538b7086230ee44ea42f18a2629ea167c8871411065e2d3840c82df004c036805d178e2ee45768b430cc205bc5d88513032e076c5d3852b0666283c2fd882683b70cd475a852502e60c6441c419780ba2bb45a18a8317360b2c5dc806d18d639220b7cb4300262f1c5dc816f0a3e065c5638ba6832f14340b9878d0efe1ccc49884bb1c7e04240cb416f973605bc5d38a83112e1d8c8f7885c82df0b2c330867700da05cc227878d0ef61e142b48bc280bb197c03683110a7205bc17884ab00ba076c23682cf0a560ccc48187630212156425088270a26206a250c5fb138d0b3e25f83350cbe01b464d82cf0bf22e12236c33509562eac64d8ba114fa0ccc481876315fd076e59e8a6708da305a02ec3110a7205bc0ed84a1066a268429185d300b9128619a84a10a3e2b1a250cba109d2148c4d041db8a3e2cf40ed8ac712e911b62f98b4085e331bc40b88150ef20bc419a8da1066605cc2368b4c85e30bc459e437b838625da178c2f10a56215a178c9750fae2d0214ec379053712ec71f416f8a720c440b7829b0942474c2ed82cb066a12ac339865f06f6157c3b8881710720bcc17884150f121b6408e8213053a2e5a1bdc2cb066a12ac33984af06f61dc440b883905e60bc420a87890db204741098bad053b148c14e437ba2b20dea250c29b0a52128428c8517170112861658335095619cc32f85430b022e4428d855f0ee2205c41c82f1082a1e2436c8213172e148c3028ceb0941157e2af8d208b03197c03682cf0abf17e45c045438cbe1ec48ac8d21112e17cc0914529972a150c3c6877b227a160214dcb3d166e145c0edcb350bf2174c5ba416f8a720c443398c6f102e20543bc876f0abe0cd41658cbd20be1f04178878d1ed205bc14d852903b6176e28b85131725076e0d8867300da0ebc72a85f303b61d2c8dc91f48a531de47b4806d172a32d42ed8bb6853731bc40b87791ed21e340b9816b059620543b78673066a0bc465e905f084e1f040d885230a96182414d851b18c50a6e339806d05360ebc72a85f303b614a438987508c1345645ca8581912e29f22afc3110a7231bc40b9159166e225c5334539862219cc009806d168a2eec2c085391766144c5cf85f3178914e60098b450a3e182425589310a7238fc5638109175214340cb872f227a157a304c51f00262eec5a2867309a624c429c8e3f158e) (ReplayFast.packedGroup 6 0x3be1dc84cb01de196c0978e731ced114e30082bb117a110c39884cb0f12256407785210c8a194c3654067802a019c0888375888e1c1a19fc517097d0c663398a5e85d717dc5f7422b88623ed41f4406780ce110c00a4067867e005418c82eb0956019c1158f190a050c66033822b0631019e19f822b002a0dd4255806705d709ec1ca8c910ae21e2c5f940678956232422984c306f2173432f85eb0d4a1ba489e82eb00ce1202261c65f0bd61a94374913d18fa04242e684818ba6156455c42eb8d4a197c2e982eb14821f2c0ba44538bd6114c2ee882286eb130c00a833f072a2fcc13d8571043208ac59684810a0a0dd2240c5ff0902081a261c22b119208645968374868f30642578c44867f08ac261834709860cfc19586b1045600543c28c9d0a0a148442181f50d4a08642e6853f10d61af2421cbfb122619640be83228d7b400c54e453f963a12bc58344c38456130c7f985039afe086446685cd14f5130e10c822b165a3fcc1bad0570b9a213219fc22b13560cfc1a3c975095e242a19fc219002a08ac4d587850956399419f843f22d600cc46c8ff30bfe460c5be865f06ea148464e86ed107217fc35e8347068a189c3028ddf0a46130c1ec916f1cee21e4430813d0326210a261c66917e6370c4a986570c96382442a4375802a10fc8b585ff16fa197c088845d06ea130c22c86270c0a3574816910f2202370a261c53f025e140c8878dc286eb11743578c9d1a62130c1ba83470dbe24b219fc9ab002a08ac3c282190bfe460c255843f11960cfc08886c9069d232e328809322de370a19fc111067e45bc865888908b2254c490433f8bfe19a40888bf31b8645cc41589530cae192c4658169067e432a3c2c5d30d1e1e124d5c22b135521360cb884d17dd140e22e853f0a061b7c88049ab9fe62df410c8b2d0cbe452440b86ed1fe620dc5e78b2917c10dd65f98dc31056195c3488374932b28842888a3e931704bc07945b98c46405c2dc40ef8d120ee407749658a26146457a49598d1214fc265812f1a0523262e98bdc8b7b185c2de486b9e561d5c32f8dcf11b21ada26bc4d7194d21768518a250bee303a115c015137a08aa42bc5170a322bc23d0c6890f4108ae11580150ba6110c5ee478d8a322bda115c5eb0f1a26ac4118673002a197c2e989d110ae290c66682c30dd21dc4724913d144a3cac11582f5023a115407948238432174c4f3478d802a21742558e650f1a086432f85d310ae1ba489e88871ef6208c43548578d9e215a435ca9b095e110c557482388aa208c07986bb1f1a3302411c66b022211541dc839701e6098c095882290bb1e3433985d312ca1b3c236478d88a621742eec6a70cbe1ba489e8219095621ac3c685d31c1a297457b812505ba0b8c368823f0c760b040848ad512060cac588912302d61772435c6a70432174c7068d4114b9217610c85d31c1a22dc52e48578ba611b23c6c2190ba62c12229c2190ba62c8a226caeb0bee27720cbc5fd0bea292202ec52f1341005600a8cab0bae1e3400a81970c02114c503844d0bea146402e444d802a17345de405d80ba46647e5806d0cbe044443586e9095644f442b8f2b073607d401887b72009065e2e685d700da1e3400a82190cbe2ba45de8a0b132a0b0c0cb85ff1712146422684ab1ece04244818ba310ae0fcc1bc8174889b175c00a8b890a320864574899500da21aa0cbca0b15d201b45da81970a0a1132426c65f2292262c40b47b782561f623c6c0150f6e1e347fa47b7802a32aa3c6c5cd0bae01b400a821915d22ef41618e490bea2e22398c2470779185628b81131ae1114e00a82a6832f2ba46568bb480bb08642e68ae880b719ac61840158222016c00a805d0c063f2c2b69199161a114c42686150d62065a30ac01500ba15b430186152009036606c82848c2b0cbc15d88c90abf157c883405d8bae005410c868f0c02016c02e832d0d6211ac45e86150d071ebc4bb40158d06016c00a87308eb31e8c481473182221a0c36785d700b61df480e81f51fb20e6c1bc85ff2332086432f89630eb21cc23bec77d140217d4506477d8bee17f45c547598ada01b432f88270d6e47bc3ab8f2b0246271c54281050d1211544828a668e6301b44ee885315bd1a0e34185d70ba201b432f85d31a0e1d9c2e98a09110e29f2341c2190bae174c57345d184ce1cc216cc1bd05b1157e06e828489eb23440c640158bfe3f648cc901d022215b434489310f1a3e3c00a441b8a1a2f5a1ebcf6916e1016e20d805b203a3f6402c85ff04320f5a20dd16700b50f5e7e583d7134a0e7a10bc5f7042d0f5e923895904390ef642e828080b71b3c02d42558586392202dc05b065e044445e82bb0c2e0d440e5863c80b70e7402d417b905e16ea02dc209083613d434782190222016c1de84ab0bae174402e81d3065634bc1a88d1d057e0adc0bd8255018e006c0979170877b13d410c855f1a5e34741de83d71ee608ac7be43bd82220cac10c8d1d02f60d3c344815d06a20adc12a857524b505ee30a83bd0b79016e10c855f05ae0cac02d85d103a60d44369862319bd016e20d84f5058219bc02d817b07af174c2eb8e5882f73dcc7cb857b046e38dc69f887d1ef6000202dc41b02221a2432c878d09ea157c195834f18de205486f88170e5a0864554816b0c8e098c1dd85a705ae))) (q (ReplayFast.packedGroup 6 0x381a45bc015075e27742c988b70bfa17dc57d49dd8ce63cb444343af802a164c78488370b590a4e2c98015203a0a4c1d78a1712cb12ac4ee8a3b0c5219c4339896515d128ee34a881722b2221c67289650c6a23b250bc593075e0a4c80e85ff002a19a45ea86e38ce23c2432f8ca911da205c40c806d096612a21d7c5930bfe0a4c37183af002a197c34c8817138a285c50ac5131a42213489486a91f76285250bc2930dc6164c1d789c50a22005434c881f0e821c84291801505261b8c74c892f8d4e1aac4fd892f2119271600a8699102e164c50b865514750ebe78489c7139e270c4e48673141a0ebc0e18d4f13891b8e1498593002a22dc37149f18ce219cc58e48b78d32456c45b45ad8cbe1a642d688168dc7197c2c98293002a1a6440b8f090b5b27c437644a99e122a2c6908d9914d612a4552429385261df42c984b317c11556259877c852720dc260877d002a1a6440b915916a6207c3a088150ede1ad480e859317c2303c4288a1b13be19c410a82c31c2e3cac164810f1f8a0bd40fb81af07560a4c4cd8555038e333a1d5c215102a1dbc40e87250b5a0eac3714c0f802a1a6440f87410bea1c8429189eb0ce6385c0848903146616045ab8d7e96a717f42fb888715f5279668c888693bb2794259806d12c6249c4ee49e593ca285c28c86731c2e249c08486a9120628ba56ec9c70966273a45bc1f9110e259445b4a5f91da27c635381228b27147c2c9832f0c061ecc3288590905b1db45fd4593a03a17fc334851f11ae134c4d0842d22d61d6404780151262042408c81170eda164c1bc8341165a303c4f8882314be2dd456e89ff16a644ec4168886981f20dc2ee8b7514e62a544ec8aad02e620c25f7c1f919a92f9e301828897bf29944764bdb86f244ea53aca8b096629d2574c927163a12cc5744bd594fe12cc55846e1837a031a0b1c1f914b1037e37080df02c5222e28c888a808b01146864bcb9e620c82521c5f90bf6277a475d215102a19bc35288eb0bd623b2475c41b14860cfc199878c9047208c5a788ea88c7352c4ef41f38eda07cc23141ed83da1db405b821e978b2d441f98b60977b130463e424d83ce09325ddc6050aed14fe29f8e9892933ecc4a4478582e61e125d9c6ad19f60b3229fc53f11d92ebe28c850d17b110f60fd8b4085670acc21e417f81d2112a061c0c302fd21e60488878975b144c6234b9f8a2e306a5cec51318812e5e28c8bf0817f2de405f47d58cc21f525c8ca2b01222f425c5c0911ded05b60b68696891b12345c5462b8c562d0253dc51714f514fe33886730a7d2e3e2fc86b697172fb42fe8a4697131a943548c3a970b2f0c5c683f3174d2dfe8e991cb1dd51b5e35286d6931f263c1404b7996f22dfc608484f96a602444ff47a98f52213a5bfc37f07062faa5bcc38107062f425b8c86f048623f23d8c6af0f612d36286851317a92d063308f9a966f1aa43558b608cb712f41c783b707d1193e327865b24612cd65968694811b02342524273812209ca598c5370a661162129c3652239053e2718eb080233a94008814f04a5045607681151bd9089e71582271c592ca60dc9216962711ec3628594961b17fc2b8859495ff146472a4af58a3e447a2cec59d0b3e168485d459da0ee1674840486190c236a4738822d209d21868378dad207109d613a9026806b00dc01a800084a70044129403990c200e443c45ed848617b2554d0bb2102168486048138eda204a53dc50d1801299e28c8a128bbb14642ee4a5f8a3214345a34a438a322d2a417c45711960d9c2804783998e20bc3c14a0d896643f489890da82eb0de40ba4a079c4e32fa501c109136d28062f985f515ed27ce0898a2880d311743428068937b1aac49349ab8b2a195c23f49758c6e11ba18ac67306290a1e0438083050d256643e8e7a926f15ac3039084925b180463a49138a2223b2485c64f059923ae2fa89f291b3221c51648cd8a32249a41fc6a7107d232e22b912f11690c561618314919317d45ba48a183fe3caa206c56d08190a7640b87e7053a22ca435cfcb044121362898e98876b17dc1da48438a8e24da41fc5f70df1208e5a789fa8c5b03143164179804a05e23ecc56d0fb119563328ccc89271a242494327895e0c9a153c2a70ca90cde31483368f1307843c444e98f2213a23e5c013177517b63538d4486bf12bc1af42ff8cd60bfa287cdab0bd905d628c8174876b143c1da462d817218b23c5c0c11cb50dce3538372866f1acc19b45af834e16ba3c4c01b11d503d621180f48f0b142c7ab47318d5620fa2dcc5b922111af628a88a08c9b3e7c32645dd8a1a2a222dcca031a5212cc51144338f46100c06189a708650da61b480570749133e2678e3e8aff14645f645038f4240ac81a441b8a32106a240c109122d0cb628b8519150d03be28e908280cf303c3518c3e802b03bc0338015088e10fc15d88bd097e091c196848088a70e545f940ef81de0054223845300ce18048e2832f057622f4281801b01321ca2196c1cb12ed03be0338015043215fc19684470c0204441de824f01de1c4a2bfc689077216e2281ce510c11114e00a844708a610fc00a44c39f8e30fa25fc32f0c020ef20bcc32d005a0064326857f049e05e4063445382221c1c22944818c02044427d86190c4d098e323826288a7019c19784530029) (q (ReplayFast.packedGroup 6 0x11ac75980d705de137a19fc309236109a600a832d067e048c90a8269103912360e5871284d30cbc30082bb249a09a219fc015067d0f5e2fa83d716450cfe0348a8d119e25ea196c069067e0cb4264848d182d0cde19b862b11d913260348625067e0cb410c8d0b066e2a54246865f0a3244541f8cdff02450cb619f862500d20cb410c84c90bd61cba196c625067e17041968219242a1eec40b432d8c4a0cfc19685c10432485440b87e70d4a0fc472a83790bba134c65345c1939217e410c872e865b189419f806904320cb4264872f10ba044c2e0432d865a086490a88170d4a39544e489cb0bf232d219fc0690c4a0cfc3bf8a47157e07e4732872786123c2a19fc62500d21c9c10c9215102e456433786a50cbe0cfc2f5875911da3c040fc8e2705c50cfe90a881722b219bc352833f11da21742fe8a8d03f23b9a393c2190e4d16a61db85a88e4f28642f5897a8c4b005403486250e86197c393848d1a160cdc42b88610f4e25e440b895f152921864bc8ab690af0cdc4ca87a513b11c9e03486250e4e1d0c90a881709921eee3528f091ca91c9e03486250e86485440b91590d3e1a943dd872713911eee03486250e86485440b91590d3e19bc35289130fee0cf44e7474390ae485440b91590f761d0c50c47bba42a205c8ac866f0d4a1eec2fe89130fee2abc7958b1a8f7728e428889e70d4a17ac49346258c4a2184685806910ca1eec19b8aff102e1e9a432cd0b066e12344f788cd14412186312806910af2afc5938163148d21463398d188f7725e454a47a78d2a25e453246258c4a01a490a881722b21eec3d3869f065a2dd23ddd215102e1a943dd832d1ca91eee90a881722b20cfc5ba885d0bfa2a3444b8af6865b31fc19647a7944a274444b89e68eb32f743764743951a221c57b472189661c82241d16f02a6120a397cc1716ea14644e446258c4a485440b91590d3e2dd460b805d0bb9189628f866b00d223ac0e9832b11ae18941a846e381c6441a34fc5fb148617e445089c88bdb19a4357879108ae329c3a7872e88cb115426084648bc719442ca42fd92ba337468282fc8b97181c2b585ec81f70c240e980fa8b5b11541c988650aab0e6c1c9881288671d644818ca706ce10ca1a7c0b5069d12a63ec8bfa875f15545f043ab861224ca17ecf4d05f90c5622a84c10d1a04c483242c98b9625da034c0690592226432c8bfa85930c2403441af8d0e1a7a0aec2cb063501c62fa853e80d301c400a901d05923fb4034885715e22c243538dd080d34074038917d044217fc33481af0f72035c03485050bc6447c10a840480d30c540d787b90dc6035c15d832f02ba0b2480e807122fa08842ff80150cd21a3c696806916ea0eac5e94069895644844bb81d3028601a429043aba03a17fc3348c19183a312c10a87b118023b741f98dd8862b005480e807105923fb434a881d0e4a06bc3dc86e302ba0c542fa8b81179a12cc49b8bc906822f4a18ac2931ea506be0ae83ab203a01c41648fed002a06bc4f28a66835f01c480e917d04420b240ae83ab179e00545ba81af075e111c18a43af80e240748be8221059205741d58bcf002a2dd40d78fed0d1e0d0451d85b8835f39945e98a2d035e30621d5c2c9203a01c42ff86690d1e2a7454383ab065e1ee43718a771aae1ec454b8123068217d41f988e115450eae03882c9150e0cb480e8fed002a272c2fe8a5e82bb0eac3dc80d7203a45f415d822110c234b40ae897687570ebc80e807105923fb400a83ab0d26205c8ac88870caa28a21d7c07105920cb454381230bea0eba1d5c9dd14250b2603880150756215c25485ad09620b243dc86e300da11340fe46e3888e20945f9444d95be17d457542c98b5a12bc25884a900e20eac42b80150d1e11345ba86e3088e110c73288bf0e0e0b22371cb2106822bba226c44d08862f822d6c4a900e20eac42b8fae8b27044c4578f470d2512a61d584a9096212bc52a844314b512a61d58a57024617d40388857075d0eae80e917d044208f41d5883705761ee406b883c875f00542d643ab847a0054038901d22fa08841d583af065a16b21d7d01d002a1a3c2578d5715162ac42238bf3042a20943dc8f230122273a1d5c341002a08f4038832d22fa0ebc80e822109520aec3dc80d7075512a67328eef152a27645628091042a131c79043af8246407400a84b1088629fc10a8341150a485480889728757131c43043159b9a1c1a164cb75147e2f9404881f91e290a4e0e98976847b005418a41fd822632fa0fbc1130f76225a0d7c21503f20244783407188a601c4301832f0f720aec0d784ab06a2172c3d389aa835f01c43dc83ef057621f468e84c110c101c62c98071002a19a42ff901d035e12cc0fb877d12c907de53a8add17aa17f437141afa03a17fc0388593002a19a44f88695102e20640d78be112c906be32f8a7515ba17f42544071802a197c45b807113be1a6440b8ccd13d501c600a86730d26205c45b83af0cbe01c42ff89c5142a00543398693103e1d0428887210a460054497892680e30ebc45b82930b262f843be901d002a19cc349881722b23cac0fb81fd0d6a0b0c40a876f103e1d0440e8743055e28344288a1b042a08f41648fc505ea01c41d5829f035e266c6674a0da03a39ac00a86730d26205c8ac8559124628342fa8a49042a) (ReplayFast.packedGroup 6 0xf3483f48ff87aa41fa475c18b1fd203e471148e183163a4c7f448cf8a9a41f2466c48b1f6d22760718e7b01d22a04835488183263dda3dacd9f20551dee67a8cf30d951aae10c89788d372b1c0634105820a33a43bd46638cc62272324d17f0d95137e26f89770396137c30082bb065e22f433c80d88bcb05e40638181049e365a2f0c677066a0df2276c2e11fca1dac2c284e58e7a25d226fca4b18b217dc3538ac30cca137c5958b97020d13862fe86650dd1137e26f8b77158619945f8897d149617f45cb86ab0ece25f452584df16ee443456141ef8a1a1cc20b6ceb3158e07bc2a18883059a05b418381bf03c625dc27687b889bf1a344ae8d050612220226ec1131615101654981f9143d0ff63388dbb08290c4e3a789d6842708246b98183814e38f40ff89d6814f38f4522402f803a3e0c0538033003a00b401783eb0bce178427083c507e9029e00e8f830d6200bc4668405014e084c34d40a7803a3e0c01787b5119a101435786510c92137c05384e50bca0ff426e91270bc20c4c2df85a10576060c1218a0a89bf1ed400e8f83045e137a466c6b90da6467c10e4213842626923dac01d1f060fd234dcacd042a2cfa306c6490d360fd40af860c8f571adc3d588ec89e71ed48ac8cb50a2e13ca465c5f7130522fe0fa805a916f0cd40e64317866a0c5a136c1f9049709b4125910c915f19843328a7c915724dc0914205840a080c0184035806a01ca177c64b0cb20bbc1804875945a02445e94865839643a20f2c5ff1a2504060f2810090c325dc19780d890bb0194040841d23ad215e10c8336883330cc10a8b168827005433788ec817b17e41c280bd03ea22f41f787b90c0a08fc045909508261062235c50b08d52046100881090a31994422484d8ce63cac3ab88211097005434a4495892a126c0f3482f80be019474d4815a0ee108c83e47e196e226d216ac39907220b5428444d589aa455a16ac13505aa212c10f47cd8c0615c4101859481b303641de47bf931a45446c442d58d1a0b523ddcb9b0a2a2e323dbc82b0ed91e9e1ca8d8a81f7074c07d47859556275c5498a710246442c3c246318a3e234a1a9d2110c620d4a3c0c5ff04f626dc8cc87e08eff181c2fb86d68bdb044c2bf91431b11172e2fb85ca8b5b1abc65385ed0b591d662c7859100b224221a9cf5d02d103ee1a980fa8a73044c60d42fd85fa1a2c29c474f822628aa3a1c1ff1f3906be19781ae8e5f11543a788d285ab0b548d6472189a2455a34fc5670fa918d63528b40850b13b4142462f8a322d32315c13119fe1dd487191a323863f72314c08701060a1206fc0df02c918963ef8e5c8bbb079c018454f8a9e17660178f128b83082402d443d8bf610f22bfc1730f0115f62868513145d0fc60168180867b00541f8857d00b607d419e85f314b22bea1f8c5d30afa295c339805b03ea1a5440b87e707e115f600a85190bf2016c0fa83368a77016c0fa853a8ae73c24476446f870a11ba279c11305c615f475144c9919e2a32262c10902e6066a20bc6ab16810c560e5831486a7134c20b829a81f7074c09884c701f60d4a261ccbf0c5218d426244bf8b9221d20f7c1ef1215123628e882e88fb1474465446b8d4e1f3221ac8ab1fb10f5e335847c85ff130417f432d857612fa18fc56d0f6d09161228cdc85df1f5c183405b802a016a134c1ff14b10896258859283fb19ac7c2405b80b607f43dc8d3701ba1c1a0fec05b00d207f4112826901fe17ac3678c171e12377419684f313a503fe367888319fe1a1c195909312ba337403580ff0c320c7c74481810d821efa112c1fd05de089460b42ef84d2016c784806903fa188411282ef065b07ec19b42ef938619cc47683370d5607ec7d542258d3e214452141fd80b601a413481fd05de1b3c5ee85eb065a089432f88ed0d6e18bc338875719ca2902196ca5f0ce22ae2177c32b21262aca0fec26900b618840348bdd05de07f43398af713ce383456a85fd0e6107f60348bdd05de17ac5ee88ed147607f2177c9d1151a297453685fd137909a61a0805a83fb1aac4fc405b802a016c1eb826900d207f41778c170ae63192177cf1917da11b46218573109a249c47684b3164e19c423587ca83fb3c646118573182e07f202dc32d086a0bbc28f805a886b12341eb8269064e2f4c5fb81130ad217cc21a448d87ae09a40348bed0ae611b42bf8a0703fb11b40fe8c1288d70c4462843d784d20f5c60b83d7091a485440b91590bf209a41968a9f03ba22841848ace87af123419687b901ae0fbc11f82bb08d6485440b877904d201a45ee8b751d66132429583d7169623fc5eb43d787ae0c24696448d865a11ac90a881722b219bc352826912fa17043358c310a0a1774196826908d60fbc3dc80d712fa17043358c310a0a14ac1279215103e1d0440a90df0cde1a9447682bb0f0e0fbc68e8069098612345f48bd71f6214942ec8e6f12ee43ec844448d9a6e17d461585250e422edc24689768b83485440b91590cde1a947f985c10bbb23b42f985f911422bea2e0cff30cde1a9403488ed0993130c56486a31dc10c9e2fc8c1684d309a40348abf152a11ac55b85d3064e2a8c28c85f9099229cc68d83ab0ba617e428c8bde8993197c3558d21109a23b440b84b314ca3f041888a8488d70a4c19642ef865e180415d83ef0f72))))) (q (q (q (ReplayFast.packedGroup 6 0x227447c403d80063ddc4af80031eee24cc01e8e7b20f6013483b83cb14c21c0c38586ff0de61bf43ca83eb019e41f40018f7709ee100483a846906b234241d884b7071a10942e283fc809b0fac01e80cf20fa013449f8fe8809b000c0c78f76807b10c4001803d009a41d201ed07720f605047db83c3007a41fa075c1411f6d00f683b835900063ddc2348065038600f403d889d1b02360c07680eb20fa06e407a8d09076202942ce8ded022a1ffc48d871b0e460b1c83386f30e2207641c686dd096d03d6234803d0f2e1e6c379870b071212d4288840f229d03ae494911b0e2d033e73d80cb20f2000c7bb8e7b006e227421480cf08960f0403986fd0f2a3ed483d90750e2e10c483b40cf885239ec067854b20f6000c7bb803720ea0f442348738819f0d9c20140a3814601ca016c0031eee123c016404987c210c4214804912b6406a054c07b00063ddc44e80ed0362333c145890d12bd013e6f88fb6809341dc214889d009e02a473d83e7118e112c83e80490fe502a6027907700063ddc03780a90dfa1e540c98f1d1182478c27b907510660d52054c0d100063ddc01b9077121201ca027c003000a3dda026c367009a0f8c6f340498852152c44e8041203615840da890d051601240d99072809341ec03d80890092033c8358007210241cc36a80f51f6a41d2024c42300ca475c05491d509b61c5c20090748083000c440402d92523eda004c0031eee06e40de901b000b06247f4400381d6000c016829b00123edc07b80eb20ea001483d813b1cf60f44387402d80123edc0759075000a41ec001854b0e061c2c09d8e7b07a212e407580091f6e000c14d80f71cba016a004c89d001200b41fb8f1c801303ac83a800520f6227400483c107a21fd2004c11d01d6000c00480411cf6012414d811a808300140378166801300247f4800520f6000c2a582830e4644643888703096a119c387814d1cf50026030804120fa06c407c834901d6001424b8ca7029a39ec18784db001241dc44e842b121a046c14580030a96013c02a8f1d206601ec53080cb0dfa02a43a38427199225d484040f9800a04740049077113a03e2020c11d001241dc002889d008203e60b3804919d901062ae8002807700ec4d1400980060024075829a8013001483d889d07ee3c7407c907900123edc09d899a801303e483c841d113a0fdc78e80eb20ea102c0208359000a41ec1e180030a96203c4a687970f36136c37991190e160e2c14184b91fd20cf4096800881f322741fb8f1d0752000c09c8fb701f220542ae901b031643547f44139800a41ec07590750786000c09d8e7b14c21bf43ca871720fa15740df88eb203503e6002907b01d641d41e180030a96203c3cd91190e160a0c25c8fe900b603e472e40eb827211e4075889a827304e483b800520f645bc73d83cb22de39ec8f18f1d00ae298437e870323521c2c09f8467023603dc07c89a51f6d04fe002907b0006152c25a413981d6226c23990ff0d12015c6c2845b193a0d5c21a40eb805a478c78e402d81ee3edc07c8fe9035203ac002907b23ea4464381818b2036053473d88ff14c100162638003805a000c6498fce8007000c002813f20f5001600281551e39001683f8111000604ec20484ab02a20fa473d907520f20d6c1e08a610196102c37e83431b7e1d7412e85790af640cc02a81391c9e406c833818b04c200147f4906b210206ec15281de82ab013c0169189000741e40aa907b0006012402a888882ab05441e0815507ba39ec83b835d04d5000e7db90790b7205441e083df20ee24543cd911905063fa42049075029a406c0d188b923ea0b9400186251013102c3f9c0d71e3918960a883c1122a1e6c38587970de6102483a835b129a0e2c26d833d001212e40de88ce8b733edc0a883c1005a16cc37e91a905061fca2d9ce7b14c209aa204c15107820f8c1ec8e7b20ee3ed483c91e306ba3c721abc11120fd0ce621d80c684d73c7443383391111054613585b320ea05440aa901b1cf60d5c13581551cf616cc49343578076034444e80730dfa1e543fc910320ee0d5640a880e84d741ec135802d0d422dfc6ab81ff0c4a40ca135c02d0d4241ec6ab8109005a1a8483d8d83112a0d542dc889d12a646ac819826b1e390d562f885b320ea41ec1ab8e7b07a200ec01682bb06aa41ac09c80d31f6e1f6403984090dfa20247f448959fe63d9c81482c121ce2c823facd951cf516ce2d9802d11351fce7568fe88e1f298444a8f1c8b6700b4896440981f235221abc89d1b2900b644e87f320ea00b483c835b06ae1fe488184c120fa41dc233907b078616cc7c9901a86af1fcc0169079078241d41ad846705ce3c74020840b07121e3c38787950e0a2454530907707be39ea016c89d0852112c01684bd20f500b644e842908961fcc23384ab194e1024893802d06ae0b9c78e907709560f041f4814d203616cc470907c8fe73ed43fa83e31cf622748f5907708ee41ec02b9079131a1fcc78e47f5913a47ac83b847720f6015c82e880d0fea41e43f98f1d131a01dc73d49a585063fa24cdc98d1cf526561e4907e931b0f2c1aec35d083a36e453049838c4641aa4bac2a920cd153e6a3854e92cb123c83b495f8326406a499c18f1fd123ae0c988eb1eed24be24c8fb6924f41d4489c3d320fd242e73d90771213) (ReplayFast.packedGroup 6 0x213454c404798122c0c6028047195101266038a9900921b3c602804b8ad62eec46540498c422d52023c81722b2047a021c6cf180901063328106807b17dc12182cb062d001e098803d000e1a343868302800f00f400182e5000e02140438079010602240888f371d3e425c85e900701960a5443381310c463f0c86081a901e231a201ec007078200f42cc83b9105e01040428087010602240888f371d3e425c85e90b9200e032c6eb841d23aa42c40d58968808319a401e856d005a0784281800701263f542848fd8807b00b47338cf9016e078416a8dc3005a07846808589218a189a016c00717e62fec80e85ff073201040168889103604d40f6402d80822fec80e8bf3000e00b441e82f915a100b601e802d06c601a480e84df17f6194432b80070cd21f5c02180b7017226d430e860706e1010e80e8bfb0cae194433487d700822fcc1cc864b0cb224443b64041887e001c5fd8571203a088441e8889068a196415d8bcb011e3cc415b844717e60e6401684430c9619a402080c715a234ac09981f2808337345fd8bf307321db4325865702561dda01ecbf300d20d8c0168453183e110c7f9837917f231742fa8acb0226198a016cbfb0ae22fcc1c885ff203a01a4003836311e6100c48c883d005a3fe422c8087010604444da893b1a4e25bc72686d907e61f8484d402d97f61964223802d0e0d00de41e81eb006e00f475c823320c500f611c82351ce900de8558e97046e414a01ac32f17cd001e0038bf317f60f6c1cc83e51bea00d4095876c806b001c5f983e517f60f6c6fa85ff00d20d8c043808302221b64437814704c9001e003804b006a1db41f18dc2806b012c7a5402da31a1242005c025005614a2004c94f1551001e1f184cb07be00ac0958d6e800b02c41528a6880070014004800307b241d2001c0050782010c00186ff0b65000e0018f77000e41ec23480431cf600d483c835b000a00dc1e0907f046e40cc44e86f30712102c7f88f1c800f00141ee8008800b010c73d800720ea244c005907d00860024002802d22321c0c2d94005800e41d40218009000a406c01a907900063ddc44e907b18fa11a40b2849d007a102c78e87f909b22e6c3d6805a807b000c0038f7720ea41ec234804302ca04ac490803520f2002c83e841f06b639ec01b83890f1e1d741fc85a509b606047f4400b80860024001849909120592003c0431cf6002401a907900063ddc44e907f0856001c7db88251e3a032c00583d520f6122483e841f015224ca005c0031eee010c73d8a610dfa46a40204007801243fc215907f02220d940218e7b000a406c0db8499091e00f4350800b000e219a005d07320fa002488e9081218e190436a856d00162f1c19e87ca8087001480d815b22de001480d80eb00063ddc83d907508d200d483c835b008600241ef80052036227483f83cf10fa3c7420583890f1e46a4494880720f90026002901b001200d483c907700063ddc44e81411cf6051483d898d07963c7448a91e30f3641d43858469096e3fc402d400980123edc01a907920ee011c48a80052036056c4ca907a808f000c7bb879b223201068ef907280133edc83b803520f2000c7bb8e7b006e242c48a879b0f3e4464382809f1bd9001600281a7006a41e40018f77019a41d402180410012011c1e083e707ba39ec83b80d100e61c0442e404780063ddc04580090082033400281a7006a41e40018f77008e41dc026885d009e46e40248832808f0024020803520f2001420f81a70102123c0168fb722320184023828c809f010400281a7006a41e4026913710b901260a4804e808f03444ac400980063ddc0c48fe9008e136c7a68008808f41ec01a9079000a033483a8081083e069c02080f51cf60d6c2d787d1250220241fc40418142000c7bb80cd20ea010c01a907900823edc0238e7b0092123c83b8833014501260e1800302d1011e023906b0092419c14c862321010126023906b00063ddc0c982771e39011e14890728083033483a80031eee00146f880471cf6010478e887d00063ddc076803520f2107c1e083df019e41da023d1190e06028406680a520e900f61ea83cd12ca41ea002d07d007a00d483c8005083a41dc24c800980060cc2002c03d20f6001447f8e7b01f20122002c115210241cc0d2907d006a41e404080031eee22740028e7b006e034408d82970012246a002c115210241cc83e80031eee227404b8065008e0a5c48d81bd0009019683e806520ee0184497409781aa260a023d07d022a420421d9073034a00d483c808100063ddc44e924b0dde010478e8083008e062404b8fe904ba06f406382a5056241aa08dc05f0235045608a80488237461c4d14115822a478c83a4115a0e60a7c0d2803d20f600d483c808100063ddc07a8e7b03261fca07cc3c110f903d602f83d101a2461c01d40cd80063ddc8f1808a807b41f4216803d0ab62274225408b83263c72026c0cd01a2256478e403d891241dc01a907900063ddc1e0848b122a00f47db4035806a406c026804980823c7201ed11b1be100d644e803511f23c7201ac03d02b6022c0249075007a39ec0658035091241f401691190e0602968f8907e806b39ec0249075007a000c7bb9077106600d437e87952352203c05288151bda2332067cde90e461e7c4074049809200f601e8f1d009b)) (q (ReplayFast.packedGroup 6 0x2bbc002870915da26ec036844d082504b60968d07026a25c403681330eae174435b413394fa04cc573812d059d04e610c9214826b04b409c813515ce1c842e08bb8826b04e45db8b87025a28243e582e5026a2ee42688e650b4602445da82090c0e08544928f1719c23c1a09cc12d141229f42e88b87115e01b45d585110d6e1d5c13787cb00da36cc2098bb8825b04b459e86b10f9618040998ae70cee22bc09a8bb90cce26b42828139172a14ac57a8ba117562efc29288e70dad04e653e813315ce04b459e81351772044c30086b1135a1414161806d177e3d9a09ac7cb002a485440b8bb714fa19545c341339b662edc5dc87cb0cde086434a88170cbe33345c3412d94fa04cc1868133025a1b443b187cb1b662b9c3b78335048207345da412d825a36cc0fa82bb0f720fbc43e8d1d061a34b2099c30f0f962ee40b78219117e433a096c9251411047e08a811b888e34dc43d88bd1f96180c00c842f05760cbc4bb81790766255208ac8bd085e1a0a083cff3044a010a00fc56b003d03ee06782bb0c0222f44bb8861039619e207ac5f51af1033e06787091569033e4e781230bee1a9c00a80cf156219c42b940cf8d9e273c09185f7156e1a94784841281972b5c57040a5814a032c07a8b6b01f62d9406791c70085033e06580f516d603ec5b28fd90ada029406784670a061e243cc40fb819e2b4c53585d304d103d61b180a48197033c53580a516ce0d8c06540cf814a033c1b18b6a819f033c10c80f51fe6041a067c21916ce19c434a88170fce03d402180fb03ea2d2403480ce81f7086434a881722b203d40218ee714d503d605288e901ea1e045b240f5814a13545b5821914d614ec5a440a58e122dac0528ff30086444400a859314d502965358d8716d62cec2eb80fb014a2d9c3388693102e2da432a8b48814b361c5b58b3b0bae03ec34c881722b229ac6c38b6b01ea15b403481f5014a1a2c59d85d705ba0b0432e8b5b020f1b3c5b68b4911922da2052cd8716d62cec2eb80fb01ea2b4c3398693102e456405240fb81f60c2c5b540fb895603ec56980f500d207d44268a6a81f703d403481f508aa19a447482190d1a04c44ea87d901f61aec46281e71faa29ac160855505ba11943ab83bb1042187c5b340fb8b5a1f8c346845511a63de446f802b05a6078417f830502f503d659d8b65169229ac07a8ad301f30e042fc85d503fe0c7445040f581ea2dac59d8b6516920e042fc8a6b0baa07fc2c387ef0eae0b8c0898947008503d65a48a6b064e2d92065cb6b0b9a2b4c065816313ed032e5b585cd11d2019406540f1865e0aec2af40cf92822d92065cb6b067a2d945b69215102e456456980a594d6025e79581f500d101166fb83c71bdd00e600a84de803b15a43ea40058cd217fc00287b106de0cbc220916a800b131c2ff8045012e0014221801d0071025e8b28590808b110c2ff800503a6158c28f9195008a163c8068977040d011622180050ade00e62b682ed1ea100461688044800b14d407880cb014a148c06780151662074c29980051e0620ec221806922e60efc29b85ff0892031c15586690aae235c8b181ad1996026c2ad80f5213a025c00880391781025e5fb887914a100e62b58011150a232c5084011802212c404b803910e903d64278b45012e3d12052ccfd0a6a03c459884430cd217fc82680cb000a155c46b8ccb0892026c29980cf0a46137c67387850c4e156c12380a501f215ac07a85e90ffa200489e873b01f62f142e7909a81f72ebc92186d1021207d4202896717e62f6c18940f997ea30dc5bd8a4f02e6173c5c540f58ad603d45a88bc513fa173c0488f4281eb090c50f859b1469001629985370bfe15b434484e70c2e001431340cb8a6617fc3348557019503c68268cfd0156021c1968083002e009c103806912de24ec4da88a717de21ba067c0cf0c0a17fc3138017004e03c43b2901c81e333f429a8017004e03c43b2806881e326a44e086071369033e59880ce81d715b47ec8059040e078486340cf8c0a3c0a066c1230c0e2b2a065c32f0c9102de5838a9d110e289a054c4dd14c502965a18bc3141e2a0c051c56b119502862b78594813f19942354097812e3cfc1e58e24812f0f241ea8e1e811719d43bf4079998a314a039c6691f3100260f18eda8007002400140619a16291c0fc8abe809f060c6af404983064162023c30901f5010e024804714462c0c0308c0522a6010c60185c9153207fc300804f230640ea021cb0300c2454c0238a2300860c34435800280c3010c1b18047144618040218c0715322e4c0308c0310e237ec33e80590fd5018658185d51961013e0248b0322a6399c02780438086302400a8ff3181601845ba404380e6300c54c80491606302403481f514b2173402140739812012419e406592ee07443834061980e17d45e4404d85761804197854311061a1c5638977037205b41424049808e25f451140479fe6011c60185fb03f6012460488570679012654c8047180617ec0248c0b0d4a3fcc6d980411605011e023836300c2011c12e8b930b9e301480e804d22e646dc6fc4061808e0974030860d009901860238db3160617fc8a99183009f0c34001404d9b6617fc33485a30ada407433e885b0909011e0248c0b1fe63024023821916ea17dc603404798122c0c023901d03ea) (q (ReplayFast.packedGroup 6 0x56c03e8015203a03d203ec07b02b601f403d815b000a32a40ca856d00fe261c86d891d2042132c3cc8617000e227a03fc15b0cde01fa07ac6950ce20652040c415032901fe425815a80fb1b3c654819480f7205c04080f50eaa01ec03f807d0a56047c449885f0bd607e4138411f8ff61d5403d807f15b221a42fd88f080fb1fec396811f15b201f403d81231522254208fc07d00f6224c548894481eb205c3e387fb02b603d408f833c81eb01f403f8961132224ac872863701e9047e0ad8015023e07d43fd87790fce2b640d181b50f7a337443487df08e221fa08fc05b02b502060ae8005023e056c2ff803f01020024034408182b60054040807f213500fe643803e83c7257419582751fa1057640b87c70e5a01f4040807b02ba080c2ff8005014a21dc10f832f009a240463d88e31f76078a10fc15b00d221243aa807b00fe07d413885f711e9080e40b815d102e1de403e807f06360b0481141fb800a047a0f1ca9111b905763bc807d00fe078c439815d10ed078e3bc8e8b22b2056c04b88ac836b048c74588f4835f37fc6508ad8833319845c7415b82b633f40ad81af03f626cc0ad8ad9100620043ad81e310da06640da88fb12ae1ac40aa41e395b2200c3a485f303c507ee3a985191271078e03d807f11e106d603e807b0e662a4445241af800a265a0ccce8b1149056e0ad81b50e1225b4283807d010201ec0d789bf03c6066439587c503f5078e0da815b0e1225b428381af137e01f404081c303c607ee275852316ad078e38488a50f921f3c89e875b1d1623ec19f88d5110e25dc43641af82b606d438488a50cca25b428386a900fa020463d87c5035e209a0dac7091301056e38488a51302144c4fa89bf0d4a01f403d8665036a21b40f186b70de2221439a873b12ae066c0ad848083c721b42fb89b2836b27d44df86a5036a14ac4ab41b580fa01ec44281af927217d44d9415b86f202040ad8938820312ac06d40e58d560cf206dc3090c55035e0fd833d043225e42fd8f09066d02562538253094500c628c9028804b0094342832f16ae14f42a385451f3e1e2c27d884303a2353a012c4c10d0a1ab4046802908aa19ac5d980d72242025436c8fad03ce009408c81170a9e124401840258a5a19ac34286ad08aa079c2608bbd00b20e842c581fd05b6040401280e502c1025626080d7012a0ae406d88251779035e34286ad011a00a422a866b0d8a180c7bc83a108f50256356832f01ae020c26086850052115433580d9077a0a0404a81e70c1200c4095811702c100c6335803105b61db47c841298c9a0fc419240efa4ea0a22046c32f08aa0e5c0468e8f0e96135c3628787057618a409484650f9a1b1419780ef18da184a077c32f01dd04a6362832f076e089c2ec80ef85ce0a22046c08d05921ee2046c38f072a11541cb832f011a3aac326408d811a0e5422a83970cd6201425e843301de04ac08b919b04fa462c73b81b507b60582077c6890d0a19fc33684bd086623bc197802901de07d41c7839506f211541cb8031030a078c7c48129175e252426f8203035e14dc43242038d1219fc26f8baf0d0a0e541bc8029065e06bc0e982b306a106be34f8b25188230b462b85e116e504a6477833d002a106c47685f105762182077cf9f0921024e01885a704a1023635786bb1aaa3a3a014c029006606bc4ea87e3086e023404983bb1bf227541dd868d08aa19ac0f38d470fbe1f4c23240938fc6275421b866b11be0efc35d8d16811b1f8c4ea8437026200a401981af0d1a115433580f3076e37e4126402993aa02341ec8028811b130409881af0d1a0cbc22a866b18fa11ec08c86c50d760a1c4c7808d19f62342014c7e313aa130401981af08aa1fa4014836511a244d41eb9014806706bc01988c5012604c426087d8812707740d78033118a1154039868d065e19ac4db8395097a362c09480ef027a419447b81b905de0d42019c0330d5e180c7534077812645dc03b41af92ee0b4c69b86311a6e0cbc18481af0c023eec18a40e985ba03ea01ac1290442087c2ff818f01d2037401a820301c61b3c34386ad0cd2189c3028bfb0cae00da101c6ad00b245cc4158555073d00d634386ad0cd20cbc01a87b304063eb42c5875905a20b3210fcac70d9e087c11242278ade0dda10fc21f19f22c32112d0150cb2370a110c0ab11e6112c094c6e51a6e34cc016400b8d6e3d9c3ab82c505c607e44fe40078d1a19a41dc81290f4215b481a800b02a2001c28482f705f202d43ed84a70d9e485a0fbc5670b9210f20f9c1b9067107b6352804083d70db431b816283bf14540ff81d98bf20e1427641cd8a0a11ec7f941bb8cca3bc20dbc403158106c60898a5c835b1a9c09f41ab8452089c119822d1ed506a635b87d5034b1d5c2d541a3824600546ff419385861f0c2ac418f91e63fe434d418b84321a520bdc567114207fc2e48d6c82f307fc17182fb09ca1daa0b6c9930bd90456002811482d317cc2094167840217ec39841659ffe0592005c019001505962fd881082c7145423741458a3205120a0c50b0281056e2fe888a82ab19ac57a403b87a200ea073c0e7100d05462ba84ba829b0b64665408d88be02320a4c15f0905051e28b81f6828b17f489d41418bea1042094c129204900be357802f230904fe32f87aa826b00140964133825a) (ReplayFast.packedGroup 6 0x2a0c57682c303de05bc09680bd03fe2f0c5c281c083df05bc0968a0f0bf62bb405e8ba700da2a0c5c6850b008105be57681fb1506283c05e8ba7000a2ec4283806d178617dc020401383de283c00981fb02dd004e0f78a0f03f607bc50780bd00262f1c0f98bb115062d0c5d3816d00522e6a0f9c12d150602f45d3815b171a142c0f941ef96862a0c05e8ba703de00145d8850702e6085c5e141ef950602f45d3812d0bf608040f740bd9506087c576821b000a2ec428980bd141e19940368b8d0bfa1d9c1618ce5141d087e10d80051762144c33280bd141e07e410f8b430e6217dc5e1421f817a283c036895d0f822e3210dc0bd141e04b403683871736115c28e8da70a322e3205ec0bd150507ce5a181ff0e6102f65e181fb025a2e342958b9b0f7602fc05e81130fda1fbc39e87571d45019e0338122804312c401041f193ea07443428dab0656183c34b878b03e501261048048832b435c86c84e3201d01960ca81fb00c900d600a8123006a32944e141df8d5225fa0cac01900cb17044bb85c10c020194197892d1ff2077a08ac50f1a9e045433c4151917e2962061c51d08ae45cc4158195018611f20a6c007166904de1de8e510036026407740af896612b45ff40358246274c2fb80af000a048c353801511da104c18c8035158902be0028513019d023e3548828809b080402640519ece18ec49e401980a205442ff880b029a01f401b86ad0cd21a1400c808f0e0e111c15f83ed00b220f2028c5ff0b2e34cc02880af0e0d01462ff85971a66163c32581f110561db402886690cae04dc8ec8151029a001422c84470f5e21520f8c6190d2d062e07d8c47147a092c05241518bfe1a148b786ad0cd2165c2c786571c1105362ff8d9f0d9e2462080c76d0b21038e2ff8591000a14b437140378d0a05342ff839b000a115401a8019011e1b3c38382bf0c4e181407186ad0cd2040401b414d8bfe1ab4334868508aa2ef41568596826f0154080c6ad163d035e5188d1f10463a6203ac61b0aed00862598042800f011c10c86990202086434c84ab242a001c06b8029004201d40f8402181ae001c10c86990956062c3389215078200845e089af0f01035e003802904321a64255818b0ce2485409b84b3029a008452680d718a1053609680d7142104de62180d7147d01d64c484b3123d008622a8751077223940a681370e2602e43c88548800f086434c84ab031619c433692150d1e312c1a38131000e0ee447281511eca0084322865308ba124c90b8b29016a241c03a90ef06d20fa20f8c309108e01a20efc63d117906de33581e7215a451423f41819dfe204a00cc68506562d5c3c989f50f16151c0c08681003101ee03d919c80c701ec03141b580f6333a0d6c07b05d1058e03d91d6829b086c2de411b870a07fc2fc81df0c7218ec2c28f5902c5028e195885b064101ae62b8c4103b62dca026c5fb0f4900460728011009a004c0358363185a2aac3008a3504022f6461b80a31556180451a8201186e1b148578fc91d1d028e35e8bfe80d70394008804d002610fc1b1896f185a1b3c26f8443143a028c31384470c0a186461b85f3155607fc08f87e50fde1c543ab84bf0da201ac58b4115a1f2353a051c4df1ebe0abc05184df186e17cc55581ff0b92047c3f787450eae08ec368841900d72d84343806b1105028e4b784fb03ee28d2032c61b056a189a026c04d0236001403283750442023a032c4471b561c1a026c669174e29e4367867b228e2e8c3028115174a28140518b3906561e4c0a6860e802301344878065002201a453c80110d9e2e8c338866903ea21345718245035d01360088015036a016c31781f502360dd4446896b0f5206b2008c1b5002a06dc19e8687158e1b3c0f8832f0576013400886010db507c606b857d139a1d0c51941b7802a016c0fa862f154e2f5c6159087044906d60028443002506be00a8695102e45643688b5f0caa2d1a0c8c19104e103960728c3b036a0d8c5d440e5955a06bc51b81b701ca30ba0dbc1b5175206dc00a82271802280c0db801514b22c640da8ba903e20b8c255875710421a54338825b000e30d20dbc1af03f228da0d7c015035e30bc10f8c010d4606da113c1130d460b8c1478d18844b17d409f421f836a02345d441af83fe06bc52c8c0100522c620dac1b50e1230ec2eb8699102e1f9c10f8c2f155a07fc6ff8c38843f1c2461d85d7036a1a6440b9159043e08940fa8f2b1559089638480691875087e3848c3b00d21c2461d85d7036a1a6440b9159155a07d43688b631632080e18482fc836b0c2c61d84b10bae12cc6008c2712620a6c556810906f206d419e8835005228da0dbc005184d06d60028c2e835f2ab40da8467035d06d61b18ba9036a36cc58c41b58baa07fc42c8c38835f3004556811314f630ec19e88a304320a3c26186950d6613cc40b41a3824607fc6294195a2e620ac0db415d885a1b820adc005129104a67cf85e48033462c0c08019025104e60028208823f17242f740f582122142040ca930122275a03fc5f70f3901f6002803480f7056c03d807d002a020403f8f63118502060ad801501ea01ec19e81af027202044dc40f580fa056c07a833d118619cc03d884a81eb01ec0ad813900fe07fc45480818d9e020203fc15b00f604e410c807d133a1b3c07a407d80f6)))) (q (q (ReplayFast.packedGroup 6 0x160c0088b61008a30b403e800501ca28742e58c36808b00ec26f8a35155617ec1008cd2807728d4555801104f22d8401d8005185a17ec10086d10ed21d8c10891ef186e090c8e481910e6100ee5b08aab143a00ec0b38c2c80772d8480e81f5186e17dc3984011808a00ec384804f00be2c5c6168bff0586018c612806f058600443528e490be630da037c0af07061852031c70917fe018c3848113162e225c3b4876b0e3a1cf40f58bd880c7110c030c5d50025017e027804500760cf45fe851702263d2435184b102c63082027c03b009e011419e8b1100af00540a8404f808a00ec3848b17185a013c616858300ae287461b88a1227a1a9c2f986e880af0034450876323de0aec300832f0a3e303461880e516c231c47b4404f8e122c5c1618a350402013c79587690e3a015c00984cf19c630da027c709146a2c5c50e82010bf63cac3b4871d009e1b3400880578baa41c461b4045807601140068709000a28740fd8a350bfe2c5c1fd80570a42235c59b804080af07ec51a83fb006e013e5c48040808b00ec03280e500b607d40fd804f109a001431788bb161e278c0228af2809f00140fd805b03ea0194072866f0d4a005452c8b01161e278c1da8b1480771c24555833d154e013c00280fb152e12bc4f481fb139a0194072803b1511013e00289e901f607ec4e6806501ca22345448045807612cc3c08012807717f482b4039870a1f52007cfd9203a07ec823400d801a01bc0ac804f0d860d42006c039001e1b04322800d0a02132c115400d809e1b0c0068d43001e013c22380570cd21c1c6a3883c8073003401c8085001e111c221815d00ea38ca01cc039010a003c006804f0d7e189c22382a902b900e600681bd008a190c31f80570b7e1b0433486470d86199c322805f0c0a0c840308c99190a00e4031800d0a46013c36186bf19020a0401d40638fbe2b041944061808a190c31f80570b7e013c33380611b6e37146be80398b4200e2030c057045a08e46c9405f809e1afc3134057809e1afc313800f088e003432382ab00ae021c0f4815d0ebd015e00682ab0c0a148c02786c30d7e04d41408057022213341a840579ae600ee33486670306019401d404580ae328c02281a680af013c35f862700ae371411b82311ab6170c6be4057809e1afc313823900c5011602786bf001e189c15583d907ba2614223800d086e10e449a403b90760182007c03b008a003a01dc03b0026003c1ea8056801f00ec02f8c79001e31dc09e8c8e80bf004c01d84ab023a017c64a812d1945017e01d84ab0cd218fc3358645001e129405e8c76807700ec64f80d1002603b4334866b00760e8c0278c8b190208d4651403b809e19a4335804500be03446de803b1bd50346244800c80bf004c1e9800d008a122470240458026011402f804f1b6e08cc0998d6a80bf004c1e6804f1b8a08cc0998d7280770d9464b805e801b0034334866b073a00ea02fc239046635ca01dc00d029600ec00983d3078e013c35f805f0c4e37dc031c22d0466364c2e18d7280bf013c6e2403b809e36d411c8dee801b01bc0a5804f001a00ec02783e107ba0f0470d80d31b6a36dc6d8835908460eb48ea805f01a2050c69e405f8366017c027896900c6366c17c8d1c81a7017c069816f084608e46f78de1101e06cc14880e082df08e46fb400d8c7e191424f863f0c8a128c027814b001a00ee6e082391c1500360a5803b00de00340a18d4c801b052c02786bf0c4e111c08882391a7a00340b78d7c80770f64027803b23c208e46da403b809e00ec6de82391c0900ee2a6803b0e061bd40c3414b8c7e19140a584a30296386c1ee804f0d7e189c651819f0b6a069e0b78c84833f328c3348667054d03b60768ca282c7110c009414b991e052c09e888e80c7013c0d9806302c60a446be4187834e218a0afc1b1160904d602786690d861afc0f0815e825b0f3c1e98c9e80af1b0436186bf002604b409a8057001e1dea0b7c04f046208bc645415f8c12082209ac6690cd60f641b5413380b219a433585d9074901be02786c30699011603780ed008904b61ea83d11bdd03b60768cc3193103b61e283cd192903863cf81ac812f0d2c4a5404f812e0c2404b8dd304320aec33486670412013a04bc6690576082433380971ba6357c00a8182812f0aec15f8187056e190c04b91a1018e04bc0cf87070cd2082436086c30cd61afc322834b14de262c7f9801301c200540108d731a1e38146a68de11c1a01843fb8ae502be0cec293877b194603b406881b481c3004c33482bb0412190c31f86670cd6060c09686230b761b4c070900d19020f4c6b3412d8cd2199c1094097812e19a415d82090cce188c2e084df0306354c6b9859f1aed02f602b836a812f0a8c7148775044501b65e88a9302ee2d42009c7090026025c05e81350cbe01b42bc833d000e205c5df86ec817b004c04b801500da1ad405e812d067a001c40b8133024605bc65a8a7682df0a740034133802602f463f812c817b001404bc963002605bc099865f00da025c00388170efa1bb204bc013025a005403680bd0ce623b434a881722b2025c2fb88870245025e04b89c682df04cc0fd812c8267004c32f806d067a001c40b881902661ba413385f3024613cc0148b988267004c63f82f0817b01940994013802605bc05e820282df) (q (ReplayFast.packedGroup 6 0x440078007102e197c28681df0086019402f8836801f0054007808d008600540078069072a019c248874b072a370c02a87b6802b010c00a856d00b617fc00790210f6a1e8200ac06500d62df402d80571fe6010c00a81fb00f201c404785f70a7d023e7f98b7d165a00540478b4f0a7d023e00a88ed1afe17f46a58afa80e32df400a807114a227ac6a589fa80e3053440e87251fe6023c03884631441023e4ff893713b501e600a8079143629340cb897a80f32df47f980150a7e065c175406b808607ec033c0430bfe01a4031c0090145016e02d804300ae3fcc032805f83f6001c40b91590cbe01a40fa81e30da22df441186ec80b7010c0fd8007102e015c7f980650cbe346c41b86ec80af0014021c5c1008625da024c8b50021010e0e985c1008604c418483ab03a2012400d82d321ce025c093809904fd0126021830900923fcc003881f0e82205c8ac81310386015c44c82c100b607d4150846101d1015e106805a8093019402181310d1a130401487e308aa06e483284a100b5010e0e9804300be02342e0404380be132c19e81c300ca010c02b8a9b14ba2afc25786732292236c40e85230a4a1c94008845d1fce2ae40328abf0b9a012202bc043067a015c0314049926e019a021c33d163603ec11e8042804b123448b4023861201da010cabd0046304408985171292008405d402380422dcc012801102e60124522802309a6268413e844300262fac73280911dea01ac1e78ef680d7389c41840258092291401184d3157a19940128c570d4a329c1bc885317d50126011802116e62af4162802518ae0cbc65c8309164a24c419a810911220b7c0b9876306660042018c51f065e055465c814907fd008e0188b25004a0084035801108ba2dcc62b83350cee008c55e80490a3a02b408481288093004c55e8021011e2dca018c023061200c415381dd009100c60188023002600845b98abd133201e4047cc1116fe2de40bb40798d5e1474083403186121a346208abd00422dcc0128c5700222aec0b681731a4a304422a8029098206dc0538fde804731042658023026200c41dc80f31bea117403c403180460c240988c41060200c403cc01106122af40108b73004a315c4cc817302da2aec6088d2508aa27541cb85a9118900c609883090602137c34684cb00422dcc55e802518ae340c069852305a613a4608860b0ec6437c6308c52804700940108b73157a315c5928677066a01ac008802309be08540c98109022602b4608402380422dcc0128c57164a0cd455e82c508ba132c7f386f701e500860108025006100860088abd0a1a00841d58b250586009462b86a502b63d9c724810912623042010cabd002214347c4802518ae2664620808f0b6e3044011811312ee070c0e580210f7e03143898b7e804b314c4cc853116e62af44fa80110a1a05cc5ab8535042e2914012852101c900c655e8031173a315c35280791822044c07e83ab01c103f6018812d19b101e6260851d08ae2af40188b9d18ae1a9435789031ef2042408b8949074e1cdc03c40e1a0522c9203cc32b0d4a26648148f67164a0b0407e807880630cac62b86a501c22af408e8cb906122c940188bea80f301e426f40e18a36038466c412d957a3e2462b86a517d6310428889490d6e1d5c070897d164a225c608851d011d04a6448924302d61d8c37d84fc8243199441340bb9a722dca047c4c1011e315c57c86a5148a0eac55e8b2519b20102047c45518ae16dc0088029011e2c9441c806b18a6318426f89770d1218b4010408f97d62af432a8c528047113c6298cd90176023c011816b19ba2c9433b86d70bbe1fc455e411d8212044c4208c10822308040b2400d801a42b2086c00d0929041e006872e8193003406440fd801a1e0a076c00d04b1039600688b081c3003461840d7801a3f52069c00d0fb5034600680fc819f003427c40c3801a0d8205ec00d11ad02de0068cfa815f00340f34075801a1b2a037c8512052383201bc00d025612742ee4035a48e367c68e821d040e02c419783bc80430cbc0e881cb0251003e02f8037001e017c0fd8015006e019400980050042197c5968693102e2074392806f01f6048c41f8e11006901be010801500ca2cb4349810719762074392881722b20054032865f016e01d403788ab154501d6584883f13c101be40e8725102e456400a8065042a23646bd888712e627ca01bc05f00de17fc40580370ada005407183f5081900de02f85ff00de00dc0348075001200540fa8b2d000a004c88382af0146030c5be862f01ae12cc05283af019e2dd451f826d189101d615f90dc80df07ec02f4063960a057c451405f80be0cf4032846d002a016c0fa8a5916461e34500813e80bf004c19e8a5d00be175c2e0800d00ca0cf455f921510320cbc30087b10022197c54684c91b31017e0328abf0bae1a9407d84b300be1604008852b15362a341bf84c906bd017e0328abf01f61a9433985db0219013e2fc86a50faa06940cc40458bf6048201dc3830025004602f8123009e00ec03280e5008a273400880fb0cde00145478aa68023152c027803b00ca039433786a50022086402f89e902462e0c0b485f7154e07ec4e6405f80be013c01d806501ca19bc45f81ae80bf0eac008404f9b66004201dc03b008b25f4008403b8022080c01d84df146a) (ReplayFast.packedGroup 6 0x3b943988080802f008c07e86c90052021401380170106424c1078d8700f6015c07981170ec1008e4a38022809f01dc02e40238116007c02780150246001c0c6802908aa075408c837901de369c03d802300b903be00a81230281022e02780150246001c7478311026a159c1bc8029023a007c077404f8052007c7c48007031a042400a814f1d1e0de418887e3026a148c0458111011e034c0ff804e811700a400f80310086022c007414f8d62053c074805c829f00a43588f89029e01ec02e414f802a007c00384550bf6080484c814e828300c40a0800e80bf044c02f415d82f601c2028c0510c663b8a032c66500ca1d320a7c10b0dd1019e033809100d1052e089804280c3110c7138cfd000a031c0038133027e08242fd8061073a02fc2c390550fda1fbc184873b0eae02a479581450189041e75b814f1ca5033e08380ce8283001c2b485f302961f5206ec00f0ad21aa400f87d50dd6037438f814082b719840d4415980c2001a026c0c501a601e4352804c80270f2c00941558b9e004a0a8c3d50025053625680128287136c2a4413789b6101a090c4db2315047e26d81848023140400841158a5e0042083c17d002103f628e801081f3146c00840bb88ba004201fc1fb007d0296698854880fb003c2fb80c70061017608388de80b7016c07f404ba0520382022c5590189007e08f80f900ba143400840198702004a00ac621003236cc4fa80110d52188400c86870d9e0d0409a800f002a001c7c485f3009601f407e80a500ce141c02281210c761c6405d801f205e43d207ec00f002a001c03e85f30d9e335c09a407d93ea00441a080fb0a0e012c310812900321a1c00a800f000e3b7c1f980ba809701f407e8ff90c42006400a8007001e1b3c09a89f500222b1c1a08713002600a402540fd865e363203ec621003201f431080191b66045407e40bb81a601a405d80c4822b188400c82bd065e24b40c740fd800e27d43678341001e04cc07e8f9d000e172409a40ef82661f52065c0af05b5006638480188177080436887690e6e032a032c2c505860192025c0bf0b8e02ea00cc6cf026a03bc0628069018e034c025801881df005407780f1818e04ca077c0070bf21b3c09a84f1000e17e436781350ace0d0407780fb015a14442e4841681df001c45086d100c90376062820101a500961f583f300221e8c01240d980f2010c08d806a818f180419780d91a6e0aec45e8fd70882112415480c7039e353c09b40bb91661fb439d873d0282039484880ba81b301640fd80d9017e001c15d8601001e016c2b488bd01e2441c302823f01ba17a466d87b880b30a4c1978d37057607ec300811501ba1ee407787290bb20164232411585760364300910681b322f40a1832f0576180421f844712ee036409b824f022a091a0a1c601088e22f430b8d370576077419781371a9e1a740a184cd0c9e0c8a010c07901c2076c0344007800e0082036c00700d9052e0038e3c8293001c0c54081800e0202054c0070151002e003800a819b001c066413f800e0c4a09ac00709bd04ce0038182825b001c5c84129800e444a093c0070e9d04960038256817f001c05f4123800e092208fc00719ed04760038cd8822f001c6f2410f800e3452085c007208903fe0038ce681fb001c50e40f9800e3cca079c007127503a600388a681cb001c5e840e1800e2bf2069c007143d03160038a928177001c5f140ad800e29c2053c00714c5028e0038aa08133001c5854097800e28aa047c00714a501ee003886e80f3001c5fc4071800e2cca035c007183d01a60038b5080cf001c4fe4065800e2b6a02fc00716b1015e00388fc8087001c5654033800e27b2018c00713ad003e003804316f600cc00880190246015c0038033002200c4623800f0032048c0218b7b18ba076c29c8029165d00c600380190c02048c0218b7b006600440b98057006214e202bc37b1c89010e02f80070246010c6238067021224c429c4043800e048c332800f208a00cc5d786f10e82015c62e80110a4a010c0c485528087001c0214057800e048c0198baf00ae0b0c007904500ca017c7b3405b800e016a033c00702b6010e0918033175e015c161800f008501960038123021214e449880070246017c00790450cca00cc5d7810b021e317402b8c471e3e453c00382c3001e317433b8665002241144d88c471e3e07140e386f90d6e0df441386d70ee21d5c19d87c51e56111463d8451084201ec0da81d705e9017e003801900b707ec4a44057800e0eac5974043a08a3d9a019c0070066048c5cf8c1b0032003c82281fb00422fd44a481ba806714ac00cc00719ce00cc60d801916f6048c162800f208a3922019c1230cca00640198007149e2dec007904517ea339c04886b710a61cd4260837908662ef426280108067001c28c8bf48033001c00c8c47000a001c0108123149e00646238bf50122058c00380f9070217545978fdb0fb900660038a4f0032257411f8123000e1994007904503f204945fa40198246001c59780070a962eb40078a4f208a339c020400f801e00560fd8018801f001c0d180210246003c00a8b7b0da21da438e811f0d9e137a00ac00702461b3c0f884df12ee05ec07f8b2e801f2524003c00f002a010c0198007008601a400a87910d5e003c021882b22e60602003c04303f6))) (q (ReplayFast.packedGroup 6 0x3c3c736905b025a02040a88178801b007400c801103ea3bec00a805b001a031c004401d8022031c09c8ff28033007c0638009018e04a40088015008600c40fa8efb00b639f4108808104e1004677d805b002a006400e8ff300861a9406380250de21cfc018800703ee04d40118d6301f6028c00880ad0afe02ec344812901da4102012c015003a010c352801901f6028c06380311fe63bec02d85ff203a04d400886f10dd202b439d8773116e029c016814d02620c042ca8379028a01b2011c0c70266407409a8015003a010c352801900623fcc77d805b0dd61cdc008800f025201fa008c0c70022007600c8ff31df6031c00a805b003a07e404786a5027e0024005401d8032031c004801d1ede00867f9805b0e62017a00ecd611fe6016c07a4019818e00540028061000e0064004801d008e046c070800f01b2034c0828068803b001407880c7098e0d4c0408f0a8033001407880611ede031c7ae812d1e15003609186b70eae003200bc00902450036368805f05c500260048005000e00541d580110cca000c1958061001a1aa400b80e101ca01e402282c3089e19dc3b186e70ad2003a00bc005000e00540018017012e00cc2278385028d005e354811d000e007c0018201002e18e416180390131005e003820100c2152c00f800303b20b840358099025a1da43b1876b0cee08443b787330c2209cc0ce819b03420354087817104be0bca004c05b00061ac400883ab0656006400a801f0046002464e800f0216001c09988510d7a005a004c00300220eac00c801f004e00740088025004e1b1400f866500420cac405802d00120c82013c01502150096001801f002200541d5801900460954352808f0026312c0fc80508047025c0f6806a804304cc422401d8082049a00cc01f0152038400a80710d4a00cc270913d00520b8a00bc11301c9004e0a5806a8023000c00f80130c0a005c00880eb2039004600a807d000e04cc0928010802f00540668134802701f400f80031df6005402186a5104e1c641958031001e004c09a81f7198a001c2ff880a8027007c00a807d0006028c00985ff00c64072009c00f000e04cc0088373007608fc1dc895d04c634ba006c0f9022a267a001cd870046000c0ac800c8023003c085801c801b361c0018059002a001c011801f001a0064026400d803e001c668800e8007000c5de84c1073617fc8cc8015000624c4011896701fa005c2c580e3001a1a248d08011028606e48a540118046000c49885ff2332259c07e80170d76115405784a3093e00dc0558010801b000c4b38023126217fc8cc839b01fa005c2c580e305da00340b080e7094d00360118003126217fc8cc839b12ce03f40068d87002e1aec00a812b025e009c0098015101a05fc30e8540802703f40e485ff23320bb409a858b01c607d4364839b002a02e40599117040a441c89582af02aa05240f2800f00420654083802500264342013c10d222e050a00bc015203a2fec1768571063e1f647a89117025e050a008c765220d000e0028015002200ac0ea858d0b16130402a8023001a115405e803501c6000c883886720ba02cc09e89a703ca029404a40039b0e008c01581d50022163405e858b00aa003401a8393005e00f4061813505da188c00140118022008c5f984770951004608c80f70056361c00780170ae21db40428010802f00ac00b81d5072604bc08c80f708aa009c0428905093600fc2a840279b0e003c015800d002e07541c981190276130400f86b101ee042401184550022009c16b8dcb012607f4039849b093a014c07f8135009204dc02780570d4e012c062405787e602447a08e2100263cf2027cd870062023c04f80d280231a9c0ea83931b0e115427a85e7010e03cc00883f3009e01ec301832f131d013e074866502e9005e00b86c7001a121c07b8101002e1b1c1cd8596802f005c006848701ee0e6c41640178bfe00ac00b80748057003422a86c50d9211e423a802b009e2c4c05086590ae2015c24388d080af45b4232404f805603dc23c86c90d8a003402a858f0cb2250c3b6402b88ea008c3ec802a807b003422a8689081a0344065402b88f21b142c740239b0e003422a808d097a005401187a7072a26dc841827b08a617fc8e381cd02121b242b2856f03ea0154004813501fe042c32680650055008e00a84bd08aa00f44728751037e008c498896701fa10fc0a14023807a1d4422a84bd11ca06fc1dc86891b0e001c330808d023a005407b813b072e110c32d83e9087e3ed41bc847901ba029401180cf0d2100f66c38015026a0034046811d000e04cc00f803d02ba1a9425e815b16ba01ba01ec133000e159c08e80150086172431a402b801e029c0188043015a033401e402983f200ca011c0850112008a006c7e313aa10dc18484c1008e036c00681d50d9203f41a78142801b130406d800d008e1f8c4ea8437075609f41848131072a0e6c1c980df208611e40278023816a029200bc6b90bc500366c3800d0056006c22a80230d7600a404e868d015e02dc07e895d023e015a006c0230052005c35d868d08aa0174105800d08c9017601180fd08aa017435d868d075613bc08f86df02422dbc08180d7060e03042d880c880bb00a402e80531eba2ef202ec02900af04cc011802901fa141402b8cdd00ce1c9a02bc11d02e6) (q (ReplayFast.packedGroup 2 0x147f9800d1df600540048001027e004c0038309015a02a4007c4ff001d0006063800d0016020400092111246027404d8fa5003602c4184821d0355002e00a80c7002e00240028ff31df6016c0054007818e04fc00281f900410016221801f000a031c00682090266001c03080bf073a3dc47ae815302ae) (ReplayFast.packedGroup 1 0x709000600140008109001500160068309018e00147f98efb002a010c01880a70012003c0564001818e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37927 : (runProg 6 (evenMask 217) (s37927,get4 s37927 0) p37927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h76 h78 h84 h90 h95 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s37927 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R Z7355 u28 28),(R u1 Z4 1)⟩,⟨Z882,(R Z5247 u102 102),Z882,Z882⟩,⟨(R Z1919 u102 102),Z5767,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6668 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4271 u90 90) u102 102),(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R (R Z5359 u90 90) u117 117),Z1124,Z1124⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z6814,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4419,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u95 95),Z5465,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2346,Z6188,Z2346,Z2346⟩,⟨Z3353,Z6940,Z3353,Z3353⟩⟩,⟨⟨(R Z647 u78 78),Z4667,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1724,(R Z5653 u102 102),Z1724,Z1724⟩,⟨Z2582,(R Z6409 u28 28),Z2582,Z2582⟩,⟨Z3596,Z7112,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R Z7424 u28 28),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5267 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z5817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2908 120),Z6725,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4300 u90 90) u117 117),(R (R Z7695 u28 28) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5380 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2237 107),Z6020,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6850 u95 95),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4516 u102 102),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1495 u95 95),Z5492,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6248,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3428,Z6967,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R Z4695 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u102 102),Z5681,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2623,(R Z6460 u95 95),Z2623,Z2623⟩,⟨Z3654,(R Z7168 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3934,(R Z7502 u28 28),(R u1 Z42 1)⟩,⟨Z1028,Z5298,Z1028,Z1028⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5841,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2950 121),(R Z6762 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4346,(R (R Z7768 u28 28) u116 116),(R u71 Z330 71)⟩,⟨Z1235,(R (R Z5408 u90 90) u117 117),Z1235,Z1235⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6064 u28 28),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 Z3205 126),Z6887,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4564,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1578 u32 32),(R Z5528 u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2441,(R Z6316 u95 95),Z2441,Z2441⟩,⟨Z3505,Z7023,Z3505,Z3505⟩⟩,⟨⟨(R Z754 u95 95),Z4732,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z6522,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3729,(R Z7251 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4232,(R Z7562 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5323 u90 90) u117 117),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5883,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6791 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4390,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),Z5444,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2308,Z6124,Z2308,Z2308⟩,⟨(R (R Z3260 u95 95) u128 128),Z6911,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z4627,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1677 1),Z5564,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u104 Z2498 104),(R Z6363 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3550,Z7070,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z5212,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1855 104),(R (R Z5734 u102 102) u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2732,(R (R Z6594 u95 95) u116 116),Z2732,Z2732⟩,⟨Z3763,Z7313,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R Z7364 u95 95),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5252,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5772,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2837,Z6700,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4276 u90 90),Z7620,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R (R Z5365 u90 90) u102 102),Z1128,Z1128⟩,⟨(R u107 Z2220 107),Z5984,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6823,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,Z4473,Z440,Z440⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5469 u117 117),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u62 Z2354 62),Z6208,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,Z6947,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z653 14),Z4672,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1734,(R Z5658 u102 102),Z1734,Z1734⟩,⟨Z2593,Z6420,Z2593,Z2593⟩,⟨Z3611,(R (R Z7128 u28 28) u95 95),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7444 u28 28) u95 95),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),(R Z5273 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5823,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2938 57),Z6733,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4311 u90 90),(R Z7728 u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2241 107),Z6030,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6865,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4530 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1499 u95 95),(R Z5499 u117 117),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2423 u43 43),Z6264,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3447,Z6976,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5686,Z1765,Z1765⟩,⟨Z2635,Z6480,Z2635,Z2635⟩,⟨Z3671,(R Z7178 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4199,(R Z7512 u28 28),(R u65 Z63 65)⟩,⟨Z1046,(R Z5303 u117 117),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5849 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2954 121),(R Z6769 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,Z4352,Z7800,Z334⟩,⟨(R u57 Z1245 57),(R (R Z5414 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2276 107),Z6080,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3209 126),(R Z6891 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4570,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 Z1646 96),(R Z5535 u102 102),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2451,Z6336,Z2451,Z2451⟩,⟨Z3519,Z7039,Z3519,Z3519⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5197 u90 90) u102 102),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1826,(R Z5710 u102 102),Z1826,Z1826⟩,⟨(R u20 Z2670 20),Z6532,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3737,Z7294,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4239 u117 117),Z7572,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5330 u90 90),Z1088,Z1088⟩,⟨Z2151,Z5906,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4396,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z2318,Z6142,Z2318,Z2318⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z598 76),Z4632,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1694 65),(R Z5568 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6372,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z7078,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),Z5217,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u116 116),(R (R Z5739 u102 102) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2741,Z6608,Z2741,Z2741⟩,⟨Z3778,(R Z7322 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3839,Z7399,(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5257,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),Z5777,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2850 u56 56),(R Z6712 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4290 u90 90),Z7637,(R u14 Z267 14)⟩,⟨(R u7 Z1137 7),(R (R (R Z5369 u90 90) u102 102) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2225 107),(R Z5992 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3079,Z6833,Z3079,Z3079⟩⟩,⟨⟨(R u14 Z458 14),Z4486,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1459,Z5482,Z1459,Z1459⟩,⟨(R u62 Z2362 62),(R Z6228 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,Z6953,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z661 14),(R Z4679 u117 117),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1741,Z5664,Z1741,Z1741⟩,⟨(R Z2608 u116 116),Z6440,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3633,(R Z7139 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7490,(R u65 Z34 65)⟩,⟨(R u20 Z980 20),Z5287,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2016 71),(R Z5828 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),Z6740,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R (R (R Z7739 u28 28) u95 95) u116 116),(R u71 Z321 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5398 u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2256,Z6038,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6872 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4535 u102 102),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1564,(R Z5505 u117 117),Z1564,Z1564⟩,⟨Z2430,Z6284,Z2430,Z2430⟩,⟨Z3455,(R (R Z6992 u28 28) u95 95),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z723 7),(R Z4713 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u43 43),Z5691,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2655,(R Z6498 u95 95),Z2655,Z2655⟩,⟨Z3679,Z7184,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4211 u102 102),(R Z7520 u116 116),(R u65 Z67 65)⟩,⟨Z1054,(R Z5309 u117 117),Z1054,Z1054⟩,⟨(R u57 Z2100 57),Z5856,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2958 121),Z6775,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4356 u117 117),(R Z7821 u116 116),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2280,Z6100,Z2280,Z2280⟩,⟨Z3229,Z6895,Z3229,Z3229⟩⟩,⟨⟨(R u76 Z585 76),(R Z4575 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5540 u102 102),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R Z2477 u64 64),Z6348,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3525,Z7055,Z3525,Z3525⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z5202 u90 90),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1833,(R Z5715 u102 102),Z1833,Z1833⟩,⟨Z2680,(R Z6556 u28 28),Z2680,Z2680⟩,⟨Z3752,Z7300,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4252,(R Z7586 u116 116),(R u20 Z160 20)⟩,⟨(R Z1101 u30 30),(R Z5338 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2162,Z5942,Z2162,Z2162⟩,⟨(R u57 Z3020 57),Z6802,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4405 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z5454 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2326,Z6160,Z2326,Z2326⟩,⟨Z3327,Z6925,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z606 14),Z4646,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1701 65),(R Z5573 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6392,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7087,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),Z5223,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5745 u102 102),Z1876,Z1876⟩,⟨Z2772,Z6628,Z2772,Z2772⟩,⟨Z3784,(R Z7333 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7412,(R u65 Z21 65)⟩,⟨Z958,(R Z5262 u102 102),Z958,Z958⟩,⟨(R Z1950 u40 40),Z5782,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 Z2859 120),Z6718,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4295 u90 90),(R Z7654 u95 95),(R (R Z295 u78 78) u102 102)⟩,⟨(R u7 Z1145 7),(R Z5375 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2233 107),Z6002,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6840 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4499 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1470 u30 30),Z5487,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6240,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3422,Z6959,Z3422,Z3422⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4688,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1754,(R Z5668 u117 117),Z1754,Z1754⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,⟨Z3645,(R Z7150 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7497,(R u1 Z38 1)⟩,⟨(R u20 Z989 20),Z5292,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2022 71),(R Z5834 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6745,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4332,(R (R Z7752 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R u96 Z1222 96),(R Z5403 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6048,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 Z3197 126),(R Z6883 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4547 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1569,Z5524,Z1569,Z1569⟩,⟨Z2437,Z6300,Z2437,Z2437⟩,⟨Z3471,(R Z7003 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z740 71),(R Z4719 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1799 107),Z5696,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2660 u116 116),Z6508,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,Z7221,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4226,(R (R Z7529 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R Z5317 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2117 121),(R Z5864 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6782,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4376,(R Z7849 u116 116),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z5427 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2287 76),Z6112,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3233 u64 64),Z6900,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4584,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1663 1),Z5549,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z6356,Z2484,Z2484⟩,⟨Z3533,(R Z7059 u95 95),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z817 1),(R Z5207 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1845 104),(R Z5730 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2722,(R Z6572 u95 95),Z2722,Z2722⟩,⟨Z3757,Z7307,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z194,(R Z4260 u90 90),(R Z7591 u28 28),Z194⟩,⟨Z1108,(R Z5355 u90 90),Z1108,Z1108⟩,⟨Z2180,Z5962,Z2180,Z2180⟩,⟨(R u57 Z3033 57),Z6807,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4414,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5459 u102 102),Z1375,Z1375⟩,⟨Z2339,Z6172,Z2339,Z2339⟩,⟨Z3339,Z6932,Z3339,Z3339⟩⟩,⟨⟨Z637,Z4655,Z637,Z637⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨Z2560,Z6400,Z2560,Z2560⟩,⟨Z3591,(R Z7098 u95 95),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z875 20),Z5229,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1893,(R Z5752 u102 102),Z1893,Z1893⟩,⟨(R u62 Z2789 62),(R Z6648 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3801,Z7346,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R Z7356 u28 28),(R u1 Z5 1)⟩,⟨Z897,Z5248,Z897,Z897⟩,⟨(R (R Z1920 u102 102) u117 117),Z5768,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4272 u90 90) u102 102),(R Z7599 u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z5361 u90 90),Z1125,Z1125⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨(R u121 Z3055 121),(R Z6816 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4420,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z5466,Z1391,Z1391⟩,⟨Z2347,Z6192,Z2347,Z2347⟩,⟨Z3355,Z6942,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u78 78),Z4668,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1726,(R Z5655 u102 102),Z1726,Z1726⟩,⟨Z2584,(R Z6411 u28 28),Z2584,Z2584⟩,⟨Z3608,Z7114,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7428,(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z5270,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z5818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6727,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4306 u90 90),(R Z7699 u95 95),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5381 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2238 107),(R Z6022 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3124,Z6856,Z3124,Z3124⟩⟩,⟨⟨(R (R Z516 u12 12) u43 43),(R Z4524 u102 102),(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R Z1496 u95 95),(R Z5495 u117 117),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3430,(R Z6969 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R Z4696 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z5682,Z1762,Z1762⟩,⟨Z2629,Z6464,Z2629,Z2629⟩,⟨Z3661,(R Z7170 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4192 u90 90),(R Z7503 u95 95),(R u1 Z44 1)⟩,⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5842,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2951 121),Z6764,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4347,(R (R Z7780 u95 95) u116 116),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5410 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2273 107),(R Z6068 u95 95),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3206 126),Z6888,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4566,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1579,Z5530,Z1579,Z1579⟩,⟨Z2443,Z6320,Z2443,Z2443⟩,⟨Z3512,(R Z7025 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z758,(R Z5193 u90 90),Z758,Z758⟩,⟨Z1820,(R Z5703 u117 117),Z1820,Z1820⟩,⟨Z2665,Z6524,Z2665,Z2665⟩,⟨Z3732,(R (R Z7255 u28 28) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4234,(R Z7566 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,(R Z5325 u90 90),Z1080,Z1080⟩,⟨(R u121 Z2126 121),Z5890,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6793,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4391,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5446,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z6128,Z2310,Z2310⟩,⟨(R (R Z3261 u95 95) u128 128),Z6917,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u76 Z595 76),Z4628,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1678 1),Z5565,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2503 u128 128),(R Z6364 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3563,(R Z7072 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z5214,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1857 104),(R Z5736 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2735,(R (R Z6596 u95 95) u116 116),Z2735,Z2735⟩,⟨Z3764,Z7314,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R Z7366 u95 95),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),Z5253,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z5773,Z1931,Z1931⟩,⟨Z2839,(R Z6702 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z247,(R Z4283 u90 90),(R Z7621 u116 116),Z247⟩,⟨Z1129,(R (R Z5366 u90 90) u102 102),Z1129,Z1129⟩,⟨(R u107 Z2222 107),Z5986,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3059 121),Z6825,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z446 14),Z4474,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u96 Z1427 96),Z5471,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u62 Z2356 62),Z6212,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z6949 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z654 14),Z4674,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1735,(R (R Z5659 u102 102) u117 117),Z1735,Z1735⟩,⟨Z2596,Z6424,Z2596,Z2596⟩,⟨Z3613,(R Z7131 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7447 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z974 20),Z5275,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5824 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2939 57),Z6734,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4313,(R Z7732 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5395 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z6031,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6867 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4531 u102 102),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5501,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R Z2426 u43 43),Z6268,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3451,Z6978,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),Z4706,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1768,Z5687,Z1768,Z1768⟩,⟨Z2637,Z6484,Z2637,Z2637⟩,⟨Z3674,(R Z7179 u95 95),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4200,(R Z7513 u95 95),(R u65 Z64 65)⟩,⟨Z1047,Z5305,Z1047,Z1047⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5852,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u121 Z2955 121),(R Z6770 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4353 u117 117),(R Z7801 u116 116),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5417 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6092,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6892 u95 95),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4571,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 Z1649 96),(R Z5536 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,Z6340,Z2454,Z2454⟩,⟨Z3521,Z7047,Z3521,Z3521⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z5198 u90 90),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1827,(R Z5711 u102 102),Z1827,Z1827⟩,⟨Z2674,(R (R Z6536 u28 28) u95 95),Z2674,Z2674⟩,⟨Z3738,Z7295,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4240 u117 117),(R Z7578 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,(R Z5333 u90 90),Z1095,Z1095⟩,⟨Z2157,Z5910,Z2157,Z2157⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6797 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,Z4400,Z387,Z387⟩,⟨Z1358,(R Z5450 u117 117),Z1358,Z1358⟩,⟨Z2319,Z6144,Z2319,Z2319⟩,⟨Z3323,Z6921,Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z4636 u117 117),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6374,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z7082,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),(R Z5218 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5741 u102 102),Z1871,Z1871⟩,⟨Z2743,Z6614,Z2743,Z2743⟩,⟨Z3780,Z7325,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7401 u28 28),(R u1 Z18 1)⟩,⟨Z917,(R Z5258 u102 102),Z917,Z917⟩,⟨(R Z1946 u40 40),Z5778,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2856 120),Z6713,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z270,(R Z4291 u90 90),(R Z7646 u28 28),Z270⟩,⟨(R u7 Z1139 7),(R (R Z5371 u90 90) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2226 107),(R Z5996 u95 95),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3092 u64 64),Z6835,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4492,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1461,Z5483,Z1461,Z1461⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6232,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3388,Z6956,Z3388,Z3388⟩⟩,⟨⟨(R u14 Z663 14),(R Z4680 u117 117),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1746,Z5665,Z1746,Z1746⟩,⟨(R Z2610 u116 116),(R Z6442 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3641,(R Z7141 u95 95),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7491 u28 28),Z35⟩,⟨(R u20 Z982 20),(R Z5288 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2018 71),Z5830,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),Z6741,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4324,(R Z7741 u28 28),(R u71 Z322 71)⟩,⟨(R u96 Z1210 96),(R (R Z5399 u90 90) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2259,Z6040,Z2259,Z2259⟩,⟨(R u62 Z3181 62),Z6873,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4539 u102 102) u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1565,Z5508,Z1565,Z1565⟩,⟨(R u107 Z2432 107),(R Z6288 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3456,(R Z6995 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R Z4715 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),Z5692,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,(R Z6500 u95 95),Z2657,Z2657⟩,⟨Z3707,Z7196,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4212 u102 102),Z7521,(R u65 Z68 65)⟩,⟨Z1070,Z5312,Z1070,Z1070⟩,⟨(R u57 Z2102 57),(R Z5858 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2959 121),(R Z6777 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4362,Z7827,(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2281 76),Z6104,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3230,Z6897,Z3230,Z3230⟩⟩,⟨⟨(R u76 Z586 76),(R Z4576 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5541 u102 102),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6350,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3527,Z7056,Z3527,Z3527⟩⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z5203 u90 90),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1834,(R Z5716 u102 102),Z1834,Z1834⟩,⟨(R u20 Z2681 20),(R (R Z6562 u28 28) u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3753,Z7301,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4255 u90 90),(R (R Z7588 u28 28) u95 95),(R Z163 u12 12)⟩,⟨(R Z1102 u30 30),(R Z5339 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2171,Z5950,Z2171,Z2171⟩,⟨(R u57 Z3022 57),(R Z6804 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4406 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1364 u28 28),(R Z5456 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,(R Z6162 u116 116),Z2330,Z2330⟩,⟨Z3328,Z6926,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z609 14),Z4648,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1703 65),Z5575,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6394 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7091,Z3575,Z3575⟩⟩,⟨⟨Z859,(R Z5224 u102 102),Z859,Z859⟩,⟨Z1879,(R Z5746 u102 102),Z1879,Z1879⟩,⟨(R u62 Z2777 62),Z6632,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3787,Z7337,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7413 u28 28),(R u65 Z22 65)⟩,⟨Z961,(R Z5263 u102 102),Z961,Z961⟩,⟨Z1977,(R Z5784 u117 117),Z1977,Z1977⟩,⟨(R u120 Z2860 120),Z6719,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4296 u90 90),(R Z7676 u116 116),(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1146 7),(R Z5376 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2234 107),Z6004,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6841 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4506,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),Z5488,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2377 126),Z6244,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z6960,Z3424,Z3424⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4690,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1758,Z5670,Z1758,Z1758⟩,⟨Z2618,Z6450,Z2618,Z2618⟩,⟨Z3647,Z7154,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7499 u116 116),(R u1 Z39 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5294 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2023 71),Z5837,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z6746 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4340,(R Z7753 u28 28),(R u71 Z327 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z5404 u90 90) u117 117),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u107 Z2269 107),Z6052,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3198 126),Z6884,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4548 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1571,Z5525,Z1571,Z1571⟩,⟨(R u107 Z2438 107),Z6304,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3472,(R Z7005 u95 95),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R Z4720 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1805 107),Z5697,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2661 u116 116),Z6512,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3715,(R Z7228 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z87,Z4228,Z7542,Z87⟩,⟨(R Z1075 u117 117),(R Z5320 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5865 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6786,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4380 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),Z5429,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨(R Z3234 u64 64),Z6901,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4586,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1666 1),Z5559,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2485 104),Z6358,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3534,Z7062,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),Z5208,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R Z5731 u102 102),Z1848,Z1848⟩,⟨Z2723,(R Z6576 u95 95),Z2723,Z2723⟩,⟨Z3759,Z7308,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u90 90),(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R Z5356 u90 90),Z1113,Z1113⟩,⟨Z2183,Z5964,Z2183,Z2183⟩,⟨(R u121 Z3045 121),(R Z6808 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4415,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R (R Z5460 u102 102) u117 117),Z1376,Z1376⟩,⟨Z2342,Z6176,Z2342,Z2342⟩,⟨Z3341,Z6933,Z3341,Z3341⟩⟩,⟨⟨Z641,(R Z4658 u117 117),Z641,Z641⟩,⟨Z1718,(R Z5582 u117 117),Z1718,Z1718⟩,⟨Z2576,Z6404,Z2576,Z2576⟩,⟨Z3593,Z7101,Z3593,Z3593⟩⟩,⟨⟨(R u20 Z877 20),(R Z5231 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1894,Z5761,Z1894,Z1894⟩,⟨(R u62 Z2790 62),Z6652,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,Z7347,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R Z7358 u28 28),(R u1 Z7 1)⟩,⟨Z909,Z5250,Z909,Z909⟩,⟨(R (R Z1921 u102 102) u117 117),Z5769,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2825,(R Z6694 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4274 u90 90),Z7614,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5362 u90 90),Z1126,Z1126⟩,⟨(R u107 Z2217 107),Z5978,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6817,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4469 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u95 95),Z5467,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,(R Z6196 u28 28),Z2348,Z2348⟩,⟨Z3359,(R Z6944 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z650 u78 78),Z4670,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1729,(R Z5656 u102 102),Z1729,Z1729⟩,⟨Z2585,(R Z6412 u28 28),Z2585,Z2585⟩,⟨Z3609,Z7122,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7438,(R u65 Z28 65)⟩,⟨Z969,Z5271,Z969,Z969⟩,⟨(R u7 Z1996 7),Z5821,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6729 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4307 u90 90),(R Z7701 u95 95),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5390 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2239 107),(R Z6024 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6859,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4526 u102 102),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1497 u95 95),Z5497,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2404,(R Z6256 u28 28),Z2404,Z2404⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u102 102),(R Z5683 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2632,Z6468,Z2632,Z2632⟩,⟨Z3663,Z7173,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4194,Z7506,(R u1 Z45 1)⟩,⟨Z1041,Z5301,Z1041,Z1041⟩,⟨(R u104 Z2074 104),Z5846,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2952 121),Z6766,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4348,(R (R Z7792 u95 95) u116 116),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5411 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2274 107),Z6072,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3207 126),Z6889,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4567,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u96 Z1643 96),Z5531,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u107 Z2444 107),Z6324,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3515,(R Z7032 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u14 Z762 14),(R Z5194 u90 90),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1821,(R Z5704 u117 117),Z1821,Z1821⟩,⟨Z2668,(R Z6526 u116 116),Z2668,Z2668⟩,⟨Z3733,(R Z7259 u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,Z7567,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5326 u90 90),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6794,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4392,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨Z2313,(R Z6134 u95 95),Z2313,Z2313⟩,⟨Z3317,Z6918,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z596 76),Z4630,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6368 u95 95),Z2507,Z2507⟩,⟨Z3564,(R Z7073 u95 95),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),Z5215,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1859,(R Z5737 u102 102),Z1859,Z1859⟩,⟨Z2738,(R Z6600 u95 95),Z2738,Z2738⟩,⟨Z3775,Z7320,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7386 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5254 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1934,Z5774,Z1934,Z1934⟩,⟨Z2842,(R Z6704 u116 116),Z2842,Z2842⟩⟩,⟨⟨Z259,(R Z4284 u90 90),(R Z7628 u116 116),Z259⟩,⟨(R u7 Z1132 7),(R (R Z5367 u90 90) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2223 107),Z5988,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u14 Z447 14),Z4475,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5472,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6224,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3384,(R Z6950 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z656 14),Z4675,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1736,(R Z5661 u102 102),Z1736,Z1736⟩,⟨Z2605,Z6428,Z2605,Z2605⟩,⟨Z3620,(R Z7133 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7455 u95 95),(R u65 Z32 65)⟩,⟨(R u20 Z976 20),Z5276,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5826,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2940 57),Z6735,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4315,(R (R Z7735 u28 28) u95 95),(R u71 Z319 71)⟩,⟨(R Z1177 u95 95),(R Z5396 u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2253,Z6032,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6868,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4532 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1535 126),Z5502,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2427 u43 43),Z6272,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3452,(R Z6983 u95 95),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),Z4707,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),Z5688,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2638,(R Z6488 u116 116),Z2638,Z2638⟩,⟨Z3675,Z7181,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4205,Z7516,(R u65 Z65 65)⟩,⟨Z1049,Z5306,Z1049,Z1049⟩,⟨Z2083,(R Z5853 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6772,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4354 u117 117),Z7812,(R u7 Z336 7)⟩,⟨(R u57 Z1253 57),Z5419,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6094 u116 116),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3211,Z6893,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z583 76),Z4572,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5537 u102 102),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2461,(R Z6342 u116 116),Z2461,Z2461⟩,⟨Z3522,Z7053,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z791 76),(R Z5200 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1828,(R Z5712 u102 102),Z1828,Z1828⟩,⟨(R u20 Z2675 20),(R Z6538 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3739,(R Z7297 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4247,Z7582,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5334 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2159,(R Z5918 u95 95),Z2159,Z2159⟩,⟨Z3018,Z6798,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z4403,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,Z5452,Z1359,Z1359⟩,⟨Z2320,Z6148,Z2320,Z2320⟩,⟨Z3325,(R Z6922 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z603 14),Z4643,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u65 Z1698 65),Z5571,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6376,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7084,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),Z5220,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,(R Z5742 u102 102),Z1873,Z1873⟩,⟨Z2744,Z6620,Z2744,Z2744⟩,⟨Z3782,Z7326,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,Z7405,(R u65 Z19 65)⟩,⟨(R u20 Z926 20),(R Z5260 u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1948 u40 40),(R Z5779 u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2857 120),Z6715,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z285,(R Z4292 u90 90),(R Z7648 u28 28),Z285⟩,⟨(R u7 Z1141 7),(R (R Z5372 u90 90) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2228 107),Z5998,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6837 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4494,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1464,(R Z5484 u117 117),Z1464,Z1464⟩,⟨(R u62 Z2365 62),Z6234,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,(R Z6957 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z674 14),Z4686,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1752,Z5666,Z1752,Z1752⟩,⟨Z2611,(R Z6444 u116 116),Z2611,Z2611⟩,⟨Z3642,Z7145,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7492 u95 95),(R u1 Z36 1)⟩,⟨(R u20 Z983 20),Z5290,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2019 71),Z5831,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z6742,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4326 u102 102),(R (R Z7746 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R Z5401 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6042,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u62 Z3191 62),(R Z6879 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4540 u102 102) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1566,(R Z5521 u102 102),Z1566,Z1566⟩,⟨(R u107 Z2433 107),Z6292,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3458,(R Z6997 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),(R Z4716 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1791 u43 43),Z5693,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,Z6502,Z2658,Z2658⟩,⟨Z3708,Z7203,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R Z7523 u28 28),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z5315 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5859 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),Z6780,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4363,(R Z7828 u116 116),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2282,Z6106,Z2282,Z2282⟩,⟨Z3231,Z6898,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z587 76),Z4582,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5544,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6352,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3528,Z7057,Z3528,Z3528⟩⟩,⟨⟨Z811,(R (R Z5204 u90 90) u117 117),Z811,Z811⟩,⟨Z1838,(R Z5725 u102 102),Z1838,Z1838⟩,⟨(R u20 Z2682 20),(R (R Z6564 u28 28) u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3754,Z7303,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4256 u90 90),(R Z7589 u28 28),(R u76 Z182 76)⟩,⟨Z1103,(R (R Z5352 u90 90) u102 102),Z1103,Z1103⟩,⟨Z2175,Z5956,Z2175,Z2175⟩,⟨(R u57 Z3029 57),Z6805,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4407 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),(R Z5457 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,(R Z6164 u116 116),Z2334,Z2334⟩,⟨Z3331,Z6928,Z3331,Z3331⟩⟩,⟨⟨Z615,Z4650,Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5577 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6396 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7096,Z3579,Z3579⟩⟩,⟨⟨Z864,Z5227,Z864,Z864⟩,⟨Z1885,(R (R Z5748 u102 102) u117 117),Z1885,Z1885⟩,⟨(R u62 Z2780 62),Z6644,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3789,Z7339,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z7417,(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z5264 u102 102) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5785 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2877 u117 117),Z6720,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4298 u90 90) u117 117),(R Z7683 u116 116),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1148 7),(R Z5377 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2235 107),Z6008,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6842 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4511,Z493,Z493⟩,⟨Z1481,Z5489,Z1481,Z1481⟩,⟨(R u126 Z2380 126),Z6245,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,(R Z6961 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4691,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1759 u102 102),Z5671,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2619,Z6452,Z2619,Z2619⟩,⟨Z3649,Z7155,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7500,(R u1 Z40 1)⟩,⟨(R (R u20 Z995 20) u28 28),Z5296,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u104 Z2061 104),Z5838,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2948 57),Z6748,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4342,(R (R Z7757 u28 28) u116 116),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),(R Z5406 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2270 107),Z6056,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3199 126),Z6885,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4552 u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1574 u32 32),Z5526,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2439 107),Z6306,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3501,Z7016,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),Z4730,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),(R Z5698 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2662 u116 116),Z6518,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3725,Z7232,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z88,Z4230,(R Z7550 u116 116),Z88⟩,⟨Z1076,(R Z5321 u90 90),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5871 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2964 121),Z6787,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4383,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5430,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2299,Z6118,Z2299,Z2299⟩,⟨(R Z3258 u128 128),Z6903,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u76 Z591 76),Z4588,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1672 1),Z5561,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2489 104),Z6360,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3545,Z7064,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z828 1),Z5210,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1849 104),(R Z5732 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2729,(R Z6580 u95 95),Z2729,Z2729⟩,⟨Z3760,Z7309,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4267 u90 90),(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5357 u90 90),Z1114,Z1114⟩,⟨Z2185,Z5968,Z2185,Z2185⟩,⟨(R u121 Z3046 121),Z6811,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4416,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u95 95),(R Z5462 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,Z6180,Z2344,Z2344⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩,⟨⟨Z644,(R Z4660 u117 117),Z644,Z644⟩,⟨Z1720,(R Z5583 u117 117),Z1720,Z1720⟩,⟨Z2579,Z6406,Z2579,Z2579⟩,⟨Z3594,Z7103,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z878 20),Z5233,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1895,Z5762,Z1895,Z1895⟩,⟨(R u62 Z2792 62),Z6660,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3805,(R (R Z7353 u28 28) u95 95),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R (R Z7360 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5251,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5770 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2836,(R Z6696 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4275 u90 90),(R Z7616 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5363 u90 90) u102 102),Z1127,Z1127⟩,⟨(R u107 Z2219 107),Z5980,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3057 121),Z6818,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,(R Z4471 u102 102),Z436,Z436⟩,⟨(R Z1393 u95 95),Z5468,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2351 62),(R Z6200 u95 95),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,Z6946,Z3372,Z3372⟩⟩,⟨⟨Z651,Z4671,Z651,Z651⟩,⟨Z1731,(R Z5657 u102 102),Z1731,Z1731⟩,⟨Z2586,(R Z6416 u95 95),Z2586,Z2586⟩,⟨Z3610,(R Z7126 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7442 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z971 20),Z5272,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1997 7),Z5822,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6732,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4308 u90 90),(R Z7716 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5391 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2240 107),Z6028,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6861 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4528 u102 102),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1498,Z5498,Z1498,Z1498⟩,⟨Z2409,(R Z6260 u95 95),Z2409,Z2409⟩,⟨Z3445,(R Z6973 u95 95),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),Z4703,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u102 102),Z5685,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2634,Z6472,Z2634,Z2634⟩,⟨Z3665,Z7174,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4196,(R Z7510 u116 116),(R u65 Z62 65)⟩,⟨Z1044,Z5302,Z1044,Z1044⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5848 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2953 121),Z6767,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4350,Z7799,(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),(R (R Z5413 u90 90) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6076,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 Z3208 126),Z6890,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4568,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 Z1644 96),(R Z5534 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u107 Z2446 107),Z6328,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z773 14),(R Z5196 u90 90),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1822,Z5707,Z1822,Z1822⟩,⟨Z2669,(R Z6528 u116 116),Z2669,Z2669⟩,⟨Z3735,(R Z7276 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4236,(R Z7568 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1086,(R Z5328 u90 90),Z1086,Z1086⟩,⟨Z2136,Z5898,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6795,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4394,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1352,Z5448,Z1352,Z1352⟩,⟨Z2316,(R Z6136 u95 95),Z2316,Z2316⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z597 76),Z4631,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6370,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z7076,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),Z5216,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1862 104),(R Z5738 u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2740,Z6602,Z2740,Z2740⟩,⟨Z3776,Z7321,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R Z7393 u116 116),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),Z5256,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1943,(R Z5775 u117 117),Z1943,Z1943⟩,⟨(R Z2848 u56 56),Z6708,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4288 u90 90),(R Z7632 u116 116),(R u14 Z261 14)⟩,⟨(R u7 Z1135 7),(R (R Z5368 u90 90) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2224 107),(R Z5990 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3071,Z6832,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z457 14),Z4484,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1447,Z5481,Z1447,Z1447⟩,⟨(R u62 Z2360 62),(R Z6226 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z6951,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z657 14),Z4676,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1740,(R Z5662 u102 102),Z1740,Z1740⟩,⟨(R Z2607 u116 116),Z6436,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3632,(R Z7138 u95 95),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7489,(R u65 Z33 65)⟩,⟨(R u20 Z977 20),Z5285,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5827,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2941 57),Z6737,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4316,(R (R Z7737 u28 28) u95 95),(R u71 Z320 71)⟩,⟨Z1182,(R Z5397 u90 90),Z1182,Z1182⟩,⟨Z2254,Z6036,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6871,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4534 u102 102),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5504 u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u107 Z2428 107),Z6280,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3454,(R Z6990 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),Z4708,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z5689 u117 117),Z1788,Z1788⟩,⟨Z2652,Z6492,Z2652,Z2652⟩,⟨Z3677,Z7182,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4208,Z7518,(R u65 Z66 65)⟩,⟨Z1051,(R Z5308 u117 117),Z1051,Z1051⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6773,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4355 u117 117),(R Z7813 u116 116),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R Z5420 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2279,(R Z6096 u116 116),Z2279,Z2279⟩,⟨Z3228,Z6894,Z3228,Z3228⟩⟩,⟨⟨(R u76 Z584 76),(R Z4574 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5538 u102 102) u117 117),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6344 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3524,Z7054,Z3524,Z3524⟩⟩,⟨⟨(R u96 Z794 96),(R Z5201 u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1832,(R (R Z5713 u102 102) u117 117),Z1832,Z1832⟩,⟨(R u20 Z2676 20),(R Z6548 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3741,(R Z7298 u95 95),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4248,Z7584,Z141⟩,⟨(R Z1100 u30 30),(R (R Z5336 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2161,Z5930,Z2161,Z2161⟩,⟨(R u57 Z3019 57),Z6800,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1360,Z5453,Z1360,Z1360⟩,⟨Z2325,Z6158,Z2325,Z2325⟩,⟨Z3326,(R Z6923 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z605 14),Z4644,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1700 65),Z5572,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6380,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R Z7085 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),Z5221,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1874,(R (R Z5743 u102 102) u117 117),Z1874,Z1874⟩,⟨Z2745,(R Z6622 u116 116),Z2745,Z2745⟩,⟨Z3783,Z7332,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7411,(R u65 Z20 65)⟩,⟨Z943,(R Z5261 u102 102),Z943,Z943⟩,⟨Z1949,Z5781,Z1949,Z1949⟩,⟨(R u120 Z2858 120),Z6716,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4294 u90 90),(R (R Z7650 u28 28) u116 116),(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5374 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2232 107),Z6000,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6838,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4495,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1469 u30 30),Z5486,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6236,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3413,Z6958,Z3413,Z3413⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4687,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1753,Z5667,Z1753,Z1753⟩,⟨(R Z2612 u116 116),Z6446,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3644,Z7148,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7495,(R u1 Z37 1)⟩,⟨(R u20 Z986 20),Z5291,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2021 71),(R Z5833 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6744,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4328 u102 102),(R Z7751 u28 28),(R u71 Z325 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5402 u90 90),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6044,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6881 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4546 u102 102),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1568,Z5522,Z1568,Z1568⟩,⟨(R u107 Z2434 107),Z6296,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,(R (R Z6999 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R Z4718 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1793 107),(R Z5694 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2659,Z6506,Z2659,Z2659⟩,⟨Z3710,(R Z7217 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R Z7525 u28 28),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R (R Z5316 u90 90) u102 102),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2115 121),Z5862,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6781,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4364,(R Z7838 u116 116),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2283 76),Z6108,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3232 u64 64),(R Z6899 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4583,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1659,(R Z5547 u117 117),Z1659,Z1659⟩,⟨(R u104 Z2482 104),Z6354,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3531,(R Z7058 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z5206 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u40 40),(R Z5726 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u20 Z2686 20),(R Z6568 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3756,(R Z7305 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4259 u90 90),(R Z7590 u28 28),(R Z190 u84 84)⟩,⟨Z1105,(R Z5353 u90 90),Z1105,Z1105⟩,⟨Z2177,Z5958,Z2177,Z2177⟩,⟨(R u57 Z3031 57),Z6806,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4408 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5458 u102 102),Z1369,Z1369⟩,⟨Z2336,Z6168,Z2336,Z2336⟩,⟨Z3333,(R Z6930 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z625,Z4654,Z625,Z625⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨(R Z2556 u117 117),Z6398,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,(R Z7097 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z866 20),Z5228,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1888,(R (R Z5749 u102 102) u117 117),Z1888,Z1888⟩,⟨(R u62 Z2781 62),(R Z6646 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3792,(R Z7341 u116 116),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R Z7421 u116 116),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5266 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6724,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4299 u90 90) u117 117),(R Z7691 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2236 107),Z6014,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3120 u128 128),(R (R Z6846 u28 28) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4512,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1490,(R Z5490 u117 117),Z1490,Z1490⟩,⟨(R u126 Z2386 126),Z6246,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩,⟨⟨Z705,Z4692,Z705,Z705⟩,⟨(R Z1760 u102 102),Z5680,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2620,(R Z6456 u28 28),Z2620,Z2620⟩,⟨Z3651,(R Z7156 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3914,Z7501,(R u1 Z41 1)⟩,⟨Z1023,Z5297,Z1023,Z1023⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5839 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2949 121),Z6758,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4344,(R (R Z7764 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5407 u90 90),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u107 Z2271 107),Z6060,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3204 126),Z6886,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4560,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1577 u32 32),Z5527,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u107 Z2440 107),Z6308,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3503,(R Z7020 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),Z4731,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R Z2663 u116 116),Z6520,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3727,Z7242,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4231,(R Z7555 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5322 u90 90),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5878,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6789,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4384,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5443 u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2304,Z6120,Z2304,Z2304⟩,⟨(R (R Z3259 u95 95) u128 128),Z6905,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4624,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1674 1),(R Z5562 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u104 Z2495 104),(R Z6362 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3546,Z7069,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z830 1),(R Z5211 u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1851 104),(R Z5733 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2731,(R Z6592 u95 95),Z2731,Z2731⟩,⟨Z3762,(R Z7310 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4270 u90 90) u102 102),(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5358 u90 90),Z1123,Z1123⟩,⟨Z2186,Z5972,Z2186,Z2186⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6812,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4418,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u95 95),(R Z5463 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,Z6184,Z2345,Z2345⟩,⟨Z3352,(R Z6937 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R Z646 u78 78),Z4666,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1723,Z5586,Z1723,Z1723⟩,⟨Z2581,Z6408,Z2581,Z2581⟩,⟨Z3595,(R Z7105 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u20 Z879 20),Z5234,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1897,Z5766,Z1897,Z1897⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6664,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3806,(R Z7354 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37927 ok37927)
