import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31943 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123158187999243) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 123158188621920) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079633) (lf 134702523547656) (lf 16175079633) (lf 16175079633)) (node (lf 1117028512710705334) (lf 7231862348601457147924) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1269899) (lf 123152416636939) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 918834386655871030) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1103486373450989606) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 936849887629803542) (lf 3195179) (lf 3195179))) (node (node (lf 12013723795) (lf 136352328024184) (lf 12013723795) (lf 12013723795)) (node (lf 6644392003) (lf 1117015865776078944) (lf 6644392003) (lf 6644392003)) (node (lf 1013431976714764496) (lf 828743704423596040) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3318163) (lf 7969876235535350530084) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 117660629778472) (lf 2214846487) (lf 2214846487)) (node (lf 113813212455107) (lf 9150621005030519259220) (lf 113813212455107) (lf 113813212455107)) (node (lf 199018785882154) (lf 828743704692031500) (lf 199018785882154) (lf 199018785882154)) (lf 136349911810059))) (node (node (node (lf 1597575) (lf 1026932874287022156) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 1008922876307046484) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 1103464382010146836) (lf 14295916691) (lf 14295916691)) (node (lf 210014640521278) (lf 7969786154746709934100) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7527046280383705464964) (lf 136348502524010) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 1008906378532306998) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 1103486374122078256) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473719) (lf 747687700647411744) (lf 3473719) (lf 3473719))) (node (node (lf 116558232961156) (lf 1035945572509204566) (lf 116558232961156) (lf 116558232961156)) (node (lf 11953940561512599404548) (lf 963882476483821644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789603) (lf 792708304429383688) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 891813892429758502) (lf 3457383) (lf 3457383))) (node (node (lf 1297089471455674384) (lf 1117004865827602472) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 114912724082829) (lf 9150611998930776129622) (lf 114912724082829) (lf 114912724082829)) (node (lf 24696987728) (lf 747674506507845644) (lf 24696987728) (lf 24696987728)) (lf 123151745089543))) (node (node (node (lf 4630683653) (lf 116555346771979) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 131952938975322) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 134702523662358) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 1071971070456234004) (lf 3227913) (lf 3227913))) (node (node (lf 1302663) (lf 100067102130230) (lf 1302663) (lf 1302663)) (node (lf 16644571321) (lf 1080963973644107830) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 1103490773108179006) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 891809487940616224) (lf 3342663) (lf 3342663))) (node (node (lf 2214780949) (lf 1080989265364385892) (lf 2214780949) (lf 2214780949)) (node (lf 56630687883331) (lf 8855464088253328293964) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 8191102041038283653128) (lf 1892455) (lf 1892455)) (node (lf 3506547) (lf 8191291210914331230250) (lf 3506547) (lf 3506547))) (node (node (lf 1351717) (lf 123151745499176) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 126450951569498) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 7453277316283856453644) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 11543461895))) (node (node (node (lf 319495) (lf 125353386082394) (lf 319495) (lf 319495)) (node (lf 11216124826914795094032) (lf 918839889314283574) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748119) (lf 16443621408) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522841) (lf 7969732112650693017622) (lf 3522841) (lf 3522841))) (node (node (lf 5436088337) (lf 100066027847734) (lf 5436088337) (lf 5436088337)) (node (lf 106115691372703) (lf 117660629811286) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926440472734) (lf 1103503968455868496) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391829) (lf 828753601907441700) (lf 3391829) (lf 3391829))) (node (node (lf 10404368998033136959498) (lf 126455380754472) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1777863) (lf 1026937269984641108) (lf 1777863) (lf 1777863)) (node (lf 131407143297191) (lf 1071964472581062664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473791) (lf 999910180299456586) (lf 3473791) (lf 3473791))) (node (node (lf 56628540153895) (lf 136347495776296) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843418129) (lf 9150621013826612281444) (lf 62127843418129) (lf 62127843418129)) (node (lf 991351) (lf 6493929535256949604372) (lf 991351) (lf 991351)) (lf 954863185621057590)))) (node (node (node (node (lf 548875) (lf 125357211607140) (lf 548875) (lf 548875)) (node (lf 1333088032240467976) (lf 131954281644144) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8855446076609906966672) (lf 1103492968507588616) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 206716307161176) (lf 7969732111551181389844) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1206973497100812292) (lf 1117015860944044043) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 417813) (lf 954863182601158710) (lf 417813) (lf 417813)) (node (lf 8120901719) (lf 1103496269055787046) (lf 8120901719) (lf 8120901719)) (node (lf 3211569) (lf 7969849206241004863510) (lf 3211569) (lf 3211569))) (node (node (lf 7748434236364146507923) (lf 1117004868243882060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235326147) (lf 1117018064799334500) (lf 15235326147) (lf 15235326147)) (node (lf 123709823844560) (lf 1071938084301602824) (lf 123709823844560) (lf 123709823844560)) (node (lf 3473761) (lf 8191264186018032074788) (lf 3473761) (lf 3473761))) (node (node (lf 6375596059) (lf 126456722931752) (lf 6375596059) (lf 6375596059)) (node (lf 112163810721930) (lf 1026938369496268886) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175177901) (lf 7453151215494289850380) (lf 16175177901) (lf 16175177901)) (lf 100059182333959))) (node (node (node (lf 1335443) (lf 963886874261880839) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 1080980470345105492) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1103478675661520916) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 647179) (lf 100066027552808) (lf 647179) (lf 647179)) (node (lf 7010591510958326464662) (lf 8412724203990356328502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 1103496269726875696) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309887) (lf 891802890870751264) (lf 3309887) (lf 3309887))) (node (node (lf 5838659603) (lf 123155772080218) (lf 5838659603) (lf 5838659603)) (node (lf 125908377182403) (lf 9150548943038434689100) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 999873890375434248) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 999900283486847014) (lf 3457387) (lf 3457387))) (node (node (lf 2886000675) (lf 1026937269984591912) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323589) (lf 1080981565830152278) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194321) (lf 891789696731185164) (lf 16175194321) (lf 16175194321)) (lf 126452897726504))) (node (node (node (lf 11074084997) (lf 117656804606038) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 123156845903968) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 1103503964563554326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 738672804677025814) (lf 3195149) (lf 3195149))) (node (node (lf 1695903) (lf 117659288174678) (lf 1695903) (lf 1695903)) (node (lf 12752142506) (lf 1026932878112227404) (lf 12752142506) (lf 12752142506)) (node (lf 6510338139) (lf 1103496271069052996) (lf 6510338139) (lf 6510338139)) (node (lf 3342667) (lf 108863999754272) (lf 3342667) (lf 3342667))) (node (node (lf 5972959255) (lf 1117019161895043174) (lf 5972959255) (lf 5972959255)) (node (lf 12027736550504384708614) (lf 9150621000632472748108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13208400238163494748198) (lf 828759097586614280) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424633) (lf 8191237171017337569328) (lf 3424633) (lf 3424633))) (node (node (lf 6778298373) (lf 1026943867054456872) (lf 6778298373) (lf 6778298373)) (node (lf 14966989007) (lf 136347495776346) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 909828289194442764) (lf 2007219) (lf 2007219)) (lf 123156845821963))) (node (node (node (lf 1368199) (lf 7114276875) (lf 1368199) (lf 1368199)) (node (lf 106114751766673) (lf 1008911881861857334) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 134702523777060) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293467) (lf 7231871356900223533078) (lf 3293467) (lf 3293467))) (node (node (lf 14026940557) (lf 100066027978806) (lf 14026940557) (lf 14026940557)) (node (lf 106115691389105) (lf 117660629942358) (lf 106115691389105) (lf 106115691389105)) (node (lf 122609909481630) (lf 134706148130910) (lf 122609909481630) (lf 122609909481630)) (node (lf 3539285) (lf 6494019616045590200356) (lf 3539285) (lf 3539285))) (node (node (lf 711654513434574986) (lf 105565330522152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1777861) (lf 1117009263874228308) (lf 1777861) (lf 1777861)) (node (lf 1892581) (lf 7969930263337716285448) (lf 1892581) (lf 1892581)) (node (lf 10469310471) (lf 130856380727384) (lf 10469310471) (lf 10469310471))) (node (node (lf 88859811084653856798556166) (lf 954863188104085558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448525) (lf 1080990361923174502) (lf 14027448525) (lf 14027448525)) (node (lf 974951) (lf 6051225691885624573972) (lf 974951) (lf 974951)) (lf 100061598367755)))) (node (node (node (node (lf 1106053) (lf 131954281152523) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 112161729495116) (lf 11745468587) (lf 11745468587)) (node (lf 5704933443) (lf 134706147426312) (lf 5704933443) (lf 5704933443)) (node (lf 16711884985) (lf 828753600833699860) (lf 16711884985) (lf 16711884985))) (node (node (lf 95118293082253) (lf 1080989262411497483) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 954863183674900534) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967257) (lf 1103478677137915946) (lf 8120967257) (lf 8120967257)) (node (lf 3375413) (lf 7969903249436533407766) (lf 3375413) (lf 3375413))) (node (node (lf 172037) (lf 1026937273742819412) (lf 172037) (lf 172037)) (node (lf 14161633475) (lf 131954281152618) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 6493929528659879837704) (lf 6778806339) (lf 6778806339)) (node (lf 3391845) (lf 1071975469576552484) (lf 3391845) (lf 3391845))) (node (node (lf 10671579287) (lf 954875276826345512) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 8412724221582542372950) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994217999302828) (lf 1071938084570038284) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 12885229579))) (node (node (node (lf 1089541) (lf 116557292978260) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 1026938374328189014) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 1103496267847827476) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 1187979) (lf 117658213859368) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 9150593966940080570422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224209946) (lf 134703329247300) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195205) (lf 792724797103849504) (lf 3195205) (lf 3195205))) (node (node (lf 100615985488019) (lf 131951865233498) (lf 100615985488019) (lf 100615985488019)) (node (lf 14295801989) (lf 112157300310092) (lf 14295801989) (lf 14295801989)) (node (lf 1603336999258325028) (lf 828752500516749320) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408241) (lf 7969885243834116915238) (lf 3408241) (lf 3408241))) (node (node (lf 12013838499) (lf 1117009263874179112) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132620) (lf 1035951066443415642) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174948529) (lf 999876089398689804) (lf 16174948529) (lf 16174948529)) (lf 136347495235595))) (node (node (node (lf 13221601413) (lf 1008923973604081750) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 125355869159524) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 134701985955872) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 891795194289324054) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 126455381196902) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 963886881375436884) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 1103496271203270726) (lf 6376087631) (lf 6376087631)) (node (lf 3490125) (lf 15973416992) (lf 3490125) (lf 3490125))) (node (node (lf 5972860937) (lf 100067101294632) (lf 5972860937) (lf 5972860937)) (node (lf 15503909063) (lf 963886874530332756) (lf 15503909063) (lf 15503909063)) (node (lf 15504007335) (lf 936849886690279432) (lf 15504007335) (lf 15504007335)) (node (lf 3539321) (lf 8191327243009885143088) (lf 3539321) (lf 3539321))) (node (node (lf 94569074278532) (lf 1117015860944044072) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 8855464099248444571744) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 7969903243938975268876) (lf 1859795) (lf 1859795)) (lf 11543592967))) (node (node (node (lf 2751602697) (lf 136347495645195) (lf 2751602697) (lf 2751602697)) (node (lf 864788446912544912) (lf 1080969475899916342) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571270) (lf 1103492970386636836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227941) (lf 8191102048734865047574) (lf 3227941) (lf 3227941))) (node (node (lf 936845489248239752) (lf 116561118724180) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953567408) (lf 125357211287642) (lf 12953567408) (lf 12953567408)) (node (lf 53332689952801) (lf 7674476113383164837896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490135) (lf 7010555471708161441828) (lf 3490135) (lf 3490135))) (node (node (lf 121506572181645) (lf 100061598367784) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564335753) (lf 8855446078252865290324) (lf 14564335753) (lf 14564335753)) (node (lf 16712081637) (lf 1071978766232436744) (lf 16712081637) (lf 16712081637)) (node (lf 12886179975) (lf 1071967775276744774) (lf 12886179975) (lf 12886179975))) (node (node (lf 100617059360931) (lf 1026920782142144566) (lf 100617059360931) (lf 100617059360931)) (node (lf 16174948559) (lf 1103463281693196296) (lf 16174948559) (lf 16174948559)) (node (lf 7986798647) (lf 101165002129428) (lf 7986798647) (lf 7986798647)) (lf 1080963975187660854)))) (node (node (node (node (lf 1597573) (lf 954875276826345483) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 1080976072298594380) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 134702523580428) (lf 5839151123) (lf 5839151123)) (node (lf 1941725) (lf 7674593213570546450452) (lf 1941725) (lf 1941725))) (node (node (lf 112710479093893) (lf 1117019160485757030) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 8412679167994082541622) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 1103500667370799146) (lf 15101272279) (lf 15101272279)) (node (lf 3522869) (lf 1071978767171960854) (lf 3522869) (lf 3522869))) (node (node (lf 117108525670533) (lf 1117009266290393172) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042086981) (lf 8412670172889455689804) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 8191029983444245594120) (lf 6913024035) (lf 6913024035)) (node (lf 3539301) (lf 7305703377987562766374) (lf 3539301) (lf 3539301))) (node (node (lf 14966579351) (lf 1026932871938015272) (lf 14966579351) (lf 14966579351)) (node (lf 1495237412451287052) (lf 9150593984532266614870) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436039342) (lf 7453160222693544607756) (lf 131957436039342) (lf 131957436039342)) (lf 116557292929064))) (node (node (node (lf 4630585349) (lf 1008922874092453972) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 123156845822042) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 134700240994326) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 7674755343157132083220) (lf 3547567) (lf 3547567))) (node (node (lf 1695889) (lf 126454307012648) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 9150611981338590085174) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 134704671424600) (lf 15101305037) (lf 15101305037)) (node (lf 3211591) (lf 936839987327189024) (lf 3211591) (lf 3211591))) (node (node (lf 963857191810515078) (lf 123155772162144) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125907840311429) (lf 1008918473831350348) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 8191093033839028895752) (lf 15906676901) (lf 15906676901)) (node (lf 3506545) (lf 1071978768245702694) (lf 3506545) (lf 3506545))) (node (node (lf 15235080355) (lf 1035945568885194792) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 1035953265466703962) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899)) (lf 112161729380359))) (node (node (node (lf 7231862348606289805445) (lf 117654858416139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 1117019162968784998) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 134703462531104) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 6125057705276382412822) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 105565331357750) (lf 2214731785) (lf 2214731785)) (node (lf 12953575607) (lf 1035944475413495892) (lf 12953575607) (lf 12953575607)) (node (lf 105784551419033653416149022) (lf 1103496271471706186) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260753) (lf 999910174259494944) (lf 3260753) (lf 3260753))) (node (node (lf 1261056276323008520) (lf 117659287601192) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1630405) (lf 963886875604074580) (lf 1630405) (lf 1630405)) (node (lf 16577781927) (lf 7969849198544423469064) (lf 16577781927) (lf 16577781927)) (node (lf 3359103) (lf 999906881764573252) (lf 3359103) (lf 3359103))) (node (node (lf 125355869642884) (lf 126450951569448) (lf 125355869642884) (lf 125355869642884)) (node (lf 8781650092566125297862) (lf 9150621011627589025888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040053) (lf 1071978766500872204) (lf 2040053) (lf 2040053)) (lf 136350985707640))) (node (node (node (lf 221195) (lf 1035951066443415559) (lf 221195) (lf 221195)) (node (lf 450611) (lf 918834385582129206) (lf 450611) (lf 450611)) (node (lf 9076798002144061472918) (lf 134706147655716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309863) (lf 7674638250666331865110) (lf 3309863) (lf 3309863))) (node (node (lf 10403094675) (lf 125357211746404) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 136352327729242) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 666607513789169672) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440987) (lf 936849888569327652) (lf 3440987) (lf 3440987))) (node (node (lf 990878240020267148) (lf 100062672109608) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 8855464092651374805076) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 6051198665889813790732) (lf 136355549855972) (lf 136355549855972)) (node (lf 125354795368455) (lf 8191327260602071187536) (lf 125354795368455) (lf 125354795368455))) (node (node (lf 1035927981061849222) (lf 112163072344140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432081) (lf 1103472077786349576) (lf 14027432081) (lf 14027432081)) (node (lf 16712130743) (lf 6125057704176870785044) (lf 16712130743) (lf 16712130743)) (lf 12885639175))))) (node (node (node (node (node (lf 286725) (lf 125357211287559) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 125357211877476) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206673) (lf 1103486371437723656) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 7305649324896429572116) (lf 2039929) (lf 2039929))) (node (node (lf 1400971) (lf 1080987064931844192) (lf 1400971) (lf 1400971)) (node (lf 1466531) (lf 8855355989767643299894) (lf 1466531) (lf 1466531)) (node (lf 5973401685) (lf 1103489671985922086) (lf 5973401685) (lf 5973401685)) (node (lf 3244331) (lf 972878684648833046) (lf 3244331) (lf 3244331))) (node (node (lf 14161207443) (lf 1026932875696308300) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 1035953271506518116) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095064) (lf 7010429355525432049672) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375457) (lf 8191237164420267802660) (lf 3375457) (lf 3375457))) (node (node (lf 4228128799) (lf 12885639208) (lf 4228128799) (lf 4228128799)) (node (lf 927853687049044106) (lf 1080980466318524500) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630361895557480490) (lf 7010429357724455305228) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11543052295))) (node (node (node (lf 1204363) (lf 1026932871938015243) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 1026937274816561236) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 134700106776596) (lf 14430134467) (lf 14430134467)) (node (lf 25636356158) (lf 8191147083631627206676) (lf 25636356158) (lf 25636356158))) (node (node (lf 139275) (lf 136347495776267) (lf 139275) (lf 139275)) (node (lf 135802102669479) (lf 1026920777310224438) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 1103489672657010736) (lf 16711885013) (lf 16711885013)) (node (lf 3522871) (lf 792723697592205344) (lf 3522871) (lf 3522871))) (node (node (lf 954848892909928580) (lf 117658214023254) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14295802051) (lf 8412679180088710447180) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 101164196823048) (lf 15504007363) (lf 15504007363)) (node (lf 3359083) (lf 909828290939273254) (lf 3359083) (lf 3359083))) (node (node (lf 1335331) (lf 963886874261880872) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 1035945569153761366) (lf 121509793849541) (lf 121509793849541)) (node (lf 24696987696) (lf 792710503452639244) (lf 24696987696) (lf 24696987696)) (lf 123154362794024))) (node (node (node (lf 4630814725) (lf 1080980466318344203) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 136350985551962) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1103489670912180246) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 8191327227616722354196) (lf 3293449) (lf 3293449))) (node (node (lf 1433735) (lf 12886311068) (lf 1433735) (lf 1433735)) (node (lf 12819259547) (lf 1116992771199942710) (lf 12819259547) (lf 12819259547)) (node (lf 1008927826794610844) (lf 1103496270666399806) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162443) (lf 936845484885409824) (lf 3162443) (lf 3162443))) (node (node (lf 1543675913) (lf 1117018062383415396) (lf 1543675913) (lf 1543675913)) (node (lf 56630687948871) (lf 9150611993433217990732) (lf 56630687948871) (lf 56630687948871)) (node (lf 56631493189671) (lf 1071947979906400264) (lf 56631493189671) (lf 56631493189671)) (node (lf 3252619) (lf 936849889374634032) (lf 3252619) (lf 3252619))) (node (node (lf 55528088969251) (lf 125351037190184) (lf 55528088969251) (lf 55528088969251)) (node (lf 6375989319) (lf 1080990361923141722) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 7674638245168773726220) (lf 2023669) (lf 2023669)) (lf 11543461899))) (node (node (node (lf 581639) (lf 125351037190155) (lf 581639) (lf 581639)) (node (lf 106114751783085) (lf 954868686333313078) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 1103473179177041956) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195163) (lf 8191093041535610290198) (lf 3195163) (lf 3195163))) (node (node (lf 5436219409) (lf 1008906382558887990) (lf 5436219409) (lf 5436219409)) (node (lf 12819292335) (lf 1008923977160851542) (lf 12819292335) (lf 12819292335)) (node (lf 123160269340830) (lf 134706148016208) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424597) (lf 7305658340891777351716) (lf 3424597) (lf 3424597))) (node (node (lf 10671595675) (lf 11543593000) (lf 10671595675) (lf 10671595675)) (node (lf 1630345) (lf 1035944469373599828) (lf 1630345) (lf 1630345)) (node (lf 9076870067985174806694) (lf 7969885227341442498568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506559) (lf 972891881070067792) (lf 3506559) (lf 3506559))) (node (node (lf 56628540137507) (lf 1117024657037197352) (lf 56628540137507) (lf 56628540137507)) (node (lf 12396644407632502292496) (lf 1080989262411546724) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 828744804740546580) (lf 8121147495) (lf 8121147495)) (lf 954863182198259723)))) (node (node (node (node (lf 548883) (lf 126456723202150) (lf 548883) (lf 548883)) (node (lf 1333091880732508168) (lf 136352328155256) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1728595) (lf 1103496267042521096) (lf 1728595) (lf 1728595)) (node (lf 25233924184) (lf 8191093040436098662420) (lf 25233924184) (lf 25233924184))) (node (node (lf 9887797105876965343236) (lf 1117015862219309152) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 303125) (lf 8265096208204882935862) (lf 303125) (lf 303125)) (node (lf 66526963769429) (lf 1103500667102363686) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 7969876227838769135638) (lf 3244337) (lf 3244337))) (node (node (lf 1220629) (lf 963886878959517780) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 126456722964582) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 675614713043927048) (lf 1859683) (lf 1859683)) (node (lf 3490145) (lf 7969930278730879074340) (lf 3490145) (lf 3490145))) (node (node (lf 4228112407) (lf 12885770280) (lf 4228112407) (lf 4228112407)) (node (lf 113263322349706) (lf 1035945568885227606) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676941) (lf 7674512144379207122956) (lf 15906676941) (lf 15906676941)) (lf 100064618266664))) (node (node (node (lf 1597587) (lf 963886877550231636) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 1117009267364134996) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 134702523645972) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227907) (lf 972878684514615316) (lf 3227907) (lf 3227907))) (node (node (lf 385031) (lf 12886179880) (lf 385031) (lf 385031)) (node (lf 9076653869361651925158) (lf 8486511180285328752694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1103500667773452336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 936838887815544864) (lf 3350935) (lf 3350935))) (node (node (lf 3691241495) (lf 125354795368538) (lf 3691241495) (lf 3691241495)) (node (lf 14295867589) (lf 1008918473160212556) (lf 14295867589) (lf 14295867589)) (node (lf 195719848542276) (lf 130851010773000) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506539) (lf 130854233096230) (lf 3506539) (lf 3506539))) (node (node (lf 6644097059) (lf 1035944469373550632) (lf 6644097059) (lf 6644097059)) (node (lf 114912724033677) (lf 1117010363385987158) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194289) (lf 909804095509102604) (lf 16175194289) (lf 16175194289)) (lf 9060565032))) (node (node (node (lf 13221568645) (lf 117653784674315) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 1080987067414872160) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 134706147541014) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 747680004065984534) (lf 3244301) (lf 3244301))) (node (node (lf 1695919) (lf 11544002650) (lf 1695919) (lf 1695919)) (node (lf 12752142490) (lf 1035940077366984780) (lf 12752142490) (lf 12752142490)) (node (lf 6510338135) (lf 1103500669115629636) (lf 6510338135) (lf 6510338135)) (node (lf 3375437) (lf 114361557975072) (lf 3375437) (lf 3375437))) (node (node (lf 5972877321) (lf 131951865233514) (lf 5972877321) (lf 5972877321)) (node (lf 12027736550504854511622) (lf 1080976068272013388) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1612353544697462822) (lf 7305703361494888349704) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3449251) (lf 8191246178216592326704) (lf 3449251) (lf 3449251))) (node (node (lf 10773348921001831055364) (lf 1035951066443415592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16040730831) (lf 1117024657037197402) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 936849886958714892) (lf 2023651) (lf 2023651)) (lf 123156846174304))) (node (node (node (lf 1630343) (lf 131950455947354) (lf 1630343) (lf 1630343)) (node (lf 132504104607917) (lf 1026926280371372086) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415255) (lf 1103486373316771876) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326235) (lf 7305658333195195957270) (lf 3326235) (lf 3326235))) (node (node (lf 11879456905) (lf 1080963976596946998) (lf 11879456905) (lf 11879456905)) (node (lf 106115624272048) (lf 1080981571198910550) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 7010528450110397169700) (lf 3359063) (lf 3359063))) (node (node (lf 86322065875085) (lf 918834384642424872) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564237449) (lf 8412724220483030745172) (lf 14564237449) (lf 14564237449)) (node (lf 16712081639) (lf 8191291192222633558024) (lf 16712081639) (lf 16712081639)) (node (lf 10470088744) (lf 130856783380574) (lf 10470088744) (lf 10470088744))) (node (node (lf 88859811120682653817520134) (lf 963870387358842934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085573325) (lf 1117019159479009382) (lf 123709085573325) (lf 123709085573325)) (node (lf 974935) (lf 7969687075554907602964) (lf 974935) (lf 974935)) (lf 1008906381149601846)))) (node (node (node (node (lf 1138821) (lf 136352327852152) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1008918478260535372) (lf 11611234467) (lf 11611234467)) (node (lf 5704933395) (lf 1103463281961631756) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521802424) (lf 7010510426915794632724) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 112710479126669) (lf 1117018060974129252) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578662) (lf 8855392018564662329398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622509781) (lf 1103489672254357546) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391797) (lf 7969930271034297679894) (lf 3391797) (lf 3391797))) (node (node (lf 696341) (lf 1035944472997576788) (lf 696341) (lf 696341)) (node (lf 15235375299) (lf 136352327729258) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 828744803935240200) (lf 6778806307) (lf 6778806307)) (node (lf 3424613) (lf 1071978768111484964) (lf 3424613) (lf 3424613))) (node (node (lf 12819095707) (lf 963882476215304232) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 8486511197877514797142) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235982) (lf 675616912067182604) (lf 131957436235982) (lf 131957436235982)) (lf 112155286634503))) (node (node (node (lf 872488965) (lf 116554273030155) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 1035945573582946390) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522516036) (lf 1103500665894404116) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 7969876226739257507860) (lf 3350935) (lf 3350935))) (node (node (lf 1187975) (lf 10469720104) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 8486529194683838267446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 134703463465030) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227973) (lf 101166210138144) (lf 3227973) (lf 3227973))) (node (node (lf 118209782145171) (lf 136349911810138) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369543813) (lf 1117004865827717196) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 7231862342004387381256) (lf 195719848296484) (lf 195719848296484)) (node (lf 3441009) (lf 7969930279830390702118) (lf 3441009) (lf 3441009))) (node (node (lf 15235063971) (lf 117653784674344) (lf 15235063971) (lf 15235063971)) (node (lf 8707854107422429315212) (lf 123152416637018) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919390896) (lf 6272631652368769122316) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 100067101958198))) (node (node (node (lf 11074183301) (lf 1026938371845161046) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 1080989266438127716) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 16443179040) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 972859988789952534) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 11544002666) (lf 2214731789) (lf 2214731789)) (node (lf 4228309039) (lf 116561118183508) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 1103500669249847366) (lf 6376087583) (lf 6376087583)) (node (lf 3178833) (lf 972885277557686304) (lf 3178833) (lf 3178833))) (node (node (lf 5972959241) (lf 12886310952) (lf 5972959241) (lf 5972959241)) (node (lf 127008023044291) (lf 8265105231896812109908) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577847527) (lf 972878683709308936) (lf 16577847527) (lf 16577847527)) (node (lf 3187075) (lf 936853188446388286) (lf 3187075) (lf 3187075))) (node (node (lf 125355869642914) (lf 1035953265466703912) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 9150612004428334268512) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 8191264172823892541452) (lf 1859763) (lf 1859763)) (lf 11543592971))) (node (node (node (lf 9740061023700435124228) (lf 1026943867054456839) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1080961229026328720) (lf 1116998272918945846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8191327264458147414166) (lf 1103496268921569316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 7969759134248457289750) (lf 3309861) (lf 3309861))) (node (node (lf 1204243) (lf 117660630351958) (lf 1204243) (lf 1204243)) (node (lf 12953518256) (lf 126456722931802) (lf 12953518256) (lf 12953518256)) (node (lf 53332287299617) (lf 7969624018563054534664) (lf 53332287299617) (lf 53332287299617)) (node (lf 3539287) (lf 7305703376888051138596) (lf 3539287) (lf 3539287))) (node (node (lf 86321998758028) (lf 1008906378532012072) (lf 86321998758028) (lf 86321998758028)) (node (lf 1712265) (lf 9150593983432754987092) (lf 1712265) (lf 1712265)) (node (lf 1974501) (lf 5534689831825006821388) (lf 1974501) (lf 1974501)) (node (lf 12886179851) (lf 1071975471858253894) (lf 12886179851) (lf 12886179851))) (node (node (lf 127005875298467) (lf 100067101720630) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353743) (lf 1103464381204840456) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986667575) (lf 972858889278324756) (lf 7986667575) (lf 7986667575)) (lf 1116992772206690358)))) (node (node (node (node (lf 1138823) (lf 112159246467148) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 1117004869317623884) (lf 97318390292621) (lf 97318390292621)) (node (lf 102157552558725185994768402) (lf 1103490769752735756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16376496348) (lf 7969741118750436147220) (lf 16376496348) (lf 16376496348))) (node (node (lf 112711552966797) (lf 1117019160754192486) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 8486466144289054965814) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 1103503965905731626) (lf 136904298930391) (lf 136904298930391)) (node (lf 3359031) (lf 828753601236353050) (lf 3359031) (lf 3359031))) (node (node (lf 85771907383428) (lf 117658213892182) (lf 85771907383428) (lf 85771907383428)) (node (lf 46734412128261) (lf 8486457149184428113996) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181459491) (lf 1071939183813246984) (lf 7181459491) (lf 7181459491)) (node (lf 3359079) (lf 7969786164642314584102) (lf 3359079) (lf 3359079))) (node (node (lf 14966841503) (lf 1035940071326973992) (lf 14966841503) (lf 14966841503)) (node (lf 1495239061920055308) (lf 8486529212276024311894) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317645164718) (lf 7969669056758351577100) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 117653515862023))) (node (node (node (lf 1409392645) (lf 1026937272333533268) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 125355869110362) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 1103472078725873686) (lf 121510330785989) (lf 121510330785989)) (node (lf 3383707) (lf 7969903248337021779988) (lf 3383707) (lf 3383707))) (node (node (lf 1302667) (lf 10469851176) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 1035927976967716918) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 134705074077790) (lf 15101304989) (lf 15101304989)) (node (lf 3227975) (lf 972868784883023904) (lf 3227975) (lf 3227975))) (node (node (lf 963870385950048390) (lf 1117015863360159840) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377182341) (lf 9150593979034708475980) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 828753600028393480) (lf 15369543845) (lf 15369543845)) (node (lf 3359091) (lf 7453277332776530870314) (lf 3359091) (lf 3359091))) (node (node (lf 12013887651) (lf 117654858416168) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 125351439925338) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7969741114352389636108) (lf 811091) (lf 811091)) (lf 112161729380363))) (node (node (node (lf 1105927) (lf 1117010364392734806) (lf 1105927) (lf 1105927)) (node (lf 62125695688745) (lf 131952938975338) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 134704133701664) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 6493992586751244533782) (lf 3326223) (lf 3326223))) (node (node (lf 3288473609) (lf 918834390011314230) (lf 3288473609) (lf 3288473609)) (node (lf 12953575599) (lf 116561118314580) (lf 12953575599) (lf 12953575599)) (node (lf 123710025162959) (lf 1103500669518282826) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342673) (lf 972891874627551264) (lf 3342673) (lf 3342673))) (node (node (lf 1269787) (lf 11543461928) (lf 1269787) (lf 1269787)) (node (lf 13356277897) (lf 8855401042256591503444) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 7453367386077380771848) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 999907981276201030) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 1080990361923141672) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1080987063388291168) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 675621310113693716) (lf 2007269) (lf 2007269)) (lf 105565331185718))) (node (node (node (lf 352267) (lf 1035951068658057312) (lf 352267) (lf 352267)) (node (lf 417811) (lf 8265060179407863906358) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 1103475378334548006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326247) (lf 7969786155846221561878) (lf 3326247) (lf 3326247))) (node (node (lf 12013707411) (lf 126456723374182) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 1026943873228505184) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 6051198663690790535176) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473755) (lf 972878685588357156) (lf 3473755) (lf 3473755))) (node (node (lf 120956816359564) (lf 1080963973643681832) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829979623499) (lf 9150611997831264501844) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 6124985642184786214924) (lf 58830516477995) (lf 58830516477995)) (node (lf 125354795368459) (lf 1071978771064275024) (lf 125354795368459) (lf 125354795368459))) (node (node (lf 1035927981531652230) (lf 116561118855252) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353741) (lf 1103473177297993736) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781975) (lf 6493992585651732906004) (lf 16577781975) (lf 16577781975)) (lf 12886007898))))) (node (node (node (node (node (lf 548869) (lf 125357211574372) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 126456723505254) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948497) (lf 1103489669972656136) (lf 16174948497) (lf 16174948497)) (node (lf 206716307161176) (lf 7453223277486374420500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1663115) (lf 1080987063388209163) (lf 1663115) (lf 1663115)) (node (lf 1466515) (lf 9150503894947532996662) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 1103490771497566246) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309867) (lf 999900282413105174) (lf 3309867) (lf 3309867))) (node (node (lf 12013756563) (lf 1035940074951065676) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 125357211336804) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095056) (lf 7969660047360073564168) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408225) (lf 7969885242734605287460) (lf 3408225) (lf 3408225))) (node (node (lf 6375612447) (lf 123158187999272) (lf 6375612447) (lf 6375612447)) (node (lf 927853687049044106) (lf 1117009263874359380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177957) (lf 7231790286609372577804) (lf 16175177957) (lf 16175177957)) (lf 11543830568))) (node (node (node (lf 1335435) (lf 112157300195335) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 1035944474071318612) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1103472078591655956) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 882806691967041556) (lf 3162371) (lf 3162371))) (node (node (lf 647185) (lf 136348770959466) (lf 647185) (lf 647185)) (node (lf 105015642841239) (lf 1080963973643976758) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 1103490772168654896) (lf 16711950553) (lf 16711950553)) (node (lf 3244351) (lf 101166075904032) (lf 3244351) (lf 3244351))) (node (node (lf 116558702747780) (lf 1080981568782991446) (lf 116558702747780) (lf 116558702747780)) (node (lf 15369543875) (lf 8486466156383682871372) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 936823494652723208) (lf 15504007331) (lf 15504007331)) (node (lf 3391851) (lf 936849888703545382) (lf 3391851) (lf 3391851))) (node (node (lf 2617548835) (lf 116554273030184) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 8855473100950141190230) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723467824) (lf 101164465258508) (lf 202317723467824) (lf 202317723467824)) (lf 123151745089547))) (node (node (node (lf 9463472261) (lf 1117009264881107028) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 1026943871886327904) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 1103496267982045206) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 1071975468502810644) (lf 3326217) (lf 3326217))) (node (node (lf 1695879) (lf 112161730035788) (lf 1695879) (lf 1695879)) (node (lf 12819194011) (lf 963882483328925772) (lf 12819194011) (lf 12819194011)) (node (lf 1826911) (lf 1103500668712976446) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 972874282441244704) (lf 3195211) (lf 3195211))) (node (node (lf 5972877333) (lf 126454307045478) (lf 5972877333) (lf 5972877333)) (node (lf 12027664488512300269574) (lf 1035940071595622476) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1612353544697692230) (lf 7453250292487068925960) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3375481) (lf 972878686393663536) (lf 3375481) (lf 3375481))) (node (node (lf 6778298403) (lf 131948912263208) (lf 6778298403) (lf 6778298403)) (node (lf 14027448523) (lf 1117019159478976602) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 8191147079233580695564) (lf 2007267) (lf 2007267)) (lf 123156845821959))) (node (node (node (lf 1122439) (lf 126452897726554) (lf 1122439) (lf 1122439)) (node (lf 132503030849709) (lf 963875885588070454) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653084887) (lf 1103475378200330276) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244315) (lf 6494001593950499291158) (lf 3244315) (lf 3244315))) (node (node (lf 9731940489) (lf 1026920781068402742) (lf 9731940489) (lf 9731940489)) (node (lf 12819292319) (lf 1026938375670366294) (lf 12819292319) (lf 12819292319)) (node (lf 123160269275294) (lf 1103503968992739416) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473749) (lf 7969741127546529169444) (lf 3473749) (lf 3473749))) (node (node (lf 10537361555) (lf 131952938975272) (lf 10537361555) (lf 10537361555)) (node (lf 1712325) (lf 116555346821204) (lf 1712325) (lf 1712325)) (node (lf 16175128805) (lf 8191246156226359771144) (lf 16175128805) (lf 16175128805)) (node (lf 9060024331) (lf 999913478834339920) (lf 9060024331) (lf 9060024331))) (node (node (lf 56628540203047) (lf 105565331488822) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716465226540220432) (lf 1117018059967381604) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 7969669061156398088212) (lf 8121147479) (lf 8121147479)) (lf 963870384875814966)))) (node (node (node (node (lf 548899) (lf 12886007914) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 954875282731991116) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1103500665089097736) (lf 5839167571) (lf 5839167571)) (node (lf 16712130777) (lf 1071946881200062484) (lf 16712130777) (lf 16712130777))) (node (node (lf 1207006482650996746) (lf 1035953267681312868) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 169328146415636) (lf 8412670160794827784246) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510288981) (lf 1103503965637296166) (lf 6510288981) (lf 6510288981)) (node (lf 3309873) (lf 8191237156723686408214) (lf 3309873) (lf 3309873))) (node (node (lf 172051) (lf 116558702264404) (lf 172051) (lf 172051)) (node (lf 14161600707) (lf 1080990367291932774) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 6051207670890045292552) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 8191291207615796346916) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 131954281152552) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 1080981565830021206) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 7969660049559096819724) (lf 15906676909) (lf 15906676909)) (lf 12885229575))) (node (node (node (lf 1597603) (lf 963886874261880843) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 117659287634006) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 1103489670777962516) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260675) (lf 130854232948756) (lf 3260675) (lf 3260675))) (node (node (lf 647215) (lf 112160655638568) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 1008906379203444790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 1103503966308384816) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 972867685371379744) (lf 3547567) (lf 3547567))) (node (node (lf 5838725143) (lf 126454307012698) (lf 5838725143) (lf 5838725143)) (node (lf 15369609413) (lf 1026932871938129996) (lf 15369609413) (lf 15369609413)) (node (lf 195719848542244) (lf 6125057697579801018376) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 7969876236634862157862) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 116555346772008) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 9150666042126304673878) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177937) (lf 936825693675978764) (lf 16175177937) (lf 16175177937)) (lf 131950455947304))) (node (node (node (lf 10000375941) (lf 1008923973335646294) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 1117015864433901664) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 134701180551200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 792716001010778134) (lf 3293453) (lf 3293453))) (node (node (lf 7600842271574581133446) (lf 123156846313568) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752076954) (lf 112163071803468) (lf 12752076954) (lf 12752076954)) (node (lf 6510338127) (lf 1103503967650562116) (lf 6510338127) (lf 6510338127)) (node (lf 3391821) (lf 118759604551712) (lf 3391821) (lf 3391821))) (node (node (lf 2214764553) (lf 136349911810154) (lf 2214764553) (lf 2214764553)) (node (lf 14430036163) (lf 1117004865827848268) (lf 14430036163) (lf 14430036163)) (node (lf 16040911075) (lf 7969786148149640167432) (lf 16040911075) (lf 16040911075)) (node (lf 3473785) (lf 7969930285327948841008) (lf 3473785) (lf 3473785))) (node (node (lf 125905692565667) (lf 123152416636968) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 8486529217773582450784) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 8191246158425383026700) (lf 2023635) (lf 2023635)) (lf 125355869397092))) (node (node (node (lf 1122313) (lf 131948912263179) (lf 1122313) (lf 1122313)) (node (lf 132503030833297) (lf 1035933479626129462) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 1103489671851704356) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 7674593214670058078230) (lf 3277089) (lf 3277089))) (node (node (lf 14026940553) (lf 1116992773615976502) (lf 14026940553) (lf 14026940553)) (node (lf 106115624272048) (lf 1117010368217940054) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018385) (lf 7231754255613330292744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408215) (lf 7453250307880231714852) (lf 3408215) (lf 3408215))) (node (node (lf 121506572230805) (lf 954863182198259752) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613961) (lf 8486511196778003169364) (lf 1613961) (lf 1613961)) (node (lf 1974503) (lf 8191327221019652587528) (lf 1974503) (lf 1974503)) (node (lf 10469310475) (lf 8191246189211708604484) (lf 10469310475) (lf 10469310475))) (node (node (lf 88859811120685952419553286) (lf 100067101589558) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132505178595533) (lf 1117024657037197418) (lf 132505178595533) (lf 132505178595533)) (node (lf 974903) (lf 738671705165398036) (lf 974903) (lf 974903)) (lf 1008906378532012043)))) (node (node (node (node (lf 1204357) (lf 136352327729163) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 1026932876770050124) (lf 11745452195) (lf 11745452195)) (node (lf 6107619411) (lf 1103473177566429196) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 7231871355800711905300) (lf 2007277) (lf 2007277))) (node (node (lf 112711552868493) (lf 1117018059967332363) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578646) (lf 9150539923744552026166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564384981) (lf 1103490771766001706) (lf 14564384981) (lf 14564384981)) (node (lf 3473717) (lf 8191327228716233981974) (lf 3473717) (lf 3473717))) (node (node (lf 5704425477) (lf 116558702395476) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 1117024661869101168) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 828755801064947750) (lf 3457381) (lf 3457381))) (node (node (lf 14966579355) (lf 112156226453544) (lf 14966579355) (lf 14966579355)) (node (lf 44535388872717) (lf 1008923971389489238) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235950) (lf 6124994649384040972300) (lf 131957436235950) (lf 131957436235950)) (lf 112159246352424))) (node (node (node (lf 1409359877) (lf 1008922871206674439) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693858444) (lf 117659287765078) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522515988) (lf 1103503964429336596) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3482023) (lf 1071964473386369044) (lf 3482023) (lf 3482023))) (node (node (lf 1302673) (lf 123155772080168) (lf 1302673) (lf 1302673)) (node (lf 136902151184567) (lf 1026920777712959542) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287405265141786) (lf 134703731900490) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3342661) (lf 882796790993436704) (lf 3342661) (lf 3342661))) (node (node (lf 118209782210711) (lf 1026943870812586080) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377247941) (lf 8412724216084984234060) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 7305649318299359805448) (lf 15369789605) (lf 15369789605)) (node (lf 3457393) (lf 8191291208715307974694) (lf 3457393) (lf 3457393))) (node (node (lf 11476983971) (lf 1008923970718318632) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898083468) (lf 1080987063388209242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 7453223273088327909388) (lf 974947) (lf 974947)) (lf 12886310919))) (node (node (node (lf 13221666949) (lf 1035945571099918422) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 1117018063457157220) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 134702925594656) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 999881586956828694) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 131952939335792) (lf 3288473613) (lf 3288473613)) (node (lf 4228309023) (lf 1008922877649223764) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1103503967784779846) (lf 6376054863) (lf 6376054863)) (node (lf 3211601) (lf 130855037599776) (lf 3211601) (lf 3211601))) (node (node (lf 1261056276323024916) (lf 112161729380392) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 8486466157489704943750) (lf 8412679184486756958292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 999900281473581064) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 999903583229689918) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 1080989262411497512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 1035951066711900256) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1071967771384430604) (lf 1728691) (lf 1728691)) (lf 131952938975243))) (node (node (node (lf 79174032212100) (lf 1026943869403299936) (lf 79174032212100) (lf 79174032212100)) (node (lf 1080969475564880016) (lf 7822338321638029361206) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061571222) (lf 1103500666968145956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 7231916392896497319958) (lf 3162407) (lf 3162407))) (node (node (lf 1812111379) (lf 12886179930) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 12885770330) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 8190984947447971807240) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359067) (lf 7674638258362913259556) (lf 3359067) (lf 3359067))) (node (node (lf 120956816408724) (lf 1026920777309929512) (lf 120956816408724) (lf 120956816408724)) (node (lf 1777801) (lf 8486529211176512684116) (lf 1777801) (lf 1777801)) (node (lf 2040037) (lf 5682263784414951669772) (lf 2040037) (lf 2040037)) (node (lf 116558702633044) (lf 1071978770393186374) (lf 116558702633044) (lf 116558702633044))) (node (node (lf 819750800901554310) (lf 1080963977670688822) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206733) (lf 1103466580228128776) (lf 15101206733) (lf 15101206733)) (node (lf 16712130791) (lf 999880487445200916) (lf 16712130791) (lf 16712130791)) (lf 116561118134279)))) (node (node (node (node (lf 1204359) (lf 112156226453515) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 963886880033259604) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 1103496267310956556) (lf 14430150867) (lf 14430150867)) (node (lf 25636552798) (lf 8191102047635353419796) (lf 25636552798) (lf 25636552798))) (node (node (lf 6346382602072256233604) (lf 131948912394247) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 8855401025763917086774) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885015) (lf 134706147704874) (lf 16711885015) (lf 16711885015)) (node (lf 3408183) (lf 882806692369694746) (lf 3408183) (lf 3408183))) (node (node (lf 954848892909928580) (lf 1008923974744932438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021381) (lf 954875278302806092) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 738665108095631368) (lf 15504023779) (lf 15504023779)) (node (lf 3408231) (lf 855785095410728998) (lf 3408231) (lf 3408231))) (node (node (lf 6509830175) (lf 112157300195368) (lf 6509830175) (lf 6509830175)) (node (lf 114912724082885) (lf 1026938369899003990) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 8191029985643268849676) (lf 131407076245678) (lf 131407076245678)) (lf 117656804573224))) (node (node (node (lf 2483134469) (lf 1035944471588290644) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 126455380754522) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785941) (lf 1103473178237517846) (lf 121510330785941) (lf 121510330785941)) (node (lf 3178761) (lf 8191264177221939052564) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 131951865233448) (lf 1433739) (lf 1433739)) (node (lf 16644513974) (lf 8855473083357955145782) (lf 16644513974) (lf 16644513974)) (node (lf 14832804045) (lf 16443621560) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 999892582073188384) (lf 3260743) (lf 3260743))) (node (node (lf 963870386419851398) (lf 1035953269090599012) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8412670172895966150788) (lf 8486529206778466173004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 7305658325498614562824) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391859) (lf 7969903260431649685546) (lf 3391859) (lf 3391859))) (node (node (lf 15235113123) (lf 1080981565829988392) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1080989262411497562) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8191102043237306908684) (lf 811059) (lf 811059)) (lf 116559775956999))) (node (node (node (lf 73735) (lf 1117010364661170262) (lf 73735) (lf 73735)) (node (lf 62125695639569) (lf 136350985551978) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 134704670638112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3408153) (lf 828752501456273430) (lf 3408153) (lf 3408153))) (node (node (lf 5435957257) (lf 954863187030343734) (lf 5435957257) (lf 5435957257)) (node (lf 12953575583) (lf 1080980471687282772) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 134706147967050) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227987) (lf 999917870841004064) (lf 3227987) (lf 3227987))) (node (node (lf 1270031589404983306) (lf 123156845821992) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14564335815) (lf 9150548947436481200212) (lf 14564335815) (lf 14564335815)) (node (lf 127008828350631) (lf 7674728314962298044424) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408255) (lf 130855172767814) (lf 3408255) (lf 3408255))) (node (node (lf 56627600613411) (lf 1117019159478976552) (lf 56627600613411) (lf 56627600613411)) (node (lf 62127843434573) (lf 1117015860944126048) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007253) (lf 6051207677487115059220) (lf 2007253) (lf 2007253)) (lf 918834384642424839))) (node (node (node (lf 614411) (lf 123152416636935) (lf 614411) (lf 614411)) (node (lf 1499315) (lf 8412634131997808754742) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 1103478676869480486) (lf 1777753) (lf 1777753)) (node (lf 3408169) (lf 8191147084731138834454) (lf 3408169) (lf 3408169))) (node (node (lf 14161191059) (lf 12886179946) (lf 14161191059) (lf 14161191059)) (node (lf 6644359235) (lf 1035951072483262560) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212121) (lf 6124985639985762959368) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490139) (lf 999900283352629284) (lf 3490139) (lf 3490139))) (node (node (lf 1302559) (lf 112163071557672) (lf 1302559) (lf 1302559)) (node (lf 99739700883462732043010058) (lf 1035944469642133588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 199018786078794) (lf 6272559594774731063308) (lf 199018786078794) (lf 199018786078794)) (node (lf 10469851143) (lf 1071978771601145944) (lf 10469851143) (lf 10469851143))) (node (node (lf 8486322024707295297670) (lf 117660630483030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085556881) (lf 1103475376321282056) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 828752501322055700) (lf 16577781943) (lf 16577781943)) (lf 12885639179))))) (node (node (node (node (node (lf 286731) (lf 125357211287563) (lf 286731) (lf 286731)) (node (lf 1333091880732508196) (lf 12886311018) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 132506252353681) (lf 1103490769484300296) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924214) (lf 7674584206371291693076) (lf 25233924214) (lf 25233924214))) (node (node (lf 1155085) (lf 1117015861950873696) (lf 1155085) (lf 1155085)) (node (lf 417829) (lf 7896161326730020814902) (lf 417829) (lf 417829)) (node (lf 6510288983) (lf 1103492970520854566) (lf 6510288983) (lf 6510288983)) (node (lf 3178801) (lf 130854232965142) (lf 3178801) (lf 3178801))) (node (node (lf 14161240211) (lf 112160655884364) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 1080989267780304996) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062288) (lf 8191020976244990836744) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440993) (lf 8191246171619522560036) (lf 3440993) (lf 3440993))) (node (node (lf 4228112411) (lf 125357211287592) (lf 4228112411) (lf 4228112411)) (node (lf 113263389532298) (lf 9150666041026793046100) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175177933) (lf 7305577262904345001996) (lf 16175177933) (lf 16175177933)) (lf 11543052299))) (node (node (node (lf 1597579) (lf 112157300195339) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 116559776137300) (lf 130304007577765) (lf 130304007577765)) (node (lf 963886882651390098) (lf 1103473178103300116) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3187075) (lf 891813891221798932) (lf 3187075) (lf 3187075))) (node (node (lf 385035) (lf 11544002600) (lf 385035) (lf 385035)) (node (lf 105015642742935) (lf 1116992771199811638) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570708) (lf 1103492971191943216) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277119) (lf 882795691481792544) (lf 3277119) (lf 3277119))) (node (node (lf 1237015) (lf 1117010365802020950) (lf 1237015) (lf 1237015)) (node (lf 125907840311491) (lf 963882477557563468) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 972852292208558088) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3441003) (lf 972878685722574886) (lf 3441003) (lf 3441003))) (node (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 9150621006130030886998) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317723467824) (lf 882782497342226444) (lf 202317723467824) (lf 202317723467824)) (lf 125353386082344))) (node (node (node (lf 10000343173) (lf 1117009265149542484) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 1035951071141085280) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 1103500666028621846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 1071978767037743124) (lf 3178765) (lf 3178765))) (node (node (lf 1433759) (lf 116559776546900) (lf 1433759) (lf 1433759)) (node (lf 12013887643) (lf 112163071672396) (lf 12013887643) (lf 12013887643)) (node (lf 53332690034775) (lf 1103490773510832196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244363) (lf 107764488110112) (lf 3244363) (lf 3244363))) (node (node (lf 2214780937) (lf 1080990364876013670) (lf 2214780937) (lf 2214780937)) (node (lf 12027736546106338197510) (lf 8855473095452583051340) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1612353544697692198) (lf 8191120055436793167880) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3408249) (lf 999900284157935664) (lf 3408249) (lf 3408249))) (node (node (lf 6778331173) (lf 136347495645224) (lf 6778331173) (lf 6778331173)) (node (lf 14027448519) (lf 131948912394330) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 882806691430170636) (lf 2007251) (lf 2007251)) (lf 123156846141536))) (node (node (node (lf 1237127) (lf 9060565082) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 105565330817078) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881943) (lf 1103478676735262756) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083))) (node (node (lf 11879456909) (lf 1035927980323160118) (lf 11879456909) (lf 11879456909)) (node (lf 864796144030826654) (lf 1035945574925123670) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 134706148081752) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 8191102056431446442020) (lf 3490133) (lf 3490133))) (node (node (lf 10671579283) (lf 136350985551912) (lf 10671579283) (lf 10671579283)) (node (lf 14027366537) (lf 1080980466318393428) (lf 14027366537) (lf 14027366537)) (node (lf 16711999717) (lf 7674755336560062316552) (lf 16711999717) (lf 16711999717)) (node (lf 136348502523915) (lf 999917876880851032) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 88858040197222780681601030) (lf 918834391085056054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396716473473078771728) (lf 9150666049822886068324) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147447) (lf 8191029990041315360788) (lf 8121147447) (lf 8121147447)) (lf 100061598367751)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954281341040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342097980609806346) (lf 963882481986748492) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107603027) (lf 1103503963624030216) (lf 6107603027) (lf 6107603027)) (node (lf 16712130745) (lf 6494001592850987663380) (lf 16712130745) (lf 16712130745))) (node (node (lf 86321394720901) (lf 1080989263955099748) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 8486457137089800208438) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 134706147672102) (lf 8120901717) (lf 8120901717)) (node (lf 3326257) (lf 1071964473520586774) (lf 3326257) (lf 3326257))) (node (node (lf 5704425491) (lf 1008922875233304660) (lf 5704425491) (lf 5704425491)) (node (lf 15235342531) (lf 1117019164310962278) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 6124994647185017716744) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 8191327236412815376420) (lf 3375461) (lf 3375461))) (node (node (lf 6375858207) (lf 136352327729192) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 1117010363385856086) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 8191020978444014092300) (lf 15906480301) (lf 15906480301)) (lf 12886007848))) (node (node (node (lf 7158066364012550996100) (lf 963886877818667092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 1008923975818674262) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 1103490770289606676) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 7453367392674450538516) (lf 3293443) (lf 3293443))) (node (node (lf 81605370723245044590002182) (lf 116558702215208) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 8855446061760190873654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 134706147754032) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178821) (lf 999889283538255904) (lf 3178821) (lf 3178821))) (node (node (lf 5838921751) (lf 10469851226) (lf 5838921751) (lf 5838921751)) (node (lf 15369674949) (lf 1035940071327088716) (lf 15369674949) (lf 15369674949)) (node (lf 1603336999258325028) (lf 6493992579054663139336) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375473) (lf 8191237165519779430438) (lf 3375473) (lf 3375473))) (node (node (lf 11476967587) (lf 1080980466318344232) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132676) (lf 1026943867054456922) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177905) (lf 972854491231813644) (lf 16175177905) (lf 16175177905)) (lf 136348502523944))) (node (node (node (lf 11074117765) (lf 1008923970718318603) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 1035953270164340836) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 134701314785312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326221) (lf 101165136347158) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 125355869569124) (lf 1187857) (lf 1187857)) (node (lf 11946770586) (lf 1117004870659801164) (lf 11946770586) (lf 11946770586)) (node (lf 6376087639) (lf 134706147917892) (lf 6376087639) (lf 6376087639)) (node (lf 3457357) (lf 122058139484192) (lf 3457357) (lf 3457357))) (node (node (lf 5972959253) (lf 1117024659453182064) (lf 5972959253) (lf 5972959253)) (node (lf 14430101703) (lf 9150666036628746534988) (lf 14430101703) (lf 14430101703)) (node (lf 15504007367) (lf 882806691161735176) (lf 15504007367) (lf 15504007367)) (node (lf 3506553) (lf 8191291214212866113584) (lf 3506553) (lf 3506553))) (node (node (lf 125905692565637) (lf 1080987063388209192) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 1026943867457142880) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 7674755338759085572108) (lf 2023603) (lf 2023603)) (lf 125355869110283))) (node (node (node (lf 2751537157) (lf 136348502523994) (lf 2751537157) (lf 2751537157)) (node (lf 132504104607889) (lf 105565330948150) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653068439) (lf 1103490771363348516) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326241) (lf 7969741119849947774998) (lf 3326241) (lf 3326241))) (node (node (lf 14027202705) (lf 112163072213068) (lf 14027202705) (lf 14027202705)) (node (lf 12953567416) (lf 123158187999322) (lf 12953567416) (lf 12953567416)) (node (lf 53332690018337) (lf 7453115184498247565320) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424599) (lf 828759099465662500) (lf 3424599) (lf 3424599))) (node (node (lf 121506572230797) (lf 963870381587218472) (lf 121506572230797) (lf 121506572230797)) (node (lf 1777873) (lf 1008922871877861460) (lf 1777873) (lf 1777873)) (node (lf 2040039) (lf 1071975467697504264) (lf 2040039) (lf 2040039)) (node (lf 100066028216374) (lf 8191327254005001420868) (lf 100066028216374) (lf 100066028216374))) (node (node (lf 88859811120685952352403462) (lf 1008906383632629814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206735) (lf 1103458883646619656) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 747678904554356756) (lf 7986798679) (lf 7986798679)) (lf 1026920779659116598)))) (node (node (node (node (lf 1335429) (lf 954875276826345479) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 112161729626188) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151171) (lf 1103478675124649996) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 7305658332095684329492) (lf 2007261) (lf 2007261))) (node (node (lf 95118293049477) (lf 1117018061242564708) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 963870381855916086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043093) (lf 1103492970789290026) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506485) (lf 1071975468637028374) (lf 3506485) (lf 3506485))) (node (node (lf 117108525670547) (lf 1080980469271363668) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042021443) (lf 8265096220299510841420) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024067) (lf 7969669054559328321544) (lf 6913024067) (lf 6913024067)) (node (lf 3506533) (lf 828759099599880230) (lf 3506533) (lf 3506533))) (node (node (lf 12819095703) (lf 1008918473160097832) (lf 12819095703) (lf 12819095703)) (node (lf 1495239061920104460) (lf 8855446079352376918102) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317645164718) (lf 6493929530858903093260) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 112155286634507))) (node (node (node (lf 2483101701) (lf 1008922871206674443) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1117010366875762774) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 134706147524628) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3514795) (lf 8191246162823429537812) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 125354795368488) (lf 1433745) (lf 1433745)) (node (lf 12886417590) (lf 8855464076158700388406) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 134704134553680) (lf 15101305045) (lf 15101305045)) (node (lf 3162439) (lf 909818389160312864) (lf 3162439) (lf 3162439))) (node (node (lf 819742003734659206) (lf 1035951070067343456) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 117111747289221) (lf 8486511192379956658252) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 7969732104954111623176) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 8191327237512327004198) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 1026938369496236072) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 1117015860944044122) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 8191093036038052151308) (lf 974931) (lf 974931)) (lf 12886310923))) (node (node (node (lf 13221798021) (lf 117656804737110) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 126455380787302) (lf 16040583343) (lf 16040583343)) (node (lf 65426915254343) (lf 134703328296992) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260687) (lf 130851950297110) (lf 3260687) (lf 3260687))) (node (node (lf 5435957261) (lf 136350985846904) (lf 5435957261) (lf 5435957261)) (node (lf 1432179319744348190) (lf 1026937276158738516) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6376054815) (lf 134706147934278) (lf 6376054815) (lf 6376054815)) (node (lf 3244369) (lf 972888576092618784) (lf 3244369) (lf 3244369))) (node (node (lf 1261056275651919880) (lf 116559775957032) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14564253893) (lf 8486466160781729382484) (lf 14564253893) (lf 14564253893)) (node (lf 16040911015) (lf 130854232850440) (lf 16040911015) (lf 16040911015)) (node (lf 3416479) (lf 909834889216999492) (lf 3416479) (lf 3416479))) (node (node (lf 125355399856260) (lf 1117018059967332392) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 8855473106447699329120) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 8191327223218675843084) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 136350985551883))) (node (node (node (lf 106507) (lf 1026943867054456843) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 7896125297933001785398) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1103503965503078436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227943) (lf 7305703369191469744150) (lf 3227943) (lf 3227943))) (node (node (lf 10134659219) (lf 123158188490848) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 131954281152602) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 5534689829625983565832) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391835) (lf 7969786163542802956324) (lf 3391835) (lf 3391835))) (node (node (lf 120956816408716) (lf 1035927976698888232) (lf 120956816408716) (lf 120956816408716)) (node (lf 972891882010476680) (lf 1026937270387376212) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2040049) (lf 666609712812425228) (lf 2040049) (lf 2040049)) (node (lf 10469720075) (lf 8191327257303536304202) (lf 10469720075) (lf 10469720075))) (node (node (lf 1035923583015338118) (lf 1116992774689718326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174948557) (lf 134699301470216) (lf 16174948557) (lf 16174948557)) (node (lf 16712130775) (lf 130851816079380) (lf 16712130775) (lf 16712130775)) (lf 117660630179926)))) (node (node (node (node (lf 1335431) (lf 1008918473160097803) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 116559776006228) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 134706147459084) (lf 14295916739) (lf 14295916739)) (node (lf 25636552766) (lf 828759098391920660) (lf 25636552766) (lf 25636552766))) (node (node (lf 7526974222789667537028) (lf 131948912394251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 9150548930943806783542) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 134702523875376) (lf 15101272277) (lf 15101272277)) (node (lf 3424567) (lf 936849887898239002) (lf 3424567) (lf 3424567))) (node (node (lf 116558702747794) (lf 1026938373254447190) (lf 116558702747794) (lf 116558702747794)) (node (lf 11953868503918561476612) (lf 9150539935839179931724) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789635) (lf 747672307484590088) (lf 15369789635) (lf 15369789635)) (node (lf 3424615) (lf 882806693175001126) (lf 3424615) (lf 3424615))) (node (node (lf 6509830161) (lf 1080976068271767592) (lf 6509830161) (lf 6509830161)) (node (lf 121510062301387) (lf 8855464093750886432854) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974385) (lf 7453178237092054122508) (lf 1974385) (lf 1974385)) (lf 117653515862027))) (node (node (node (lf 4630618117) (lf 116557293109332) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 11543593050) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1103478675795738646) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 7969930269934786052116) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 136349911810088) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 9150620988537844842550) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 1103489673596534846) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 882802288551657504) (lf 3293511) (lf 3293511))) (node (node (lf 7896026205551422750854) (lf 125354795417700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1630279) (lf 1026932872340865100) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 7969741112153366380552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424627) (lf 8191264189316566958122) (lf 3424627) (lf 3424627))) (node (node (lf 8338730055520019054755) (lf 1117010363385823272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 1117018059967332442) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987)) (lf 116559775957003))) (node (node (node (lf 188423) (lf 123151745499147) (lf 188423) (lf 188423)) (node (lf 1369121227842846736) (lf 1117024660526923888) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 103367511405016791359471638) (lf 134705073340448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3490073) (lf 7305649325995941199894) (lf 3490073) (lf 3490073))) (node (node (lf 3288604689) (lf 963870386285101110) (lf 3288604689) (lf 3288604689)) (node (lf 106115691372719) (lf 1117009268706312276) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269340878) (lf 1103500669920936016) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375445) (lf 130856379940896) (lf 3375445) (lf 3375445))) (node (node (lf 10404368998033136959498) (lf 125355869110312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1712327) (lf 1008922871206723668) (lf 1712327) (lf 1712327)) (node (lf 135805726941351) (lf 8191237149027105013768) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441023) (lf 936859785516154954) (lf 3441023) (lf 3441023))) (node (node (lf 56628003282983) (lf 131948912394280) (lf 56628003282983) (lf 56628003282983)) (node (lf 62128917192781) (lf 8855473108646722584676) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 6124994653782087483412) (lf 2023543) (lf 2023543)) (lf 918834388602028086))) (node (node (node (lf 1155211) (lf 123154362876000) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 8486421108292781178934) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 134702523793446) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457321) (lf 882806692101259286) (lf 3457321) (lf 3457321))) (node (node (lf 10403111059) (lf 131954281513072) (lf 10403111059) (lf 10403111059)) (node (lf 5570650179) (lf 123158188081248) (lf 5570650179) (lf 5570650179)) (node (lf 123710025212113) (lf 6493920521460625080328) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277151) (lf 130854233079844) (lf 3277151) (lf 3277151))) (node (node (lf 2214846491) (lf 116561118134312) (lf 2214846491) (lf 2214846491)) (node (lf 99740291179273090748661770) (lf 8855473099850629562452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 199018786078762) (lf 6493920523659648335884) (lf 199018786078762) (lf 199018786078762)) (lf 10469851147)) (node (node (lf 26940786663461) (lf 12886311002) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178579089) (lf 1103478674856214536) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577650871) (lf 7010501419716539875348) (lf 16577650871) (lf 16577650871)) (lf 123158188318816))))))
set_option maxRecDepth 524288 in
private def p31943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x403e2fb900e9fc3020c7f04fd981063f62050c07f014107d603481f4870b02141c24389810a0e220fcc06903f107de03481f683f701a40fd42178106085a224c5dd089104de0338136827b019c09e413f80ce04fa04fc07f013d027603f809c8277019c09d413980ce04e229fc5db0a7d113e2ee844e8897177422544478bba111a226c5dd0899184e2ec86129f0b02047c24169810205a20fec06903f940b6033902ca18301e407a815ca05f08f406f825e8d130114033902e8d031a24340435580d60d52354c7010d5142fe2658a2c8d931aac36450bd80560cf285dc081032a42aa85cc0f9005d42de0e38f9aa16b06b412a90a380d2428a859c1ad03ad42c61a88476a0f30f5483c50af84a2167232bc3d30ac502be32b80aea15b0114032902e9f8f01247e343c781de0f1c06650ab81de0f2406650a981d601d2590c45b164101d600f801700e9429e1b98508a0d7092c83550a588021422851c55703ed428635b863c8c63017403e86312115427e39e871ca13b03bc84d46c58eaa1b1284dc083048a03321c3c085070d426613680cca12f1264284438b810a0e2a84ac069048e033283cc25520f1424e2cf83e68e4b1c943ab875d0c3942461e484e8a11f0fe4066508d817209d2845c3b900ba0bec1a3508980ba0d1a328c0af0ca21d4c36983e4a10f15b42ce465b8cb602ba7d4c4f11f51190632087430d160982842c651015d1a9605786510ea618f403941d983b207a233bc6a50ced1cf63ab873d0b81420e2d88274a1031b4c1f1507f80a6046a352c7430d4a0b5a83ed03d0d1541ee22884eb09bd41e62b0859c8d4f1cb43535033801e02bc81986288d0b1c043425077815e195c39686a705ad41d630587358e6a1d32839c0670332119c09c4669830e01e433446b38e861aca838c1af046141be07b90208d831aac360506d85660af2835c5ab04e919a616b815d0d521c043345069809e087c833c1af03a1194e32980aea06b02bc81a815c9f5302bc1f38fa90ca1419617482b2a0c70a74178506181ee019c0cb8136a0bf40f4325505d882a131c257501b80d2406a82dc40f0865083e03d820e9f8b01940238fc4a0b31b6c355864e8c9b1a14380864ca0af044c48a5055848e07d233fc7370cfd414e05a80c120854036207848f201918de31b86e6a037091c80d505189360af2827c75d0def1d5c37b470789ee1c1c30447498e961d2232cc659015d1bc6378870d0ec51b863ab86e0a09b17ac26586208eb31d6c3ac900aa0970f2c066502180ce065c81050478e8619da81ec7430c8119263aa86488d0f1a1c13050299f121c3a33cc5c120521c3a33ac7550d0118ce030904687430f141d046318d8202bc319865a8c4f19d433c86270c6218f435f903c8cab1954057503da07a01ca35dc7430d75412633c87010d7d411e0d481e8874301fc1d050458112097c32486898eaa1a22821c04700e94106042903f878a0332346c6310d1940f60028346a077094c034829d03e9199e39686669f7b3ef412f502ba05619d281cc7530ce9057e255815e8cc71d5433146b78ea61ada0afc15f206f02bc81ac66320671d543295031816a09c2817c0e500e940b607b8136a0571d4c31e50298eb61cea1d0c3a1070d3ee60428fb8a04f18c433c50258eba408e3ab8724a0430a7c09b41d98cf202bc318865883a7074c00b81d8a03f097c343c0af0d0e1d4c328501d80d2094c80dc1ad03e940660348253035a07da80bc7610e6b168c31ac6350e6940562f090070c3d404e1688f8c8c771d6431d87452023178430346a38bba0cac25e84468c7318e4351500f8bba125c30941b9836e06e42eb4fdf89823f7a806c4350dce182431bc6370e9d401e80387588127024c1da500b8bc21882804c7470d271d5c34950078c761d1430450058bf2176415a8612a007178430450019f7600ba7ffc6e308693ff62f686208d371d6c34d4ffb89ea3fe637087570e093fde20784349feb04bc14a4ff384f20784149473f8e7e1702371c74b0dc5197e31b865e9fe30ba42d986190c2214227f7c6df0deb1d6c37a4fed8dea1d6c3a24feb8dbe1bae3ad86ea9fd30b2c1668283042d3f9e7f185d69fcb09bc13380cc9fc700a401585269fc306f412882169fbf024c0bb4fdd8be6121c7edc12f08b93f6612682169faf12f42c58335075d3f5618f800f0d5e1d4c3124fd38c3a16843ac875b0e5d3f463028fcf89ea1c1e3a4874b0e0d3f3620684329f9706c40d782ce9f930b2c1678083035e093c10b4fc780ca3f16075807487070c2c1c14fc3810a0f34185838a9f8303dc08d4fbf823600a40eb4fbd8cea1d4c343455d80d611d42eb855d06a93eee0d881b30bad3ee61e7838a9f6f17dc26f4fb587ae03327d9c4b907613ec67218de708b238da7d7c06500e93eb625c83b49f57163c30d4fa98ea61b4a23cc24b0b350e0e04283cd070511ce23c85cd08e53e9627f861a89c702141828fa489bf138c06484de9f4f0f242724fa5873a0f141c14fa38bce12443044fa18b1e171c7cfc4c10c353e761bd85809f37181c2968f998e8e1c463ab87109f2f171c7cac58f1f2712e430d4f9186f612ca7c7c3ef080603327c6c5e10c0e187c7c5c7451f131d6c3ac4f878bca12243044f85820e05a27c1c5e70c113e0620f8421005d07f60da824d03f93dfe26384150959) (ReplayFast.packedGroup 6 0x489a915c1c7051a1a5434b87010dce14b42dd8434885f16ec2178530a45318640bb8175009a02828b4c50f22d215f2913c4c9095948968da92238a1e1c3c37f857ca44314542be521f8b1e026c118521d864a0ccc01750bd802a42f290dc2ed243309642d152178e1a1cca90ac10b0519484e0858434a42312748ed520f825e3a12906c49b23b5482e1fa8508a4133e2430f52078b8248163738432a40701fc0118013010204840bc52018dce17028ffc4c1076147f603f8083046208b42c68750a3f7127c22351f98e021a528fbc619046147d603f808123dd42c62fd90b0a3e712dc2499152a3e3143c29651ef897605da8f6c37b0af947ae1bd84aca3d312347fb4ff58be63fd28f3c40d090610d28f2c37b0b051cfe03f80230026020439f8172a3c71314257454d8a9a175a3a8c013004a075a14ac5e7052a182431c8750a3c3132425751df80fe02048eec61902ed476e2fb8612a3b31c7c3af51d7849a06d40fb51d5848e472a8e9c051014147460dd81bd0bad473e2eb81bd059d473603d82390cb1472e0d681f6a393139c05a8408a38f03bc20451c580c2069431251c380fa0f0436151c18486063c32a4ef581b6037477a4f77809a470276cced91eee13c476b4ed989da13cc76c51c181ce086c05051bf8bd2187a8dec245042d1d663ac8744a377143c7cd51b9881e12ba8dbcf990c0d46a603391a8a36b143c29851b387220e3c6c251b1a24e15fa8d7c6350e992ad62868515156946b66c6814b1ae5413e82784aea3570adc30951a980d611ca887c3bb221e0d2a8d3c4ab06f946960298120a3470224326820ea343417c044519f8106093c066519d84a607d28cdc0570a76075a8ccc5230bfa175a340c23904be1a041075197832203fc09f51958afe464e168820d0591464637e87630df61c6c2be85b50c39463e11480e70141463616c827d0591462e268861ca2b713048ad50aba1560bca8c4d17b0996461e36f91859f1218728c1c3df1fa542ae8558508a30345c48bfc2d105dd45f6286852ca2f7103423f8434a2f3114c21a51778a8e45d636d870ea2e310348b851738e161d8a8b8c47f209a10d4371875ea2df12dc30d4125896e111a08fc125002a047a8b6c32b089d45260899148a2d7093c17351698a561c3439351678d9e0e628b2c4c909ed458e3a39002a2c31d1c808515f8dc21c4429585bb086512d626784b4a2bb176c30d515b813605ea8a6d14d0b0145661979157883a112a8aac32f089d454e20e8448a2a30cd429f514f88fa14028a6c6ff0d95452e26484b0a29301e403e911b1fff103c7ff86f8a28f1ac436a51458e8e18228a1c3150a55450608c844ca27f148428f802ea27b0f6c27a513b891610d4085817aa27301f403d8580a133099484c5137893e140289ac26b05e144ce13585b2a2630944897c1af042d44b603e8077224944ae03e807b223944a630291278e921c9a892c3df072d448e12c82f0a2431be488fc7490c1144762878582a237103c259509fa13e151a88cc051013d445e1c3838b060a3eb288ac05303ad444e32486b89b87037406880db1b8544461a3910fa14201ca886c5db03ad442e35482d6a21312ec0bd5107808a027a882c58f0765440e05c80b70b3144060c88136a19b035c01f90cca1ff18f403950fd806e01ca87dc5270bad43e625e90f78bba186a87ac4bf0c3543ce8568172a1e31304050430d861e0c342eb50ef8d820d1281ac07b048240d2876c71f0df212b2875d02b03cd412682481eaa10703bc84150e987a60d52873c3bd0d85439603381970199438e0298fc0a1c3066409b50df849616ac13950dd8b0e186a86dc2e721b309f416750d78b1208ca86ac2dd019942ae124819b21553ed60cd8fb4a1a7125420e86a2a1a313cc1f150cf85ee0d127dac2571f694126824834aa19b0e5404550cb897a1122864c55506a916b62d6861aa18f1b0c32d863d0d8201cc0028344a18b176430d50c384ae166a844cfcb03a10c0e1818354a10b08ac30d5045a07a01ca821c0491f5d3efe17b83468eb7095c17347578dea12b23aac53b03a50c1e18483070bad1d4e0c486c28e97011c7d747438e1613d23a0c23b03fe1cea39fc121097e05da39dc0d5007a1cda158c02b02710aa615485cf05611cde03b904483b301840ec4631877e18c2313c0630c4d1cb606e83e28e53014c7df43c780d60f1a391c3bb211101ce02e807282bb01e40ae41e780c2079a0b0c07902c10d260318348868f018c1a3408980ee02221bfc07d06fd0d1603183448697018c1a541eb80c207aa0f7c06103dd07a603081e883db01840f6437d80fa0df2045c0770115023603b808c8e43019c821471f8e961cfa389c74b0e3d1bbe3a586ee8d3f1d2c34f470d8e961c4a366c7570d99106e3a1841a8c571d0c31546718e8619c2361c753210918963a986248d5b1d4c36146998d5a1a62330c6ad0cc11c2e386870a8dfb1c3437e46e78e1a1b9a368c70d0da11c6e39b87288e2b1cdc39046cf8e6e1b3a380c7370e2918be3ad862e8dff1d6c39146db8eb61c6a355c6ab0db51ad635586b48ce71c0433946dd8e5a1bfa336c72d0cd918a63aa86288d631d5435845c18e821702317c73b0b81106e36e841a801f18bc007462d8c5a003a315c62b001d18a6314800e8c4b189400750c182fe430282ac06920a9)) (q (ReplayFast.packedGroup 6 0x8248be87110cf94bae014801503ad4ba614c81f8a5cf06b40fc52e58d8600241a252e38b4e46bc30552e181b60032313c2f7069100360068626a5bf066c27241ef835207ba96ec05302454b6e18c91b4a5b312dc22452d7a2fa14b42878b44a5ab03ac13a52d3859e08647e452d189e60f9a967c1a50486079a883c0e5220d4b3646288cf0632231a965c525005d401e2f09006a55b0be41c7837c9fb306d47ec4f199e32080c95652c9879e1392963c0ff20414b1645381c7119d4b0e138858904e94b0625d929a8b2b165456a84811601165623f848515bd164e2c980cb0b290a4e30f875f0d3e1c4c14985bd0a8d45de286917722f94afe2e585c50ba206e48a3c24703ed1ac61ca803f01ae0eec17b9147219e1ae435d86b10dae0c7c24683e2a28f0e5401f80d70906121c18f914707c54af6241848709122dca95dc6bb068948e62f1850d2472181a942d2850c0d43c6059801121e2027295cc4c102f519c6325867103954ade25e844ca56b171c2e1847aa00f401c30e5265834a4992959d02703d14ac60e8853ea39b083c34291cca55f186c2d78272a55b080477952ab81a6022a86ec4b921b94a9e0d281e6a54717943044633847e18ca7c5cf8b1ff94a763ac9010a537162430d526583fe4992949c0c3016609d2948c01d002217740904d679ace0e4c678528b8c0a4a163178744a50717442e58476a50312f48a94e7f9cfe051c763527f8bc2187293cc58f01360ed2939c2fb06f9444638584f6801b00340019110a4df14342954d5984d60bca3cec79d093a3562725c06700ca49e26accd590f3a184406280c109ce0074008812100ce49dc9394d5989461e726a0d2930f3134b631e86b70689223e889808a80df01bc819485383ae1fae2c6861a8f3b15d442987eb0f3a004400f81d72536080494e48538f3a35041ed806b00ca1e8c1bb85770aea15bc18a87ad0f4e1ea41ef850d0f2a14ac19587170f321b9c41dc11308711fae3ce80c3016601a40328011003e35b469f9281250a1fac2bb857504ea35340eb8d3703fe1e3a3f5c06700ca345c00e8011200a1fac937929502421e640898d048fd7401403480651a7e019c68b8011003e15d40eb8d3703fe35341748d590522071c3f7479d8fd61e8c2438d2d0bee1e72410c06900ce052c0a98e4a8fd720843f5860f24fd1fae80287eb252215bc94592a5250520866a08011003e4a8c2fc8577104215d40eb92a710a520861ed806b00ca0ddc2ba8875111e0f7c410832b091a20ea953c1c70166030c13a806700ca4a9c697814b1cb54a9e0338065040634340a48d1ca5474a9c2b792a2a54f15d42bb80b3018609d4008801f03ae4a9a72cc4591cb14aa60e38804a54f0adc9364f199dc6081478c52a58bee4a52951c80b03c21f6a950c7ef03c2223294fc1ff0402353294ec06700ca4a3e7308d37028e3ab2696c7a3251e121c94a879c90a7004400f81d7003a4a6c6ef8d2d02424a5442984870f46071c43a529b80d2019c0328d3f253339bc0a38eba8fd7007400887eb252a04846efc06900ce019494c8d0f02a2377a94cc06900ca052c0a28cfc9a5b01a403380651a594a5e13c81c70a1a45f42f886788fd715d44298011003e075c0348067090e1fac3d18875025e071c72c48538022007c0eb806900ce01943ce8853038e34b6696814b1cb14a560358067083a11da948c56f251e4a442469293907a07843f052918fd6078443d528f8f4612343cc5285818a03042fb84e69a833504938c0c5018213926a0d271250a019c74a8d411aca4a360a38edca50b49c46a092851aca019c0a98e54a517121c944c7eb10f607843d15285a4e235040a58d6580d6019c0328d6d1a3211646b24d41a4e24a146a0806700d611cc94482b510ab1e743f281e10ade2152944c06724e201ac23987f69a83019c03480651e6e35040a58e70a50f15d40eb5285a4e249fa941c8550fca07843ce5281818a0304940527f818a0304033927f2506052c9408e84a50703140608f672503476c273527f818a030403291db09ce355293ecd530292344a93cd27724f23404033806524f70504689527980ce49dc0328d22a4ef49dc0a3814d1bc549de6f881431c9d49d60a38ecea4e701946aa4d2980ce019468c92731a5149c606280c1093a139c93852738282341a938c61106de3d928c2d1850e051d0e31087430ec549a69348fdc8f9b071c3e6526f8f3a04bc3c5526d80d2019469d8f17040a3b82777c20304023bba935c011003e075a934c6eb0e053fae20692671fd63f72933c11322f5499611d81d88c4f189c0f452638ba217540df526184fa0b2a92fc19108d204e292ec1210236496e25f8446815b0d1c05681e8a4b30f8c822d0450dad495e00c8021004e00b47c0844aa4ab0c141c25253837207d2928c09d1f3e02820b0c4ab02c1468e11c91a2a49f108c926c3130bad492e00b811a83df08fc0f7524987fa1412923c3130709491638d86faa48704e41595241822624423bac1130ee948fe7018e0908b2377291ec0670272008c066523b80d207dc01280cca4731d1c388852aa46f178c3025235883a17fc2eb523389461a8a918c5bd051948be287852aa01312ec28245b98b721c0429685b50b7a181c804828c8b731a543a6828d0b72181a916c4c9245a16ec2db87258e4a15f2916c4c92322) (ReplayFast.packedGroup 6 0x45ea674cdf7265e08447e1837926a2083499b84b91f2e186c2e1934f19d24d1c25c934c99d3170c4998ce9099e249c24c8470a6a30f442cc534f922a3e5c4a6892f081e4d3c80187470dc2415c21a534f88fa12042388922a69b11f41fa8500a66f4d349a79337121d4d3e9a792f112754d3e9a7848b268f4d1c2c0534fa45a24ca9a6c91526934d2449c534b8e8e181a9a4c92f261e25329a3c7270e92400a7ffc2d102b60b2a723cfff265537de72383d1078a15d46fb534582b60b4438f827705954d0e81193418e62168299ec5e90c3937de2ec861b097208341bc8df70ade4cf42c08727126a22d4386933f8a1e4bea99ec581245a1c9c386892b116624b499dc1c722f94cd68be85a303fe151a6fbc5d90c3612e449c811f20ae37da98dc0ef04e9391e99785d90c3612e41d3839f1c8e0e2c015801902460c148d1821304223f0c10683790aea075c11a827501d60ddc24e861126364cf2723c38b00320c140108fc3266a09a499d909a9bef37dc72384f11c814cee16e933b05dd4cf682b8e2ca677184499ccfaf06ed4cd699a8234a66f48b44865335871600641099286a66713242658b50a6630c4401585d90bee11ec927827d026d4cbe1068379239215dc2b988fd265b23e428785830e4e4bbc4804fed8c0a103c7f6532b881e489a987c40f244e17849875329805e0a14993c4250bad48d62f09234a647103c991911aa64b22ac28785e1216d4c8e7f78432a643133c5c9531f85a24a7298ec05703ad4c6698c8bdca63723dc47c850f0b061cac47a88f30dfa3dfa98cc4c917913fb67f69226a62f132494e53158a1e42da989c01903ad4c3e7f68606a3930844042826b07da0e2c0108019060a4c24987823526220e7c13582132392075a988c61b076a17241ff90d505954c3e13583ed010a02541d380cd0c360b742e482ca87db0fb4986c3d10b654c06245843887ef0fdc3e447598eb21822974c1af0a7d4b261fa92bf894a1402956c32d0a7d4aae38d87610c3d4a9619c9279839e14fa92fd3070e4d49662f08f9aa46b45143709023086616ec2c151fb857a0bba8e9c35f0ac615e28e4c5b304a215942ce5137a26e13b42798c5ea38337cc71f84f11c85468e1288598a3130944843513798ba13c4672510f81ba496281ac18720691cde06a8736a2030f441c54f3f8bd2151279ec0d523453cee03091c09ddb17ac8c44dc1879247226dfc0dd221d18c606e863082c306240b04db58bba48d201dc03b011112d620a84b49b6709041074891896e47ea0dbc1b725d121de1dc92ac90db06549644843832a05a23eac03b25551f2626092788f4b03fc92f475b83361d6a3c3c0ff22011dee2a892be8da3125c952468b832a3e12054c5890b0e02a405c886c8153161c1c340a38ef601f403b930d0f4a1f244218dd30f0e1f5403b807b00fa36fc98080a3000202a4053858d044208744488db51b8244ac0e382610e561a2c34786d1207a1aac1cb807307ce33bc27683751ba11e1e3e4884300ee01f42c485850f0e074c6da47878b0a16243c348438ef64c3442188770fa93516182844c90ef16143bd930d10861f24980838d00ee01ec43b8885870e032c10b802d071121de0e987871b651f3e28a85828f931dec98688850f9e03a430c85050f4a351443b87c909921f0a431c07900fa01ec37a86ff2256160c43185bb09651f3e3d28d450faa4c041c680a1009a474c30c807900fa16143e7912b0f861cac37e84b32236102c22687be9a8b4c0430c86150146000405480a700fa01dc03d858d0b124214114822311223cfc7768f3b2256071c39582610da21a2c3478397207a1aac03983e71a8a13b41ba8f3c910b1dec9869301071a221405c8386910b4c041c6884310db4c3c05047878f0e071c3e748438f4a4c0403e80770b1a1624448912b0e561b441cc839706320f6c4219137110a21dc264886ca61f00641c451378c3244da986c77b098a21da44fc3d704a2033243bc7a500f201f443b87d50b0a1f3c895872b0dfa12c43e1487780f201f42c68589112244ac39586fd096221b23d2c89f0b121f4a3bdc07900fa1dec43b84c50f4a12c4434512d87be13d23d2c77b2602186403e80770df61b3c896839711020f6c3d28508a6130b14178530380fa21647bf886890ef1dec43b88810ef64c0489686cb0dea3e1e03c807d229621a243bc6190a061e963bd849f1082129424c88a310b218de97e86371f0d1dee980861900f201f403b93090b1a44e4393872b0e921b4437e912d07320e5c18a83db0f4a1dec18c8877106e4c0c223840b0966217a981c47d2606400c44448778c3214123d2d139098a4c04984858d00f201f403b87270e561c6c38686d10dfa1d848968399072e12c41ed930d10ee143c97d87a4a61b131430c927f10e24c0c284530b893e1422984c61900fa01dc03d85810e561c6c3688761225a0e5c3e483db0a12141425284c524fe1f5a983c7490c0d1dee3bd900910ed4c160d681f4a607129443b8319094620da980d3010b1a162c3dd5301a602208c2c787cea6034c042c788272256143c393870d25f61e5a980c7d32256143c393870d25f61e1a97fc27d05554bf608991e6a5f7071c29652f78c324bda97cc4a10c254bde22385cd0c254bd624a8446a5e701f403d92f18b021c9c977c74920214bb612381fa8cfb))) (q (q (ReplayFast.packedGroup 6 0x218c9c28f930711218e2ed898f0c3612ec25c83870712032c06483d1261a00ac189830522664dc410c853e84cb0fdc4c7826510c5263e1e293ae90c74d7c1c3838901960324016802b042e218c80488d690c740240b49013059909961fb826506f20e1c1c480cb01920f141e8802b05ea44cc4318af9081e2c2456789011fda12ec8a74863931e218c23e850109764dc4106932c90c7103c2f09003223e1d1c3a286f90dc2218c256911b086a134c08a810f0512057439e86670a36143c401862c931f37dc23e8501097623d2132c4b907f64c4413247cf86f21f3c57c898f16011f3e1bc939115de178452391610a2a103c37b90230e7a446c9d487cea7234c3c4ff498fa656132437e8763267a2c3a1fbc57306f20fdc4c7939114aa4eae521840f2756143c37d86fd0e364474106918d13ee09e42f685c0a7230de42f0935b272246ec9d953b584f24a2a9d9c50f276342dc4ae539194720de424585e10c121d1c81192210ada28f29bec31922bd4d6e51d930f148946ee207850f0bc24cac26486f90df61bf438f871b0ec609dc88e919320153fb618c93910dca10ca4c7c3f706f227fc500930f14150fde1fb826b261a20fc1c3439da43e08441ce483f84ca20fc90f43f7931e3fb4580837904ca20fc04d823303822c2457c83f726553fb67f685e104ca20fc04d8233038246ec2f09363175d3fb62f0837904ca20fc04d823326b607048dd8af0931f0de47f68b0116122be499586f90e1a2b3c4c792da9fdb17847f6936315dd3fb62f0848b1fda37de578850f26fa2b1a1fbc6f90e1a46d418a83f699d30de451f8a491bee28d424e8ce8a75f0fec1c353a9841a4ea29c3d385270e0e2a9d6c15b05994eae521932b14994ea60ad93a784ee0b3a9b8c16926e20b329d2c13708f54dde106911c885f4ddc38b442d8632143c145842f25b610b433c53a384fa463416c85f9056a3f6415553a18b0e1624462539f899618729cec5f9056a0aaa95fc619257d4e6e36d8744a73314342f18f9aa72f09e42f8862ea72b17f415753938bf60d4423853918e0248ba9c7c5e30c0d4936188924ca71b488452c52bf88024afa9c5c48109162e429c2c02d00324e129c3c0cb01724e1a9c4c27d05b20b2a9c3c27126194e16189830525614e0e027809e931f071c4c7538184b208ba9bfc0e9013d4df618c937b8a564de67cc9002a6ef1b9c21c530d878a4c32217c6090e8e1c44370842f08654dce1e28384a6db071c4d65141838e22aa7e6c3191f990e9e13e919884cb15cc41f83ed26da0e9c118823304ca4bac8a093710192064c1c58fcb26254dc60b490daa2830b2416682832282075a9b6d36d07f614129b6c83f07da23c441f90c507da0de447b8901261e23d21f6c26b045e08c41f683a7210a0e2c2e4802b059e4dae164819302d14d7e25c8504a6bb17ec2b15355810a3e042238449060a045c01752f187160f141da4d45810a00bc08d8d44a5c7032417350b9810a111c22483052171492657a8f7f15d1450e2658b88a283005400c816901920e2a19bc4bd066e450281fc7270e1a48ba42bc4cb10ad33a62fb8fc3200a11c42398423084a0e2c064813696cb4d6c57f483f99d220fc81f8b65041a0de4978503f96ca084404d9357228613041bc90c5207e2da49168b72a2872d94260820d06f243148a19249179616048118731065a4d543e4514386f2450c924d2490b01450e26090c506f22efc28785810e4e1c3497d89c6a27709e41464b65a286084404d84c126ae0de481f913b16ca2dbc2f0849126d6181289dc09b26ae40fc9b4809b178e2ecc2f0848b0c0e1d1c89d86930dc216fc089828d2602070418a82350f9209641ed92e2a6af00849af51438982450c9ab90c517094d5e108840f013613041bc90c5114240fc9b95235884600ba8a1c4c1218a2f2241fcce9042208341bc935d107e0e7491a935726d2450c56b536b8e8e1bdc9b5514381361304106850f0b061c9c395870d0dfa4dac56a83fb22861f229b5d14b02b605da9b4c5e126c7044c8065357873a13048628adf06f2492488e84c1218a0de49b1935717a54d8e2079370a46b08441ce936926ba4d8c56985e1098208341bc936b07f61f24280831508fa48d29b5c20d06f22bbc578848b0a1e4daa1ced36904d60e741f6802107154d8e26090c510de0e7457c483f99d208449b4936d26c620fc1ce8adaa6c713049ab840f0982026c1bc93750bc2123c9b15375881e1304862837926e72f749b8d2270df21b8c246936f886a042c8ad536d84224da4433839d15e94d9e1608c68a493103c04d84c106f21c9c39586e30dfa446c0ad8179021610dc18a87c9078a4d9a81fc4c1010a49240bb900902c640fa9b5d1290b054da604d84c1010a0f441c58021060a1f241ff936101994d9e1c5817926cb00ac00c8120a6c718243a386e10dee10d488d810b02b605e29b0c16302ed4d7e062838aa27713043a386e122754d76260915ca6b7103c260932b0df21b8c89d53598dfa1d8c30e535787f64c463e483690a010e7604d84c1010a09ac89983ed073a0ffc988816301994d561ed85a0a6a712e486253518bf611c2942c5150bc64a129a7c5f708e14d3621b93478dce1c5a99bd24509654cbe2b489468c7718ec99e517b8ba2172c2384fef832203fc0b44f978b7e10d26fbcf7f1fde) (ReplayFast.packedGroup 6 0x463444283350b164d5c25f9389231a05941ff80cb042a0e2c00c831121720dbc19b4ce982b612ca1d3c5f904fa0b241658fd902c605949214313862629245138a0706f20e9c52e811319d149462ed858b1f3d0e9e513930f147d0c4e0548313074e49442c88a5d218a12fc469525186262924928923314b949461bc8a3f083a102c5038a5d146a4e8c264922713e6492637c86ef8dde3f721d3c3a7066a0f161828388874f29241d38387078a0f4451f8a5b142e0f7c2648f7aa37710748dd43a7897a0e9c22384a314b93e8e37786f8874f12f42c585dd0ba2107c29f838b01720f141da804f24a10c4e189830506560e22189c0a914920c4c2ee83a70b2243d446943a786f212f41d3844708fa28fc30587470dee3dfc8698a34874f0de42ea8a3f25de0e7a189ca490152281c1d383870712032c016801906220c4c1828217231a4ac430c844708fa285c51f8a5b13e60f7c2f38b018c121d3c38584c909e90e9e2c590f8815302a458083a69f17400c3a28f890c42218e16891fa874f4d2c1c383d1078a0e9c0548f8b0b12218c7d1934f249243129a7c38707a20f144318b129f474d2c1c383d1078a3e2c43183a71f462bfa924c4bf11f93e8e1d3838707a20f144318af5070e0f441e2886307120c4400c802b005a03249ab8fc3074e02a41bc85e111fa12fc9aa847d0c121d1c3a486f7073e49242e7827d27493e2e1d38f8b0aee29727c5d34b074e4d3c5248389005a0e1c0658217231a180c8fd82d1147e27cc2648f8b1f454d3e1d38a06a64b161c86251438992450a1d3c577074d48160e3895ca377125c9a75133899645821d3c0a9074e2c0625b898f0a090e9e1d3934b070e0f441e283792266218c8dd856d160146ee4318af896032c049028b0ea2674d2c1d38389005a0e1c065821706f2282c8c691fb05a215b45128a58a23b17f429285d69bef071c4b34d45899e13245cc43ed9fb20b2219bc4bd010a0cdc0178305076a05ac226424f859e0b2c1278216874f4d5c05483a726920e1c1c483c5005a00ac00c831107da12dc8048d4487db4d241c4802d070e032c1e283d110c6085c8c6831300320fb49ab8fc306f2447425f935508fa218c6fb850f0bc218243a390230af937de2f086090e8e1d2451d8a4520460e7c91085cf1bee293a88ed349070e0f141e888630712032c01580c9010a05a48098fe892c3071c4b043a7a6960e1c1e280a9074e2d9625b8504874f4d2c1c4831306220064016838707a2032406593571f8602a41bc8b65264a12fc9aa847d226617848dd9145005a1774811911d041a0e9c37b8af31efe12545734b65a6960e2405485dd26b612fc94d8b6514054d6e1bc88f711f223d42b284c922c223ea899c50f0bc244ca9a5c0a92693161c87c532d84fa36d2988c4cf17214ba67cc8604a57f42dc4a851c98bf6175a899d0b713093ffe2f090b711552b4e39387130a8d0e7e26486f90ebe452c1cecfff201502a6054839f144e02a41cf8ad3073a2b6a5b2c58527092b4e054839f144e02a41cf838707a20f142c4913315b50e7e2bb839e944b488481291be907f176413e85f90bad0e7e2b9839e87ff2d9410b43ed8b0a0e1c1c483c507a244cc9c2439f907e02a4569839d1456161c1ce80a9073e0f441c5802d00560fb406382db04a20b2416685c91f3e05a21f6c217231a47221cfc587073a02a49ab8fc3010a0de451283c507fe0e7c1c5861b005a0c4c2e485c324be0b6c1648fd907d9497e066821705ba0b22512c587073a02a42d98267144a47264f485e70c0e1d1c3888a23267e255a512cfc306f246349c482171fb200a401681bd071603240b48f9f0b860fb62b18a24873b161c1ce91c907d90e76135858707392b4e41f80a91f860e1c1c480cb078a0f44016831310c6085c569886314552b4e1e283d1231a218c4f485e7078a0f44431918d01960de45698df70b9e17ec167815b26961bdc50f84b3082a2872569c863144b46ec51248638b1244ca41fc0a910c620fc5698ad509920de42b2916115b14816264916090c702a44318adf0bc2143c85b897ea377178492f92209f9f3f3c80151b7a36e48ba431c0a915ad20fe2c28863107d458691090252679453e9028716a23f12ec0b482ce948f10345c7483f8b0a4e1a216c1c712a5024e260809284cb05bc11940a984ca10b495f82650b0e0e1c1e28619085a16241c480190b0a00ac0548379107e234c280847d148e28fc090817902b64c8c7f6c319142d291e5dd936917c920fe13286190b12161c2168387078a140423e8379107e143c804856d27420c64917937b0e1e1bfc9c6483f84ca16242c28a550f9f4da451d442d8aee09942c48379107e0de413285890b0a161c1c383d1071200b406582170192185452387cf231a4eac2f08fed081e46ec2878a1313de0c6413c862f085a1b7c21b4fed9472122c2f08a1113da0c6413c8609085a1d1c37093008f9f00b410b831306223f0c3e783a7874e0b9c16485cf1bef07d42b14a47a6b62952132c57704c90fde089843484cb09941fb898f148e263c9b490091299291e804892e87ef09941fb8a4696cb14849744a4786f220fe51f8a49261e29721fbc26507ee20fc1358a4687ef0e1c1e283d122660fda523c37904ca4d2404d8af516ca4dd21fbc37915ea2bfc9878b1284cb15dc1fb82650bb6)) (q (ReplayFast.packedGroup 6 0x434c1be8a2712c627cc1d3c27902260e9a1bec37d0a1e12742b78593091a3c4408981c7050e256c4a8840f23d217b4900437d92ae27a40e393ee85ff13242668a3f13da256c28785ed04f2071c97d870f0e321bfc31786990afa0bfc146837d0226043420d86c690af125c8a943a7891a48aa054c9f9041e02a426f914327463f7c51889f1090e04bc74a86111d0902a64fc820f09be0e9c42b80a909924e8c7ef8a3513e604bc0e98963038e398a054c50f27463f7c98380a9141e071c1438959099217ac20a873d12a23f763768fdc941f13249f08a0f06f6074c78453e18992074c7318f0906f604bc4f353078bb2164487a93f09fbf465c09d8029050a093a42bc3a709be27e49838857099217647cf93a31fbe28d44f98487025e3fac74a84a3144d4c1e1d389f90992143c9d19307038e0a1c4ac89510bd64f829f9d1d926954fc626493a3260e071c4ac89511fd6255a983c4c927464c1c4f593ef8bda497a983c5eb24bf18748efd02923e13f7e8cb813b027a477c7ef8029050a031c064925e874f28fc85f850f074e1d743889306874f4d2c1d351aba7d6409431149f9a35627e29f4c5b7095d4f1e25f8a3c93f327fc4fc9355140d46ae10791ab1405462e264850f0c46462c30e5307a5f6256a8d5c4c1235627fc503850f21a627ec089930723d2279436f827d0dea4f1c9c65307881e10a426485ed26961d7437b873d23c209dc0ad938ca35746ac0ad9306874f4fa454b83a705a2188a9f4c5eb0c394c1e98389fd13fe4d662f5935920b946162f5918509ed2e3626484cb171942fe26490bea7c34d2c20a91d8a3574fa42e7827d050a46aa983c4c9260d46ae8d584a327c14fb695593eb8a1e15fa9f4c2cf041a083c5018a070a1e15fc393870d27cf10b48f851cfa39e093a9f2c51527c717c40f08546a7c313049e9538da71a093a847cfa308b90fa61f4908ea7bf446c9eed2450af94f6e21b9347245d4dde1078a02a6470dec18c905b26461b940ad871b26ee0b3a908c2b72421492620a84c7249241729ecc6f50e1d4f5e18c905b27ab4d1c29943d388ea11dc1e984e4a2cf459c37d53d382ea05dc9e8c04d02410e5e2788396a79f040c09d5269a4d213d29e6c0c908113dfe7d18f7ea7970f3c1c353c98846175a9e3c15b23c14f161bc8315075d4f0e00b802902414f0637c86e320b54efe265933ca77b01440bc53bb882a131c7ee53b9853a0b2242bc8570f3945ae167916b05954e3600b80292719083e2ba820ea69717b430e51298bc24d2a506c3cf07091f0e106857e8f831d3438a85468d071324803431b82b605d2188c11323d1083e928820f1486293450d935514b9083e1889251141a28e450f8a3f225227b413c85e7091618243a28f890e8e408c37086930f821f0c50893b90b761044209811326020a3418d857f0c3e09040d3862b0d06083a894c311143e122c4ff8a3f231a08342f093bb0b7644a42bf53bb8bc2122c304874727731b841fb53b7835e46f2506d25126d228329d9c6250d5e0c829d3c20d274d283650693b306224d545134a0d862228329d9c31114414ebe07a93aaa75b091417853ab82ba199c31653a986f64caa9d2c40f1f214e861ef85a0a61f0dec98751e1881e47828d8c3270a7d0ce68d88606813313042c5801901320ce47e4539185060b22149c5ed05254e360908174a09b41347fe8a9e8037020400d92f0a70f3f841645385803e06fc10a80cca6f7132c7f553758a2a15fa9afc5ed1fa522161bd888485d70964175535b85920bc497ac24501ce09ca978c2cb059a020c7f052b1890e28da8cac08101060b328c1c165049d138605c84e0a173290c82e8a369fc30a0c142802e9faf14840df4fcf819602e41394fc9a5e20eca384c2c91fc2175a377c41d097e4bd2188c32f06210c4e28a9195237d0c467e790b9097e0c444ff8a432746431451e92b113da162c5168a410bda2844265918286233f3c85c8311097e1324189935b0e1248b41bd8a1b13f228f49d18a0f13ce17ac20a861d0dde1d7a384c4bf0b163f5c7e483db0e1218d42d090c514bd4d6e5038a5b14ba4e8c86289f30b1617b48c18a16a31716dc168857f095e08349d64fc9897e162c7eb83b307b613d423e8447089e17442ea816b1f9245427e7d0b9062612fc8c5934f148228441ef8fcf26ae28b27e7c4cb090a3f3a9abc41d25e94d561bd922ca3170c4485c83131fae0f6c9a78a410bc2462a9a7c5e109924d2e30387451f1249fa983c4cb15c14ac62c290c4a17342e451c524385b209f492150b9865e292495884bf24a229345098a3d06f642e2958c32f06260c4425f8a4b14024ac4509837b0f8a178498383ff13dd4c1e9c4918d02b608347ce87270e561d2437e86091f2211f4977c40b088d4ac62f08fd707b6462e2d0915da60e1cca899c735202128f620e8497088d0c4e25f858522b90c460428311079e21b427280c703363fa2188c31306f23f0c188918b2376159c9168a2d226628f28c5c3110626462c521837920221d1c81192210ad228f28c5c3792459146e2658485200d0c467e1831301520de4500831113de28e4525851b149a46ec85cca2f110b105426791910959146e51c87c506f20ffe2f690111f1a1d1c3a6874505a60b5481186351f1216042be85a30b42462c28d80e323990cde267861c8623) (ReplayFast.packedGroup 6 0x41d416891229fb704bc74148a5874e27ec9b489fe8dbb092417345c1a3264faa1fdc4151fb50e9e05483fb04ee172413e83a70b823f7c5158a5d0976290c909840f0a1e1b7482792068dbb12ec18c86dc8b830fec1d385c9015212ec90480a90976170424c920a875b12ec30d83ad2011170613e85c904ee02a425d861b1456297405484bb0a1e413c52183fd0c5e170436f86fd086a042c95c8175075a056c8f19008874f22941d343fba2420e9c1fd8a5ca427126485243fba2420e9c1fd8a432646286a904c5910c350fee1fd9121074e02a425d8b85163e2da41bd9097093210041f78591070e336c30d512187f602a41fa80a9212f12ec84b50b98e224d02524c4bb0a110fee1fd83a7217244845d58b4d1792103418c84cf08661b7c37a84af02b62922890ca4902b644849918a42a2432ccc59483fd099e12bc37c86e325f91b765998b29150a133c36e50b987f628ac1d3c3a70151292605484bb27190fee4528a48875f0ebc05483fb09760da42844a4994ba290c51b85eb1491423e2f586830c391b7620685f3025e1b7422e815b0dda05d43709212a09f17ac2f68a9e9f171b1436a4a4b882a1b72524c4cf13e618740ad875d21720b3a4f9c5eb099e1054827861c914b02a4450c4bb0fa7129490547d1817213a23e2c67922f90e9e25d83a721890ff6207841516b90fae1fe83eb01990bfe25f8448841f12245c84187a48a3e42054c1870152083c52240a985fe124410787c50fa209f417f818701511f463e887c511420b648c687d31b6a06f49d6821691430bfc248820f030e0bfc3e280a9947602a47c547d3841e0bfc0c387d3090a28c23e9ca3b14621794263841526f11f4617f8187041e1f2c51d84c90bc2448451147cb8916288a3e3c48516a91f160c3937685ff083c0c380a914a9061e0c38a49030e0bfc14282830baa1f4425f87c508fa112422381190f8e1f2c9fc47c58fa61f44287818705fe09f43e289ef1472179c304874720460ffc525934923da284a1ffc50f2306401c25483fe8fa702a40c38a4c8fa31f44847818727b11f46847818705fe09f42878a2113de482451c418785fe0a1414185d501524ec40c384bf0fa211f422484470232124445288a127f11f4617f93b10fa209f405485e1140e4e8c51f47d1a76202a452e4187a762423c0c3848b144d061e17f827d211e4ec42f08a3f0fa61f4451389f3081e13248c186090a22144c3a387450dc21bdc7c4905b086a4784805831d021e061c9d553fda16e255a9fdc9ed26c627a2334c0f50cd14fe6191802ea7634ec49a78a2ca517103c94553f78afa491425853b1a762423c0548a4321a64d5450d472586f61c929d8c50f05fe09f413b80a913ee28dc5218fdd8be6131c20a873d1fb90bfe17f8a4927ee143c9d853f785fe02a452652cb8bf6175c291c52325954ec617f85e1276116562ca8ae2a7b3123c51052ef899e0e72378c31525dd1a0e378845c85ff0bfc24886829c7b0a2c71e53a38c12218e2648862a6f30e7430451cf881e0e763a387450dee3e241ce84aea173083481193ea9f1713242f08f8a90c71d147c4886320151a0e85c868305fd44863ac82d10596056c89047598bc21d6285cc2ff092228fc17f850f06fa41369bc852c9e2708f4071901e945b28fc2f0850f216e256a384ca1f13da28b4206918285ff02a4107908f0bba4e8c17f841d27b2413416c918d271217fc0e9816323a21c2410b80cb09ca13244b381c71e2541362ee841d099241340ad84c914ba27dc28785ed2172083416482d10c421d7437b914b06f6434c50d50b989924ed2826c2cb059e473c168820d0bbe18843ae902327d6297217fd3a3015227e49ec82ff231a4e247ec815b02c6490c2fe84c9209a1bf485c504d8ec64cf452c42ffa74602a4826815b05fd413626482cb05a241343af8a5d13ee28dc28793ef882a4fc217fca37082a0bfa9d1c0a91485462e24a9152a11f4e8c0548a4d0152423c9ec8a5d0a1e4fbc13e89f71486103c9f8918aa7df02a4521840f09924fbc0ad93f5a3c24fce37c86e306214fc613c85ed0e3d4fbe9c482cb13ee0b4413c85ed23b23ff28c5c6f90e4e1d7c8c553e1841a46aa9ecc0a914154f5e2c383b4a76b4d2c812857ea74702a41078a54a64b41641f153078a1e48262079182a3d31ab432351cda6fa1d1a890d121237140fe81f93eaa36b08e48e651838bce4ed217fc2ff0a1e297217fd0b913ee0bfc37c508f815228aa7ccc6051f3247c27efc5871f3d1b762f986dc941f4f648da46dd825e1b724b1c20d0b051d5e9a392da8dbb423c257441b8eae1c3a054c20f0152106c52246c7a4121cba20dc0a90836292226cc0af0dba136220dc41b0a1e02a44b193a30d8e28e44f78a210bda09e4207862f0e1e283a1f6c27d07da4bfa20dc963274602a42878a39145e106c4f74a178bd61054267904f0c41283e97d895c93f300a48c1441b8bd61054267841a92c702a450046c78bb2083c25f861b21a60e9e2bb859086fb071c4ad42ff84f217cc38f40a993f24e8c10780a905fe28ec52889f109924d549a58a150eba1b8418890d314450bfe10789f901520bfc2bb93a30bb2164430d84bf03a60e9c264837d144e285c4b181c7091a4f5a1d3c9ed12b60e9c50f441b84f24fca17fc4c1264a0e3410789f9015211449d181d305fe)))) (q (q (q (ReplayFast.packedGroup 6 0x48c3d1805b0f3a01be26584c91091016e09180c5018201a4033885b00e2016c73384e721fd016e03887af0246019c0328011003e016c689884504021fcc72e81e103ae15a444c405b90b61d9c3d180c5018201ac032805b025e04a409687f30bfa2264273883d03ba077c6aa806f1eb501c63d7812310b61d9c3d180c5018201ac032805b0022007c43080710ada15cc44c889303ae071c43281dd03be139c41e8129025a3c1c0378d3890cb0314060806b00d23b8c22d84e71dcd01c60918071057a1e8c06280c3018201a42fe84e7107a166c79c407182461ebc430885b0ece1e8c06280c3018201ac032805b10c61fcc2fe889909ce20f42cd81dd03be04a40968f751ae201be1a0834300e201ba431c28f0579218615e88458f46031406180c100d2019c03285fd09ce20f47388d1904063a6473e85ab0b3520f6265885a8247048c232c0c5018212542324123818a0304091846589ca46a2091c5fb0bfe17dc2ef846502462264418c7f304f21e8c422806b00d20074008812110de044c2648311081e387471b91e30dbd206e26491ce8247177c23e87a30c1217dc2fd85ff107a219c09188630bbe11f430487470dc2170c418886b02264c042b98fdf10c20c6440d4123803a004409182bd1c9520f641e936310c9219e3d185df08fa18243a28f890e9a18d438a87472046016c80a933d031e13246a18866a38b125494a50ff80d601a4790845b1e51221e03480670ba6172c15747ff806e471487f47a38ffe1e8a426c49d23511ffe3ff884d0aee221a43dc711204645f443ac87b27d521363ff8573109a21d243dc1c1041a08ba426c84d10f6220e28685e3216d21362b687ff8ffe031406185988fff1ffc441884d110e4a242ba8874a51315bc43d85e910fe46fc1689335251250860e39176a66b01a403382b5055121fe286875d0ebe1d8438887130c6a4cd2426c883109a21ec2f186070e8a3e243a686350e2a1d1c811933d237e063c02d887f1a87178c91085150afe168489983c10a8e06a4a10484d910601ac034805b0ad221d46a1935d109a21fc80887451f121d3431a874720461c442f0850f0c3e49fc8f891330afe16840c784d50386508607191b49a871784034856910ea01942858f9b226608140ff8d42a22f17f42b1498f870e161c4c79116a83f15849a452c989724b228bbc5e922ed441604d91048fa712e43e952a58b1e4a928a8c58b22a100ee069803a8abb0c342ae541d80924002a0dd1210151506613482630199505e3888532a82b127c2814edb871e3b6a7fec4c91ff9504e8c682d904320bc2993d35b264d436e040807f02e5006e0408083017602f486d801aa8230394050540f829a0504688540d8ba6172c156540b881e10daa04c17b02ee03e48d253339a8a4ccc5db53c9805e059497853c18bfe4f22958d3c126552c5e2488b16a4f74ac45265277a4ee348c93d8d00a80f020404182ce9be702146f9540583360b2aa01c3c909cd09c605880bd04e150060c88138a063031c8184b8f85b20af21d3cb8f074e2eaa9ffc6f5229537ce182802e9a0b4fe46f98d05028e37929fec9a703c22db29fdc26b04694fe69d88d17029a394a9d8c1410286349a9d5c2bd1ab14e8e15782ab032e04e23e8c0b50fa119a61208668a4e349c48d4538d84ae1672523c3fd148e2da2777c5fd26b6175a6a4cd491a623bbc7705385855e4de608185d6a64f17fc993535b84fe4d6a9bbc29b0bad3e8e23085d69a933e8c6a4535b850200ba9a4c25503ed4cce2658b8e96bf4ccc5af4fa3840a07fc69d4ad195a23e8a9a0c4bf1f0200bc08b8448a3ff026c8ff4b5f96a6133c5af5307899613244d94d499e2e3bbc6a452bf80aa0482945c4bb218903ee07d80fd0bad413e2f0904ea20b1304882524585820aaa904c0f902ed478e2a1862ea1ab0b6c86a51218976186a7d1cfa315bd2b462478ad09f73123c7dc50e180220084032806b067a0dda2e0c5c10c3d3fb685b89ae96b3123c5ac4ad189122b427dcc48916a10e061c08fb2975b2e1c2418bac9f47120c5764381a22e0e047dc49f9837a11f44fc4a1d891e122450e4b5989122d6251fc4bb24250ebe2f9841506f6133c1d78fa30959283e25d92088e1311dc8708470837b1c2405481bd097642920dec1bd0bba02a425d92090e1227e605488a587ea2922384c1bd093e02a21ffc20d07fd160e5078f9087ff0de42c143fb8976140a1d6c50f0af90e9e1bd8b28837b06f405483a7080240242629006837b06f405483a70976289c2f086050e8e1b8437b83fb0b92186c2c88a3f081e10d408583ac87f717843028747144e28fc1fd8fed22bd0fee20785e101524d0430243ad897605d40bd815b23c60eb21d7c4cf07f506f628780a9074e12ec0de827704fa0ebc1ff85e125161c221ffc27d0a1e27a42f393fc875f22940de827d04ee143c1d383ff2242178494541bd8a1e02a445283a7097649140de85e1075e1c2498392be8e13143c9098708875f178428793fc837b27e405491f5097646349c482d91fb2058c178826704de085c0e98017037a4e1409083f302f6402405083cf0b0e0eba922c8a50a1e0e9c92283ff22421784207918327f54d061ce84c526470fd480443ff943e28a43de83ff13d149164fc80a9231a0b641788245042e4d6c891c01702424422890ca41202a) (ReplayFast.packedGroup 6 0x42ce2ed90b2a83f507c2b0802d06a952762ec82c128da512465c549b98fe09aca4952d187764b4263fc5d904d60b0463f826d0bba09ac62993d1029a51b2a31c28b185531fea4d80dd0b12518c01b85d904d60b0460c80890c9640f4039820118fe15b4a4a549b8bb209ac16085b1196d524602b833c983317641608c18a89f01442ed85dd289d518e13593670bb209aca31826d04d65242a27c305289d4d9e2ec93669c6f0e3c71b54918bba05348d2946c84db176413582c104da524407b8c41292f051c629549184da09ac2ec9490a8db17641608c2a80e30bec038426d802a09b41359496a8c3176c2ec946d28c212045e981c713a151b62ed85d90bba11fc242946ca933176415c8c00a92f3ebca495495a3ae475411954938bb20b0460054918582314c0a68c2aa91f0b3c0c982c890a3044c48943a387463ce241cc0bd016201fc0418275046120be417848109162142417c82f090a20e2a46c40d090210d2a45c49f214952261979356a2ab12dc24f9154a1af01fc04190d6a90f038c34053dd86f64f7425654858baa501a7cfc58f1f3d520e0198736a1b3020c04090d8a9031b04a14516d894645b2a3fc58921894ba6974922e87630ed41d8831506f245a2a3ed2330656107c7e45309a61208c293cc58d067649e2a3dc23328f3039c04f54778bb61faaa33c5db28cd51d618c922ea8e71724a03547181ba036c654546f98e616c463341eb834a08040f5546d96f6071c4d8546ba40a2912a34c1c7117d519e11281d2a8cb176c2ee8957038e288aa24c47d0c2e17640a2814f02a25124247849118a630e45fb82c1057a0a7c1788fc7189a429ca30c5db0bba2dac0e389a6a89305440a7810b2892185ca30817aa8c70b04629544982265122a30d0ad17ed0e6e1ef839aa8bf1314894545da8320bc2a2dc31b095d516614593988cf319e429552b38d7e069411d92b2a8af08ec6575455834a514e11d81e8a8a311f489b8c5b09de13cc670544f874a0cf2a26c3591961512e0cd8502a89317642ee8918a88f044c48c53f78bfa0aca99bd3f706f63e742dd9336a7ef0dec9fb544586a24d728efd1df0c3d0ce628a8338a887096443750f58bba43d2a20c5dd05560abc0cb93851b6a04e28afd15f228950fe10982ce866b12f419a8446a64f4c9c0175405832a5012692c0db01be038c692543d89e2068239dc23d0e75494e2309252a22b06b488a543b899249faa1cc5e5098e3f42341c5eb0d061882a08c4bb02d1350e25f8d42808b0114a08441b881e143c18c852b06f6106aa1bc055088d50d620a91eaa867179c303542387ae508aa18c4bf089950be2f48fd2a85b2e9c2418b80a857034403954298306038432d53e989923e2437a93e90c39509e25e844ea2bb45742d35425838e27c2a11c2570b3149f693e8153028e3a0a6a6cd4d02a6051c73d4d4d9a9a344215dd42302a60aea6a6c1491a99508e69b81491a190a8e0fd81f7054606e2a07c029023550067dd9114a7b312dc87b53438d560f8a99ac1b5214541f683e825ea603090c36152e185f60efc1a35295a136463415e528d833204f23b3c767281e33fa340c1a70d010d9e1b385088d6b1ad4327528983323e9a93ac8e3116a078449b424d836a09340fa5217908607ec08180c7026d483e07f94009f83011c7e051e3808e04828ecc3cd06160d5287fc24b211a11e27f4c77b23aa14fa79cc30514193c4e02f8061052d3b9e2c4822e9dc703dc09d4e9984aa07ea738c1970279395637092fc8c83036c32080729c6f0ee41f24a4da3b21882515ca2b091a29326fac49127b1379e85c91f09bc345f444c871105a21cc490d4d718b42485c29542eb9f1a0bac8994d65a36e0eb41c785a085d70b441754d439f02111a69cc3bd031e3c4a694c7150ec134660c782d310e9344e2128476913346fc814917c9127178428a90111f1a44a43a3874d031e408c38a86350a8a018c6a1487581c60ef480f486f8a1e1c0438d88750a5921ae80982f104b244ca433d3430af9219611d92e090c31c443708533051610da42dc2cb0b920b340418f9f0b1e3fa2424c16b02d11a9602e86a4908706e40fc468f81c609841f286ab0d1d20f61e190ce90630eec22c90ce8fff0efc17d83448fcb03fc4214767829a051c6f042bb828e39820efc0db00e501c610087fe80df01c40ef847d00de401a038c2bb0ece031406084e70f4601c441e80671a521f946fa81471bcd1f960a1814d1ca901c603887a28ecf077c3d1801d002204843b384a310791d9e06280c109ce016c3ce876710c61fcc0608069003a490c409476780ce1d9c90787f28ecf01a4033827d055d0aee42d806f0f39077e06280c109ce016c3d1806f0f3a0aec42d876710621f9424881de906301a4033876705a209f4159476789221d6215dc06f018a03042738d650f46019c243928d1d29016e02d82bb0c061d9a15dc7a30576124415d80c50182212427288309093121c3d142bb80b60aec3b348318bbe216c2ff85fb2352226424a88308ecf1e8c409879d0bee132c3fb42bb80b600740088603200e13143b387f70bfe46a424a82bb108b0484725476780b6401c3d184c70ff507960f2854682473a1493a8d5480b71d9c091900700b51d9e02d84910f45077e03480671e6e0a4474a4123824601ba038c4cb0f3901be03787a280b7)) (q (ReplayFast.packedGroup 6 0x19d603a9293213519ce1208075010a42546bd8d872056364412580cd00ce35cc0be91a31af905f61dd817f19d605f402e820d1b020ba46c194cf05224b4482381ee8483361c1209073076e40ac0bf8ceb0ce635ec6bb80d91b220f5c1e886751b1e362435d807d1e76406ea578d828ceb05fc67594c307a219d46c546738ce61864a6494948ca7093480d82328483032c60992af076e032c0bf8ceb00ba5284961821d044e35f46bc807b034e36041748d771b0603640c182410ca61962839d06b1b21419e2d58d908ce7437c6c841cb8402069401b94a5039619cc321502b8a8236442d5859283d707ac6bac037205520c60dc81f68fcb012c7d7446fa96e35ca0d0c04920cd05fe6bb817f29a635ca0bfd2b90d7a35dc60981a1030a060c0bf8d8f1b0635d4236846f1b0e20c46c483cf0fca0e14161924e8d7b029ca6c41a1a13206841b68d8483430eec6bb817d014e0bdc35e90731b1e13c40d046bd85ee35dc1dd817d1b1a13cc0d0cd77014e01d409c8451068a1af433681a09f7f0eec7df41619b0e35ec11d806302fa0edc05380751b220f441eb8d891b1e01f417d94b90cb21b0c32a90270c7a1aec1a294bb08a60a3c0b08d8ca36b36441eb8d8f0346018c0be83b7036a35f4a5c91b4a3874bb46bb90a39b020a84929509d814e46b48108d80830308ec0538075207a411c0c091ad051e04da81bc139026e118423593768d9352ac675468584aa155c91d44e3830a470a1a3c0ef068d05860b094d6814f029c6b984e3294d19d68458d888aa715546c844e3814e53020b0c16100e5060610194cd02c3000c0f340ab830235da053c0a701e600ac07f8d7500f202ac2a98d91049609546bf8d7b0abe018484e84e31b0e1b246c791011b1205841e090368ca71a146d944e3802a02ac05b8d9104aa35ec1258d7f014e3ebc67580610abe154c07f8d7500f219d431f8653077e0eec6c48d8b299a138ca6d46758156364412b82511b0635f412a8d7b035219d46d9509d9b22040c0808c130a9942661b18d868aa703fc2a940ab9b2202ac0818101182615342ce415f87aa3642055c0ab1af642641db806101fe35d403c80a701e636441eb83d11b1e36240c4815ea1334264a4f8ceaa13305f495c46c988da5312335c3bd078652cc6c340aba94600a40fa40a79b22029c11b80292145029e11b801d004600a403a8d7b047608fc6c88d7f1afa029c10b90990b31029e6bd8d9107a236241ea8d8705f60f5c6c7801d213a362c11f8d7d047635fc1218d830156029c079802b002a008c7f082c51aea12ac0b086650cd61b2443b8d8525a635e40d2862b006e0db4675509d9b2201d41e5909c8cc701d4963829f204235d409e80f308a211a46c394dd1b121ffc35c866302c15376810802b22023642a6cc07502713ea60c28fa8a99f360c0c58d73293a0a6c16454cd8406077a825c17d07b6362471c83b907c50d1e125904a82fb03846bb407580ea361c0be836319d505f6a6794cd00eb530c6c580751af601840be80c9018e0eeca6a8d73032e06440cc8d831aea363c6bb824300f2038432a86bb1f52167ca6c84531b1a36441a385410b35536e01c8d84a9b301d46bd94d51ae6065c6c1824302fa06446ba80792986362c6bb80e10332363c0308fa90b3e0eec32a86bb0192031c1a585410b363642a6bc37519d553566bb8147294f33aca5381491aed530ea61837319d553461af8d86a9870dbca6754c19aee494e0a38d728abf037c6bb4075a982157c67594a300e9157ea6080c71826533c6c88d81054207eca61855f24a553066c894d1016a005c7d78d77298235ca03ac0c703ea02d403a54d38292529aa68c0c72145533e6c694ab82a635da1a3c36929560d1aa66c3611b0d532e1ae8d8aa993155c6c854c781ba1a92a62c3d506a904fe0cb813ea98707d4014813a86ff0ee417c837ea6f304049bc502ba05601caa60c14719d552fe0a394bd826e35caa5dc45108b652b2a5cc1851aed52de2368d8e9f530ef47d454b386be362aa54c06501d6033299ac183047a1b0a968c07b048219520f6d02b03d9427611d823f1afe42746be51b39b020a846bd483181c2018c1dc807d00ca20c46bf933529661b5c32a8183030a06040bf8d831b1e35cc6ba80ff23664b448398d8ca36702042cf8d9122063ed2418d4a91b1e0db48d98d8501d603841dc83751f5e363400a90d10dae1aec3ff883108a235cca5ac199027152a61b691b301c20ee427883e30dae1aeca5487fea9671aec3ff8451296606040bf8d73241e35d2a59d33500c601f41dc80e10d861b4c1ba80e107723634a5990d0a66b08dc11c823b1afa35ec99a8d90a9670db48d954b1806e5292a57c2e91b0152b609f8d72a9570bdc6c254a988a6529e1ba8d8ca94b037403954a38542360295cc3731b151f960c0817f1ae635d495c87e4a943304c30d549f81b235daa4ec7870aa735d40bf8d768a9b154c2a6504589e613b47574ef1891e12445b545618ac23a62691cecd1a46052c7274ddb829605440a98dda945737d45154eeb8226231a73fc41527b9353e73f8d4e9c6346cc7184e399dd638e41c98d8a9dd70e541c78d889dd33bc4774823d1dd53bc611c82411de131fe06e90451c6d09b663f826b29260dd4136549b980a513c604426d84da09aca4d85dd23c65272a0fc3d5283d) (ReplayFast.packedGroup 6 0x47ca67bc14919ed4dce03f822ca66307dc8eb8247045904260998108a5eb107409252ef84ea08b2972c5d310612c5e2478b16a5a70d6429f50678bd2419a424c28110914b0e2f5939e93f314a44fc41bd8a5206f295ec49f114949ce1df927286ff0e3c1bf50df896e437a609c4b918254ae61dd90cea55f086c97a516d897a45b2773c26b1dcd4a8e019942a907b114c41e5159892a456200dc02700354a4e2c493faa4fb0194a0e525385024e12185c30b2661493e948861aa49705149d8401b8026006a88ec27f223940060e981d7035e47da7c5c053200121de1e0838f09e221dc7c5872ca48f12dc2508500a4770dcc1b687c8a46b094c0fd515f8632122c8af474389961d0a918c58921e947fe7cf80a8a393143428c93b2a38714a42bc51b58b1209ac6c593faa3670b6489a51ad812203c28d3c6111d95467e3458476a32307cc0df511186ea49da877c5e921cf21fc99e50df89421122855c4bb21560bba85ccfef05951cd639a8606a147042c18d509d8a1a3a842d0412d86a217ec20e8470825304b40949032a13314349f14fdb89123f6a7e6c3191f9a4d1c295509588021412839c5fb08ed419e28a8546a097100425350378a1a4cf46948f3ea05742e491746c78d8e168280dc4bd088d405e28e91c89f5b11dc07b87089f4707ec12982c890630ab4157825310613ac67598e67028e34ea0c3c37b030e15f2751c50d0ef53a86399871327c5364634c828c8d6b0cfc23b43e587760f9218fc03f063e1ad40454d8f890a3e626c6c4852545362e0e981d70b1241c26c4c467241d361e80b86229b0b127c0904d8387ae4e32679c147029233ca6c0c66b0a4e3f8c9254d5d8aae3a626adcd5d0722356a699c033007a00fc69941a1843206826bfc38326e60dda6bec3c1234d34b6a5283bb1a5935ee0bb804d02e935e6029804f02f135de18c93da9ae703f491a4d71a15e4e341644d2381f205a2675c04d26fd31fe026809e9827170c7d54b5396a6304c69082011d61304e10281ff1a3d2d4e7518d1d04063a82590c5eb273e423c776876302824442569c7110d2648c42964849a712463416c80ff23ae0aca3bdc3190a551b262db84348d7b163c11a46859fb24fda33ac3510ce71264239466b8056006408d46638226245a2afd2bd0abe123c2488b528abf4af42af8b988c630fd47d6455fa57a12345ae45539d0238a40a18d5088df2e2c2658bb088d72e345da4461a442145456943cd8bb217e4802939d055a0bb43bd8fa3241d0a461bd9191096109562868d70848349f469141e78656509a0dcc58d0a7d060620a92ee82ff0c541bc910482fb066c27341618b1e02a20afc58f23fd02ae2e985cb0555029e08f927680eb03e4424400d89562c82003c0e121cd000600094d51ae5000e24e82c08003000c067817f19d6017405380750d7a11446bb80010d6e001ca5f8153214636046c68d7b053e11a46c18d870306090c97240078006001c0778d8b0d7a0eec1de94b71b0d000600386bd02fe33ac60980011af6470c2fd800d1b1a11840dc9055000246ca006c17f0d910006369863d1aee05fc6758001040235e46c0800d02a63632006c003000e35dc0778d8b0d7a033c05c80a700ea304c234846108d6119c81b8d871f76363c1dd919b09e20f8c6c2838d248e412a000c003000e35dc0778d8b0d7a11440bf8ceb02a6363423484671b0e363c1dd81850002090c6c086631b05001ea61817f01e2000a000c003019e05fc675805d2986362c86380012949000e0038003015635ca001c6bd000e000c6c3817f19d600346b9818d1b1e118c8d6400d801a360c0018d8702fe33ac234909c801b001c0018d870316063c237400782c2362c00680031b0e01ac0af817d1af608ec0bf8ceb0406157c0538075030235f412a8d85007206a4352863d00fa001c81c8d8903ce0f34147919f0481095600183591b0d0606006815f02fa35ec11d817f19d6157c02e807b0caa05fc675815f02fa35ec10181611b1640f40d48d850006361c1ab8180835300e4a52416180065342006c17f19d600348d680031b0e05846c783bd299505860018d8708c6532c0018d87077236242a991d8801b000c6c380a700ea04e4236866b1b1d000e148833f02be05f46bd823b02fe33ac101855f00ea05841dd8d91001a35f40418251019a019c6b980ab0eca017432a86a5218e411c001812f03cd00360be8d7b02fe33ac0af820304760eec2af800d0a82364419f816103524e346c141a982fa35ec0d4807b077605fc675815f0476080c2af805d014e01d412a8655218e411c228909903cd09561dd817f19d6057c0be8d7b0476080c0538075031635cc12a81e70cf640e431e94cd000a04e422890ee84ab062c86f417d82fa09546c8417d82fa0a46a618d8a82fb53240be8d8702be01d40fb91b52475098611c826082fb36442ad807507aa48ea0afc15f1b0235fc0be806b00ea3644125906b019a0ba48ca42419b060a44a5e415f9afe057c0be423f807231fa0bed4c30482361c81580751b1619cc6c4817d1afa020c84d90951af608fc8338674847f019c6b9817f19d602ac3188243203505f66c3902b02fe33ac6c586731b12422c35f902720e61a146bd823f03de05f431890df851e52746b94685848201d43428d908ce7362c833867320e5426614782912959))) (q (q (ReplayFast.packedGroup 6 0x16c0348003001a0ad400e8011024201bc6ef80b3090615bc41040b390aa0032037c011003a048402d855280d349c402dc78f00190086006879d098a2134037401f801a004400f9286801b0034037800d00420074008846502410036006805b0f32000c3d7948b10d61eb202dc021003a004421481208043392c02d812b000601a403382e9016614dc01085c920d902ce095805b001a170c3b58021818602cc25d91091056008430d405b9c96016c3b7455380ce0194682412b82560dbc29b87fb001a1ebc001832d87f60cb41784537801a1daa196c4c5263d04ae095800d0f161e1400180c1003a0cb42ed858d0ece4e2402d94110c350cb6095800d0eea1e2c3c287a7065a1eb477f8589271e1d1c43d87aa865b167c1968578873718d443a85a0865b17f43b3412b8eea003403580650bce181c3a386cd0ed604ac1bb83150aa6176c19685370a7615cc3ca87ad0f0a186c11a84bb010e0e6c3d1455380ca01ac1bb83150bce181c3a387110f4e48bc3d5412b8fee00343ba85e70c0e1d1c3708693051e01ac034806700ca007400887650f321ecc09082bd0226154c7138de31c4a387c6808e1122760eec095804301c608ec35247b388fa0c5441d4775801a1eba27ec4c507f512b61c784ac801b003402d84fd0edf0af43b3c00300d2019c13e82d9056513f6006805b003a004403791c510890a56242943885273c3c6b682011e6d07560ff8bfa823b04ac0c78294813f07841494021845209ca006c00300d201943b7800d04d6162401087e1249e1d9c30d4021800615cc0598011097612e404f91b4801b1dbc2b9801d0f661dbc20084b9096e202c24c84fd097643c406094110022008419e801f03aa007408e80c5070a01ac03387750f9a37747018e011c0e38146f480011c160e5400647b38ede004400f87b3057a074440785730b5e1f34634861a8f671ecc3ef8011003a046c00f81d10ae616bc3e690f70eea309430d47df802200743d9811b003e074420080c5018215cc3e68dfb0eea127c8a984e916c91ece2008003018a030c0348067003a0044a458121105618542e485c30fbe0acc17490870b651dbe3b787f30f66030c05982730fde000a443c58b0c351fce00180c1003a50449c447b38ede000c3d9806900ce01943f087f30c3617242e1929105660ba43b3cb5300d2019c0328767110e30f41018bf2910f051c0a08bf08fe7000c3b787f3043a4632431c12510a70d9428447f380061dbc3f7c2d905e11f86008801f221a214a3d9c76f0fbe1f843f7861b0b1a1eca3f7c4bb1c1d1f8606180b300d20194008801f04e607446a447df80d2019c2e485c3055d1ece44380c5018601ac0348599222e15e23b7c8630fe61dbca5387ef00ce01943d982bd1c960904948847d093e3e7c30587e1239a1f7aa53c4bb0bb6186c2c687b29c1f0194033801d0022046c93b4dfb80d201946fc8cfb040637ea67fce0f19fe08046fd52a984b24572431c86324e2127c00e8011108945fe262917f253949c60338065048120ae059801122124b0486e80a09043350441588210fc149b60348ddf1c3520860348067025e39bc034806700ca04bc4108d0e9c9b2d4c6a6815302920aec0ff8d0e9a433484726814b1d8939961008e64a4d740e431e94cca39302840b950e18b1a43d277fc56d0f51204e2f187348d7b026c35e480d8b1a4a2a405c57321c11fde24a849f00dd110e22192be8fb717d4309478f893a129403740038fee000c06180b300d20194008801f0fb6204c2ba878f04ea075c6a447db9dfe202c001806900ce1e3c9c7874d0e8a1c547c4880d0fb60aa4835c2d1237d20369f2880c9ee7179c39a4eff8fee030c0598011003e15a43c7827503ae000c407c06900ca35223fbc7f70ada202a3fbc0030fee203c77f857325521e3a407c011003e529a3fbc067000601a440782d105521fdc3ed47c18a1a1f02407cf8d29591fde00180b30f1e07842b9906b24d649b23b8c5172391000e3b887fb295e000c3fb47fba4e201ba3b8c771101e1fec1604805840a34fa3fdc59f018a030c03580670ade1294405859b296e17a43fb8f731d2e116c4024771901e11f4a5b87f70ff61dc2402c575100a439c3c754b7a352131489488130ade15d43c7880b21de20123fdc80f296e1fec24488128ff712ec23e856f0a02202c1ed942f099e1feaa5bc4512967031406084e8901f203c2bb82c0a95f114403754ad8aee204aa45c4b729154ef602a93bca95712fc2275127a24e16827c5c5dd01f610fc7c549299252133c48e4d9f80ee01f46cf54a78ae6075a271c4f109c552962ff84772506175499354a397c62ef45bc93a51681528624f949f896e113a993d3c1264d3d2e22c84551e9552765e98be5245a2efa6c7c5e51b1d525624589aea857120424589b4a84f0eec1dc8f70a83b0f5c274505381ee414c09c46c98dc21b2219cc5e306714fee02781d69dbf052c76f53db80e64a8c01a8000a7670f441c25113a572420688990cc913f020c44f475380f21d4a271c3b901c2138c840452f8a1a071c2975127871e15f254fd237224e4dd254aca950906123c54f4a95950e122454a53b180f608e432a442f863210bc3bd539f87a249528a8c42102350cd619a85d122a14e761ef85a6a70b122c7fb537f892a047a7a2cefb1e8a07fc79353778216) (ReplayFast.packedGroup 6 0xc4a27dc5e70c0a1d1c388819f2046143c8f8922f03820c540598417a45e0c5428785e70dde42dc0f2c97f018625f20cfd3e7140504762c485e7023a067c87a819c833f162430287470dc21c448f893d9038e0a2c4bf948d1301067699a8ae4823b15b408e898915ce2c0c57e8159838e363a08ec5e70c0a1d3c385851504f2067c0ce870709f604740ac84cb15c905662f386050e9e197c0f2945901ba05620cfc985216e2bea0cec5e7033e06740f28ae5099641b20f2c7470e2247c49178043204644ac3a6871503ca14543a281c7272e07143c689810832105c994903294db29b45389237153e1d341068635243208ba83ad075202a49fc69ccd390b413da62c98f68a6b74d8c57b52e98bce18143a386e102263fdc5784b0d86262c327cccf990a1e4ba49a0c1c1062a02ca8e4c13d232e3b8c05a91c8a66b18dc56b4d539fb63b8c6a953298a2a0d0c2a241e58a2a0792993c76b0426498a882c0a91185059e0118166818b122c06246d189821b42868c0e121a143de0709104887f10fc87b4d9f80f2367a094c05f0251431e03190c6879b0ad41e65321897a51f298fc0df2669001e0c2800683d708040f55031a06250b2868c3bb21a144160c2943c909b080c43247b3a32a1eca1ffcee3109902ce05983ff22094c7602a833ca5eb4044037874ca5e317ec1a8841d092a1c221a9c3530ac54b2e23e85090abd4aa61a885fb083a3eb48ab5209897648248844d67893e359a8b2c49f25423f6a060c315018143067fb916521824782107c491041d4a8609d8ee308424b6294ace7105dd04b624a812ca5230dec748524f842606fa8a1c489091e2d6a7dac4b7249d3b2685092e09d8f0f2c2cc4e4f892a455a6d2c23b0c8100867678ecb1b4a3b1c76480211c9d1e668a18fb482cf00ac00a87b30f3208440b380cca50f11d41ab847a8f8f4e2c3e3446f88de132499051eb881e47aa938c48f15b149b6555848b151d494e25f924f8bf60d4424a841d1f5a462a923c02b08461c2290ec68b08e5421e843822ea39b1ea417851c58b1e43e23fdc5dd0ff546a608f8000a31f03dca5a509ba3ae426a8b1c04f00a605ea8a9c02f0fc24f028a7c58d2241451613e8312a27f02a44685117891e12445b84f978a12100c3a546098c121d1c37086931f2e0a3287bc0fd257d43c616c82c0a1cf0f7c4cd50d5a92a273a85dc0c7016a09ca84dd09b03ed102605b80cb08113e2ea158f8aa0c7471c83191c705e542e607c82caa157125423a819b07a5426e123822ea10f4e0c1184ecd86761f826a9cd531c56053476642a3848e0a8a836cae50912401a820c489091e2d52818c48f09122d5a7f2c3230f4d3f862878e7e9f6b4c445d74fab816a02e4272468584fa0b64054868489c302d42704f8f84fa0b64342d389231a3fbc34247c78f8e2daa7c5c9a3090a269a7c0c2e305ca033277fce81028e35423b2c27d0ec93bbe11793fb04613b6e13690309daf04cc08d4ed3a86e1122580c5e116013a0e3b78508905704cc4154e4ba1720aca713c4cf082a0aac15782d1024e1a0a712d36313851d963b282ca9c1f09f4165920f056538162648bbc9bf712fc8c54df3a4a64e8a6f4c2e10199377e25d85e109fa142416883db25520bc26eec10b286136ce25b8db29b930c546e3c49325e936ce24985029ae74a347414d67857a203a6adc09b098205da407d1f5101e0fea27ec4fd2539030626080c09a873fbc1594d41a46202a2677c70f0dfe4faa3fdc41d0ff533b630c823480a312fc227817b00a2463a674c2bb19d23ab40a58e4899d30aec68e4c3d9da63b6c76b4b6596ca0e441c78dc696cb3d5c1ca8dc8801b00346b3838f072a33ba44fc2bd05e52236117823310f7039c13a48559f764c72426c78702e921160c981748007000c7c5483b8006227a415c003294920860019326901f000c855480b800635ca291c0030a451fee00192ca8fef000c820434780060d1a3f9c00328b91fc60018eee8fc3000c89f47df80064ca23e6c00325291f160018d428f67000c9c347af800650623d6c00327911eae0018df28f53000c86a47a780064d021f5c00307d51e8e001935a87d3000c1f4479d80063f823ccc00325e11e56001921c8f1f000c84d478b80063ed23c2c00321751dd60018fe4819b000c066476f80063e3a017c003005d1dae0018f808ecf4b040de4765a41e0ab2368cfab13f1193628685ef0f89154e14f8e708a6f16ec3bd44658b1e4312095c2870e79031618c915f0b6a16dc8a7852a81874df48a24067891e019a060c09b220a05e41bc8ce88167163c04d823280df18d4a2185a280d70dec8b4406982024082033d37d22c5019614e824c80b7069c044864d1b65008622d9112803f03dc09c4011a6f204e2006cd5b19d9000e0108003001a01ac033805b241a126c2fb82b5235211dc262840b002215bc3c587a90aea1e9c99e850d003b4fc43af401180de01a402d80110006003400e86d10242008490682b50936007c03380650ade15d46a0888d0226071c67d8ddd02963822037c06900b60034010849b23521314001920d056a15040f085770aea17a43f890e7254101a602d8011001a007436881210042126c033806524da377c9fc405b80b60084008801d00d2046ca5983fa80d3008403484b700b6113c00680c501820d94274924680d3)) (q (ReplayFast.packedGroup 6 0x3d169be82bd1e894df61ba82bd1a914de60cd84e8849f0cbc8aa88910ba2175421081b90236005c127535b891e231a446c195019907c68eb81f111194d362bf8a9116fa4f8c4d6534187f64bbe1b79008a507475c9dc4e13a37a0ba41644dff8626266a681ce131a0608046ff527b816a4f325a1cba1177e2f94a1a8b428a9f153c9414027810601fc05880bd25dd009601280270a4d48de91b927aa66b42b47e382309a97102498d4d3d9e3234f40ff8d4aa0eb2d0c5df837b17c933be67791f0849f093c83a8f84a1f73eec87d52e9849a39ba971cb6f07be2c72947c37b10cd24364c3897d130a03144bf490ba51e242c20a890ca53f143c28a89d2a53350cc9cd93e4883310647ea5239892248e2947c40f081a246a938c6df0d360a5a91cc489123948de2488489145d488e9dd88c8a33b4bb40fd825305e13e2e7c589d1137e11fc4d84fb396e60c6459d4b8787d63eca1d9d24d07652d3e5c38b4e8b070c642c1516596f612345e9514f8a1a1dea405c02f101603dc23a42a985520b2a184c3090a4d17962f285e3173543ce2868546a0eb031c10b948ea0db521c2d1477b86324d343bd4673869a19ca830c2c9291e0b9a5d6d1431759415606592e29fb714342a291750a59166e05b80b90b353e66a3d822e968f13a4283488b8f0e4184165485d8a6645f418c8b46908f0d541bb482f905e211c445847f10b93c6e2f486c69e27137c2358f669def2de47fb8bbc970f0c645c34ee58b9e175423dc47506c211ea763c30d08ed148e2fd85230ac538e626e84db0ee938c69478201253138be71c8e311c5d36be67d81ff19f920ee6cd8cf31b5d06fe0df883b0ac50aa690782a89d4309241394e99897a0eca6e4cf270296399a4b3c96712ba146c4ac4da5a0aa46741784805900a4a7c69b82031ded201678d88051dc9348e10c93b6972f12ac43b4b8da44647c2537c3c90a0529b65d084cf177d11ae5c6846a94d725b409789a294c3508c763850688d72e5c267846a93cb3a849d04969896e129420e918b0bee28f41ac8fac91b3143421748618fc21e8c6da4809a736181a3f8c711204648bc9e283ac8e0f466429187f0860b1af490f87c902be06bc0418057060a1eb2378c38f072a374232fc5bb086d14de29b88608c6f120406140c19fee416c08580c08a57020c03f8232882f143c8db934123e10fde287852b0de218ba0f2c50f0cf1067e1418213059e523c691411d8f2a06e2059c11d0166123c56d819f0166124408e8aff1f6a12dc6e38b0b29120c5491c8b04833f02cc2448ae9023b0474059848f14c602cc2488489023a067c5328a69096e52220cfc0b30922122408e8a6514d229ac6e390d3062a29840358a6682b30c5408594aa823b0474059848f11e2067c0598489023a056425b948911e505660cf80b3091204742f388f302b223e20cfc0b3092223dc08ec0b3091e179c08e819f0c0e1d3438a931515ae15a49f29270833f047405984910912179c25f819f0c0e1d3438a94890ad24f94573419f8bce067c2f3931515f50476059848f12fe02cc24884890bce12fc4c2898104f2522408e419f84f204720accdc9236d0476303811d15ca197c6e3411d8c0e1d1c28791b70e7a0c5420b40b3816629bc08e80b311f904760598a070166047458285e721c22b6c9b18af4823b02cc4c585e70c0a1d1c37086930e224bec0e394170b7644ec18a83f702162b6ca1885d5083a2bd40c08ae88167047405989e4823b047405988d8823b02cc0ac811d14d61634305874721c2298c08986c90c1207042b48a6c82b302cc08e857314d504764b4850f038e4132059c11d0166179c302874d0e2a22ac9f2856911f50476301811d0166067c0ac82bf0e0e079431b84990ad23da231bc5e70c0a1d3438a93e50ad22b6431b8ae68f23176c8a741e58bce18143a28f890e9a18d40f2419f8f22056405985e70c0a1d1434d82791e261d3438a87470dc2067c9f2856915b22bf41888af2833f18143a28f890e9a18d40cf4791823a0564383c5e726b62b720acc0b3097e180c15f81590e0e52248b289fc8e0f438405941e58f1a067e3c8907482b302cc8709104816702cc38380b302b2179c302874d0e2a067c4c393e5160502ce2f386050e8e1c448f8914102b2179c302874d0e2a02cc4c393e516061c1c0cfc603057e3ed48b28ae4816705642f386050e8e1c44917831523e207042879023033e02cc0e385e70c0a1d1c388922f062a143c0f29183082f102c448415982b220220cecb1907be2daa0acc11d02b2179c30287470e22067c811819d0e0e3e6420b4707a5d22b5a0cec11d1b4a179c30287470e224cfc0ce41598bce18143a387111b4a3a640cf86030e9a18d42bc925302b21c1c9d0906c8e0f179c302874720463e647ed8ae506de1c1a836d33f15913f6e19587c89d334cfc57d415995d605645834da58bce18143a38711033e1d3431a9023131a261c287922f1f32449c4be4d8f822623c26a9d2ed1d3216ca54fc119022e1f8208ec573023929c61018da48f571f243d5815e8e0f180c15f8fdb1aa6465c77190f2823b047438388f89013179c30287470e2213ec47c47078bce047430287470e2213ee8a091f0823b179c30287470e22067c08e84fb25d22b5c27d85e70c0a1bbc32fc8090e8a3e243a3902324a60c8c1988b030f3a) (q (ReplayFast.packedGroup 6 0x12641ba82ef1ce2029a3e5c1fb04a60bb23bac11f0c060af47758e2a87db1dd48e640ab8c0a1d1c05588ce86671f2c52240ab8e224b1429940878ad215cc1f6858d0156021c3018333037207c42e582c120264bfa199c3ed010e436454f80ab0ae60ccc0149013065920c65868b1087db0fb405591048f2b04cc41843ed953e02ac04386030f2a0cbc24f8891058217342e885d5288206e47ec83ec8fd752d428143ed8976006c1f6948f0fd51e5654f87910f2a11f454f80ab010e180c00d8ad10bfe12ec16083ed05ca1fae1718e8283e307c484d4795953e12ec05580870bb61fac5b143338b1a09f419987950fc207c49274b6384fa182c3a28f890e8e408c5038313140929be5378508953f021c05590110e8e1d148118f8911fa451447d4a81891624da055c5690155214e2e88a9f286102ae809885305e209ac2c680ab010e176c86c918d2712058c1098a81255e475c0b2832d0c3606e40b685cb00b2490c1ba836328be45ea540c2130f5a0cb428f81b890a7021c16c885290c347d43b7909690a70bc4055808710a615cc05490bb1f9e180c17787cd1502100c804485385e202ac0438573015212645d840ab81560b6404342e18ba24b92055c2e1065e15a404382f110c202ac429486185c20cbc2b482f1010e21842c681b91fd2174c2e58e4a90c315cc1788087217609f49c48e13005205a2055c58d015606e2170c86105c22d8c9ad48618ad22182154c5ff05512186170808710c22d8e2c685db0986186a430c60b0e8e408c8c688d3041a4dd489f42e1810e0b645b18569010e0b84301827d231a08348eb8e4b0bfe2d6419c903085c3021c430832f096e127c8aa889108422f0c16f82e10236004c7414bc390c22d8e19788910ba206e425b94890ae60bc47e790bb09d25052430c08710c216342b48b631786174c2e5852121360b647254bc386d206e25b1c08705b2021c08f88610ad209f48c6938923ae3fbc72585cb03720db4682486196c621840438573176343648c69389237a091401490bb28223a0a5b1c499010e3e3c46388d30c1646343a3820d06721b8442891e7124121863f7808686530cec1948860965f12fc08c817a95034e240b184e890a709f416c83ed10a6172c6da485384fa0b648c68fd9055102ae7f480aa8fbb12dc282850909261f4213fc27f23211cd6273940307ae16ca366c059005d093e1b48852810f093c04390e10d99021e04385730d9a16345978b630fba15a480885e124da1d3431d86350e6a168412c84ed045e2ab43f3c20d06711f760438b2f0ae61b345b1858d0c161d1c3a68745204618d47c48a81226649fc80a8259047a063c89c85a1045e0b5c07183bd041a1a9c2c080af0fba0dec3f34a8195024e845564b6395262b045418aaf261e2a92597c24f0bb612ec3f586cd8ae602cc043886b13e90cb619983250f59021e1278b2f0b1a43d45d8824f065a2d8c59785e70c0e1d147c4858d010e06e42e985210a3e501c8998259046a025c3d682d10c3d021e30387451f121d3431a874720461b3418a8bc3010e01fc04b85a1064a15a43ce8f111bfe2672788c3df073227341bd89c09787163411a82590e692ec61968b630ae626bc4ef899f138a4c3c4e74b63849e176c25d87eb165f15cc19680b3118a2592196cb2f049e0cb487080a8965f093c05991af065b2cbc127832d0b1a176c5d891210ad2179c303874d0c6a1d1c81187350b420964971822f2532083458d8f9d16c52cbe2478b2e97632cbc196858d049e15cc2ed9121222d2cbe1968f11037214742858bc30bce18143a687150e8e408c2c68b2f269a08349c08734965f179c302874704f20cb478881b90a161cf428e85db0b1a093c5e19121081e2ec48518b3125322cba851c5e721cd2ec65d9929917613c465e185e70ae60db42b4859306d21cd46b782051e212f0e19685730bce18143a3827922ba0c540dc850b0a3a1cf42f386050e9a1c545e1840f21452f0e5e393e5178545762f386050e8e1b843a687152146416c5e393e50ad22f0a851c5e70c0a1d3438a8b8327ca15a45bf432d849e02a405990a308fa29241ed83fb098a15cc2f386070e8e1bdc942915d04b20cb2942ca5b143228a48f58a40a147093c2b980b3015212ec2f386050e8e1b8437b88c514b6286451490a3148146be3018d66a1474e948518ff6a3071784873c6051e8b46bc9d0424f8ae63d14475824f1e8a245c7a2894b04f224c42079285265d3d1605988c58c06204e15e82ea849f093c40988c50922238a462c8c5065e204c23e8569049e02cc2ed86031e8a16340dc85d10ba6172c2258843057a48e47d68363069e35241348c7f04661e3c445940508f53d164699299227d2316409824f092222d2409c32f0ad215cc12785db0c0623140dc85d10ba6172c42190e71e8a09648c188eb1026239a8c1c60b0e8a3e243a686350e8e408c8c1937d270e0c4c4a35387a5324e74482537d920e4e744a55183926e4a6449c50e78ae615a412788b5118a16348c182590c161d3431a88bd0b4e204c8735183845e083445d833911712316127832f0ae6230445393870c3215a40598603230623149be5183888e102c8c1913f0a2a234a9bed19d26f94e1e2b485db065e14fc2e885cb108615cc1278603114e3d14462c2590bce18143a68635119a23542d383df1189) (ReplayFast.packedGroup 6 0x248a483d0110e8e1c4429492c523e2234a477c4cb12350a5614a88db0bce03140e08f9b0a1e241a199c5d511210a562f080c5038240447cd87470b76143c38886930dee23a4299913b06660c5408589151c9e5284497892312720a541c79226818b02ac04388f9015623bc05580c511e623f428788f511e3133c73f40c58156252c4ab827d11ee03144788db50a163ffa4abc0ab11fa17848db83150632371c4784955863210da4a5c0ab016524fe13c867892234cf42298f3e9193127c25b819b0a12093c1f7935709d1220e2f7932888c3080c230427f8a4a09fa432c41d21551ee605887f28eb303847d44743850a42e2230c3bb10c910e62f58742886b17a423042a385460aca0a2c50f27b902ae0558883086a40443a387110bc2021c21c8429028a169c46481c7216e47c42998ad30a22144c4138825008204347ea45a7a0221d3431a8747204617842d3850f236e42dc18a9127139e124437789bd09963f441c783ac8b4f40443a686350b4e4e8425f90110e8e1c444e681c70a662b4c18a810b2862462c2ea8b9503022eca2d3d0110e8e1c442f089df038e42dc2998ad30b760c5408586ef286211ac2ea839d178d051680887451f12051459a943b1659051680887451f121d3431a85a7028a4e8493f84c511262f340968798828b051489445a797c62f3c1ef849116022eea21cc883015640443a3871108721d6429bd0110e9a18d43a387110bc20ccc29b85a720221d1c38883330a6e1d3431a93a10f71169e28793a11fd910e62f0808708722c649b18b2c887340443a28f890e9a18d43a390230dc217842d384391222187c89993a124fe44e42d0823d10e6063c1ee83e126c64bf426c491197a24c3c5de443988722f3a2d3cb6b27422de20a2ce0517a102ae21a80ab028a180c3de8d66828b220c80887470e2205142d387599192071c8f88ad302262c722d3c603086a24fc12c80ab028a220c808874d0c6a1d1c1998759043a08a48c6910924120af40859365257e2b4c1c481c716ca169c4d747599222086c884810b15a6071c4d6806f135d05160438883015610d4808874d0c6a1d1c3708603028a24fc12c8759231a244415e8229101e4424904847d02164d9495f8ef707122d942d34759a0221d1c37b86030eb24e240ad886b294524fe1788b8f05e5244625d861b0466172416782c902d60ba4a318c68919b2cc499f89948a6f2dbc99f89a6890b3034655820518e910e65dd831116ed10d6441843520221d1c3888485118a2334808874d0c6a10e480887470e224cfc49c849107be2c044974485910610d4808874d0c6a021c242890288734e8445a4435910640443a387110156021c21a84390a6e233646481c7119747c448348c9a0221d147c4874d0c6a17844cf87970f26187c8998d39225114de808874d0c6a1d1c81185e1118a14dc6b288ba918b178445e9315129510e62ee916f0f76231221ac88320221d1c3888435087222b40e391f120ae2b4a21cc883086a40443a38711066622bc99f891486671c441994435810e240c043924120221d3431a874720461b844888941091e10e421a85bb224e24fa462c8c51281220e055886f8c061f3e6ac91b305791efe16291dc8f7b43d43ddd18d043a1fba273d40509cd1ee65ed8b4b018a2e0a3acc4bb043605dc16291fa8c5b09ac4374485926a4e844a0414590d62d02055c145015612143ac862d01511d6645381c7202217847cd850b04fa4cb44648181119518b63ac862d093e522c6ef89648eb3229c316d0110e8e14de38881c715a614cc0858882890b051404390110e8e1c4429b81c723e22b4c0898a26828b02ac04381450f9e288c2428684828b021c5278145090a29143ac863a890b127c4678ddf2916294a0a2d0110e8e1b845118145148a0c4451d4145944640443a386e1119e05145298b0d1bbd051651f92fd146102ae316814501561ee4453895d12aa494c6a0895912ca256c24283df16011ee604380ab028a18b454f87b90c061eec15e9253217e137c0e38efc8f771ee480887450dd6180c15e8491038e230477d88cb092a488a3dcd0110e8e1a4c388946b13de14cc89d831502162334a559431092a28e42ea8181145d1d662648a3a8c5b021c29b8087028a2a7c04390110e8e1d3c38586f70dc21c442f087bd0eb2284c3dd87b9038e42dc2458ad30a22144c08a810f0c5a284433390c08f7b40443a28f890e8e1bdc38885e1144227a43df87bd038e42dc56985330b7614442898041143e13247fe84af05aa4eba3acd15f063251ac2994145828a021c5408537a0221d1c4af871112aa255c199c3190a6d0516055875920221d1c0438333093e180c15e8fb52542071c72e8efb028a2b4a3acc08714ae180c15e82ef101e0b4423e875916c713149774b11863214ca586d2fd093228c252bd0110e8e1c4446792c5259a14ca055c0ab14ae02a44534a578156021c54f90110e8e1c440e3939923e2295a54fc0a9119d1dd6a408344815702ac3ba8a818c06359c45347758c0602ac6b387750bc24c544694883862a52823bac0870667180c6b388ce85db0af417640ab8eea021c05480ab0666229c4638883150102ae2f086050e8e1c4405588cf118e0c64962917d12091dd630182bd0eea0bbc179824905a247d494e84c52012100485d876e8eeb180c15e935b0eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26658782ab013247ea155c2db05ba0aac5f08beb1292176c52c858d22422f642988379245a2f12298ca5911362f149aa8b4907d30fa40af42ab81322afc2f682d117d6187c3ae87110555142e30f87610c6a4fb48ef906d0d8d12be29886e70cbd0aae99f89dc8133252416c9389231a02642e185ff05562e9c0ad8beb22420bc45e2821d099e0a447798b48861344d405442ab813217fc5d38bd92712056c961875d0dee41745e24099a31a2964109821104fa0b6404c81f7055502664ee83090382071c5f0894914b216342ed918d042621245f582d9113644845e2809917b24d545a443098a1621248c68a5904260b6473c8309271209f494182b303222774106815b17d6226c14685bd0b7e25242bf87270e562f1438686fd095e3e4499f84c916922f843d58bd88a17277416c8e79231a29641098849041a4e240ad8beb04fa226c34a86910e021c6c37a933f0afe2f842858963265a4a945c08bc5274a2d22184c89b0216044c4a48b81097e1074996844d14720c226c8c71904f2364277bc4bb2526458c8da4ef3a4a227e45f04eeb916e27244db8eeb0e063e249614eeb939226dc77592c313ae26dc4e4875f0e923632775c9d5139226dc2658eeb1332121c8964eeb939226dc04d858f26424b0c4d4875d081a11fc370936e866f17ac19b477d8efa074a6b4d24107f2511a682cf331e9a080c6b448059a0a2012766c2f9072635f48f4808a8f83178c3e0938e918b005ca0747ada67a2d2204cc0990f590aa616c827d05522312761c1190ed537de6fb8a549d8342ec1784ebf842602a24b1c5db22a51f86808874720461bdc264837b253a489c8a582d10b76056c4b182cc8f5b162c3f091b10f591eae108821301320fac3d54e7f882a133c8764e7d838202aa73cc27d2506383a6b1c27d143d0a8e2e585d30546503222acd6308aa345273bcf3108aa39aa327c23b03fe4a9a1f2c64f0d56192c35986bb05ee3efc1f283210a82167c8e14e7582f605dc07c91e2885b10b45014e658c3208cc11a824525a93966234813a9c9b071c4c54e05832e007a212d0d90849252e4a5933c9bb750142744da38b920b3a6b2c31920552c8623f84cb081a2c8269ec58b255934d62ed8d649a2308640e943b987720e3c3964d0fa1023efa686c13b027a005405a8fae9a173d447a58e7d08a639da682cd111a0a342c0ff8d3d08b2343a685cd3508b23432682cf19040a080c72c4275818e09d267bcd051bb633dc925814f1a1533de6ed8cf719f1365e6d18e771cf2365c3588e749bff3c3c7a881ff1e6d368e0a48da29ab3120c24389a69a23356422c8e5b1cca34426b6c45b1ad9368e7618da31d7e1ac47604275816a09d26f9ce4d1009032e065908c84e302f4058827121ae09d26efc24d25da08b26c3d24d070935962c58f929ab334f47794d398bf2184a140c2811fcd255e2e689569787164c26f93331ed50f1e1e385628caf0f5c32b4bb39e420f0c7944bb1a41e47725c7d07529392d965978b17112109fe109827e9697128c8024b318b1a475c0fb8fe9016e421a3cac5db0ba2147c3ca48ef899223ba3cac5ff0f461e540174b2f8b1a14840e6853e962f174493c876a961b13247fd8ff696033eec49c47c38f86463254fc4c51fa5293e1ef8a4e9503361c4f141098502042252bc5f925f1293e2658a3f89ea45cc99e4a399d9a214a483c1ad120d16be2d785788e0f17f438348678e0a44b23e4c7c902be0c541bc92b082ff40ac0bf8866945f13142394a27838e2592156d3a32032472c15680c7027128869a392fc943f22648c98cee802300447f18138879b09f416c83cd2711284e24a895b1031284625f8119277a50c24adc119066250c24abc5d10baa37ca3abc75712a9252e814926e927347447cc491ba08a3c321f9c0ef019a0fcc1394707a72a03dc9d1442584fa1c1a084c4250211244604b8b2e920f4d248ea85b291d3031c064859c919b1c743ae8910918b0b6497f48a581064dca40ccfe50f891dfe351915103cd0fe602080b282b30594167409387f2024a020c1590bba01bc368804087530ea4890415980de01040ac915b013613040bb80f90b1e19969b292bf1f9116d61b4836f0f9105660ac80a900dd169e07b93d28a6f13c4a35415980de47d402084c102b2026c2c78177264606541c0930904c60faa0acc04100de056423e88a482b306f4037404181560704037804108fa14dc92c85b50c0e1d1c5698159282d14de02086650efe14dc58b404181560704332806f118a182c3a3871123e22b4c0858533062a010425f844d0baa10742d388cd03022c9a2d3c5a700dd205e0169312808302ac0e08665118a182c3a38ad30e2214dc82685330a22144c020810d0226206440b8fd4918b14a4055806f038218b4305874715a6042c884822b21ea1dfe301806f015614a431684bb057a502411282f28efb4214a0446eba0de4b1c0ba46658c064eac294862d83a602aa14ac48b155901be03780b281eb0fd425c930a80df03d480889070e9a0a542c7806f118a163c31640f5a0221d3c38587450dd61d1c37b86e1052a23a43be877f04f2246c49c892f01ea245486993bb124503d62f0848b081e47849c2932b2182416c31780f5022a0be433285130c55246e8088747120e0a542c784b90c36471448a9057023e39542478c330932) (ReplayFast.packedGroup 6 0x404489987c1031e1d3411d81ff073506ee4d381c716da37848bb82b527fa2a2a0c2c01f0272040c22540e581ca282c5048a03085a074c16087b514021edc24885b90226182c8268efb022204343a385130a220dbca0b8ef907be3f52072ca0b085a074c072818505823bec24789fa830b03940e98a0b140610b41608efb091216e49bb89fc81cb282c24f847d0c161d1c4fd84991caa27f2067c4b909760312058ce5d1a62051c752408d9bfa387c1028d0080eb0bcc75082ee8013008c014882a800b00147594007823e046c07e8446800b00140038d3b0012399c0a0874b1c21002e1ca831e8013001c69d800506ea3c9c0a787211c21001e036814d02a63ac47088f2701ee00247948007001611a472c8139241e1c1c0648e9b0606476478f8f2306ba12ac43b8f248017001c0368eb100ea002c0cb82ca801701d403681531e4e00240a68e111d6203dc09c800b1b7212549e8400b9d362ecc7908f29030a036401980f70272114403c805d000a110c78f90cf1d9a1ae435d800b1e4501d603681531e4e00245d98f29030a05347088eb101b2064403a8db9241e114479080f70066023479184431e3e1ffc1c9888e811b01dc9078451032203dc02e800508863c7c86786b90d76002e3248655219a08dc3fb8f24800f09f40038db900da054c7938009029a384475880f701b23b8c72c84511e422ecc1bf8033219e1ae43248088800f01b40a98f2700123ca40c2814d1c223ac407b80d900ba02340cb81911d3609f47718e5917663c8422880791e3a031c026807f000e06ec01782f5068a1aec32a823d1e2e086c10b40079e423c5481a92d100164aea002c005000e36e407280b5011b09f41d84007800e3ca475986c71e4a13c41de80cf011a0f8c36c866d21ed02363638f25072a3c7c3638f2501720e341c892551e45022e82f90cc80970e5499290cc800f1f440258eb3000e3c84231846d1e4e05247334007800e3c7c0728db9007e1b1c792839508a24ae435c864905f5012e0038f1f0d8e3c9469d804b1e423ac42338f270d620d5c6dc404b88c611b46e440078d8e3c9400383bb06b23c82003c0071e4e0dac69d808d1d65001e003808b08fa00142e785d500960d6c23b404b800a173c2ea82a5020211b438440079d663c740038d3b009602c41b58f268163001c69d80eb1e2e08f41ab8db900ee114400286c71e4a02d4058814f02923844733846d205a3c843d1806305ea1dd21abc0e51a763acc003c08d000d022e69d81531d65001675980051a760e94003c1531e4d001600283631e4100160728db9074a3c9c00386c71e4a022c78f83570d8e3c941dd8eb301ca36e41d28f27016a434436b86d50d7619243ea8e1105f600141a2845108b2226a17dc0e505f636e2045ceb301ca36e43638f25019e0e5401f90d10daa192404543a586ea00240034357871a0e4479c8f2285f7033c045408d88ce051c73340099d661eac69d4007800e1b1c7928f2909e23aca003cf2906ae3c840048db91d6601dc03186c71e4a0ef40678185011a001c32a86d3074a0f8c69d839506da3c7a046cf2b0d8e3c941de84e31a7603ac78b823d04723c7478a85970daa1b14324808d1e460bec1c88d7d058a3a6a046c6c71e4a033c046838d072a0ee22cbc6c71e4a033c05c83e3071a0e441c38f2289c73cac3638f25077a033c1d286d707c60e341c883951e460ee69cf8f1e874b01b43638f25016a1aec0a98eb1029a3c9c70880f7003e114495c837f88863c7a004c3571e423ca40048f2b1e460bec75980e71e2e039469d80630d8e3c94794837f074a3c7a1bfc3bd00720ee41c7910f0dae1b5427182050d661b1411c832119de0dfa1d2cf2305f63acc0c280e71e2e018c3638f25077a033c1d28f1527621aec1a284530b350e9679180e701ca34ec3638f25016e0e942cb821f225d165e69d8d4929623b821d2c6c71e4a0ef406780b9016e18f432286b70d56422c1f385410b3e165a004c6c71e4a0ef406780090c7a191435b86ab074a0f8c17a838d27663caa004c6c71e4a0ef406780b900120f8c1c683868b370da479343a58d8e3c9479583bd019e0f9c2cf80e51a761c8c2a0859a80133acc07280630d8e3c941de80cf0dae1b4c35d83a5000e1d4c0048eb11d360d14228920e874b039469d86c71e4a02e479583a5070a0bd439185411ae10e960738f1704723c5479580e51a761b1c7928095074a44c478f8d4903510d5e79483570f4a3f0c79147a58d8e3c941de80b50f4a1b5c36a903d0d661b1432489491e2e039c0758db91d6634ec1c887d51c22054c7588f2708d2007a4a4c6c71e4a08e44ee8db9219a25224eec0e51a761b1c79283591e3e00e41c781a905f20dfc190820519dd1e963638f25019e0f8c1c7894886af1b1c7928f29077a0d5c6dc80e513ba34ec02e8eb30d8e3c941de80cf0da61d4c0a98eb11d361e9479349dd8d8e3c9406783e70b3e3cac2aa859a86af0d5c759494986b23c7a1abc0770d8e3c9479483bd06ae252400343578d8e3c9406786d307c60e5478f83571e4e0d6c0a98d3a929301741b18d3a9137007c73346c781da34ec75981530d8d1eae758814d08ce463c70846c786de3c9a1d8ceb31a763ac40a6902d1c2105fe287809b07620f6c0bf465f8bb247fa298c23d0b450ce6a2388510672415a155c4c128ed)) (q (ReplayFast.packedGroup 6 0x121c21c420f89a20fdc244820f08fa0cd41978603246e48e40e681cf097e2064a42844689131344244847d066a1dd4197886289130fdc2f3848915c9179e26883f7291621ac2448b9e87ef0fdc268848915d20fe451a87bd12450fde28784d108fa179c25f83f68bcf48e428784d108fa12dc1fbc5e10c0e3e6c3a387450e220a1c1fb44d189a241041fc8603143a2b4416c85e7226a2eb22f3c4d12082180c2af8b590a1e179c06789d48bcf070492c44d18bce0a3c2478489105a20a44d1857322863ee489991291f1a08f412e84d109a641da2f3cb590c062a542f386070e9a1c54247848913464f942b4903093ab40443a28f890e9a18d4301855f08fa49fc2d084c507b614024e7ce8f1ac2051c76a49c599fe36bc10282031bf126be20e8fac933f365c7628e7b028238824c6cd2b1dbe395a4bdcead1a3a05446f649799b4e36b41c78daa90cb15d4554886512f122f62ba88bd155125e647189658cbe22f40dd89650ade2aaa4b2ca7b063214cc38c86990a1a044c3bdc28d0b7e1dea37fcaad14f62194550837b0dfd1d5e08987568dff489418c86ff037522f637f8a6890cb071c4b946ff93de010455889730ade071c55588e30bba2ab48f8870f0dfe3e7c53d89dd15411f860e38de08e4b121c93442658c32099206acdc301c6035467846658b0a176ca0d4007800e113a19ac335010d182e08988ae895b25ac4b88977156a23c44bc431b882a133ca17933d0eba1c4437b84ad24dd058645e80c182c20c6c30589e313aa030408590110e8e2b4c73e898c8c17182c51c897a8c17271418d89d502c209cc4ef850f0bda267c4e784c90e490c6e4b280c10216277c4c6831b12f609e42f6860b038244ec34886f513be16340b0899f04e6273c87a89c5275226ba305c9df0b1a09cc0b0899f139e021c4f1856721ea276c4e289af0a2a1324207837b21d90c6e0b0899f04e6273c1e689c50fc2278a0b0c4c1018209cc0b091ff24a243e42ec89d513c60fe44c6938901f20c3433240c190ca26f4305897b018222f413989cf097e271418d92488c1709cc4e7860b133e21944de89c5098e277ca1a86f90e9236344f18a39879a2632432c0c11bf622f2305c273117a03042ee91fe8183263443289e304e626bc45e90d5147225ec30587470dc21bdc1399389015227140ad89df01824e944cf4a3990ca278c4d785e7022640344e248658bb209cc4d789cf022612342ba856f13aa276c286842f133e25947cf88bc8013005400447dda5ce377a292c32f16c90b862e582e08537040414d41bf8a4a06fa3dcc06d1c61108e2118ec68e9f095c530453d9b8e2192170c5c505c10a6614c928289273bc48b243f3892a4aa21d4c0b50f7109ce1d4898c842b0b648c693890f7a0bc48de821502c60fcc3ee827287530ea43a7849f135d0ea624989e3147217844de88bd14921d3c4d785dd091218143a38711149e0c541d480ab03824484299853d13a9293e45e874f135e28e4431c4bb10c6111a51cc8bd07f6137452483c9098a203c24989e3253a0b4417880ef0f99124e45e8a4f200a28e4249897a949f12843a789ae947322f43a789af101b2034431c5d507f629241e48dda901b12ec431474f9472278c40689bd093640143a7897a901b22f451c89e313be10342ec8965079a3e7c406897b133e275413c85f30632143c241920694734da44e2474f917a124e14784bb092644240ba90ad0f0e49dc8288cf689270a3c0858493135e28e44f1874f091e1b9c7fb89c49473042c4e2840f0ade15d43e989db13aa453c4cf44938926203c4b482bc8e9f1d3c4f1848f1f05284e20792012815280601b926b0c9d277628a91ec934f0b4417649498f4620d2487c6e10dee0302466ce7d24b1226e20e8a1291170cbc2c685db0c3645bc2958b2f0a7e2c5c84d85d30b96222c15e82a99786456422082a891170b6436342a985522f0c4458475280a0f4a447c1c70a6647e414648779c52184471f483783c2508241ad26f0e221cc43878f89237e095499e8d190b4520ae94a8de2901307843ffc0050f974bb43e540d181a246849ed47d5838e271a3e0c0a911ad1ed67bf93ba8f5729241fd83db153d1e9618c850d24de3f3438888cc8f4742648ba926e8eeb0cbc25b9155093e014c00347539ce20bc2383d06505790f067ba83c11ee10a6e14d813a8db336c46d4845b1b251b564a6893306f62422363c27d1c951b16a0e90910b651ace16482cd050a5042336c51f0a7d115673b820108a916e616e82f08b3717fc92245978bb6405a288d33d1a52419a271d42512a1118e6fb8c6887c7186c1dcc5c905910ec65f89449181905fe260858f02fd0e9677193cf256d0e6e24384cb23090e4625f948886ff29d45498a8f149e2a1a1add447235101160228e7486af084416d82cc863f0b44930430d809a03e40b5811a8607078400242fb9ff244b217ace0b1c3a080468340c1881e030215ac5e31012151a152c11311ca52ac546421b861a11c20ddc21b0aee0a9415a8b6b03762b5215ac57504350a962b7821b84362dac5b9821700822b5210dcb73134e085c54585e70c0e1d3438a8b6f27ca15a45b6421795aa2dcc10b82d90612243a10bc28f106a20dc5b8901122661d348948f8d0c6a063c11e85a1077a038c83b41bb96da20d441b8b7103762dcc9cc8f8d0c76) (ReplayFast.packedGroup 6 0x44b450a454984f217c434d86db272e0a5c2a4840b024e1ad221ac50d038e4bec41b871913d21a64089877b0da2279a1bfc9eb106e28c2152c2e902f605cc16291f6833b08d43df822c81fb16f42a0900506fe42b43ee85770bee15d418d836d06e60d8c91d8a49086a03f40ce850d038e4bec41b87170e2225943738731274229d41888a78833b0db485682a5151a06740f08e191e66053c75c42a58bce078453e8aa9054a12341ef88768bcf044c254ce190002385c8898e1481fb478c07e8fac886b12a45bc8ab717a207842468f2d1e6636ec8898f3086ff15dc80285d90aea16f418d837f086a3e7c254c4a9038e1e8c54944a9838e14342548a83022645f48fc877a8953071c0898ad30e3a426221ad005156e1a7c5a081e117c610d41bd8bbc86ff40142de831b0aea179c41b869f0be212a458c87ab16c206ec0ce84c906fe28fa254c69f04f2044c2f887ab03c217c437f8515086a144484f84a9175e279459646ff979e2cfc5dd848d07be2c3234fc5d91f3d179e80285e7151a40142ec869f1f3e29f234fc5e9200a044c3d58aa9091a0f7c5868aa28bcf143497d87110e62071c80285e921de1eac8bb85a10b46259427684f10406349a2dec5750aee40142f485e70b7a2a640e390ef0f5625942648a968b7b15d441b85bd0a2a2e722ded0050aee179c2f485d9106e3e7c59187ab0b79179e2f48a9d173e179c0f0850d038e102c34f8ad30e3a151a34fc10b02260bfc5ad45df828644ea2dec9e51721152e01480151fc61f7a18dc5f70635142e11a8049200113e61ac870888ff401425d8a4902ea0dcc3c38cf686ff07842f883df13ca4e842de87330e721a7c389870b052e152c0938149067e28bc27c431ba78e107417f8359135d0716802919c811b15dc18d81c50a160dfc30985cd23b640140b0808d0f3e078454e8e2b08fe047c4078aaf09961ffa23fc1251e2502362bb81c502c20c6c285837f0c2617343ed91db200a11fc4078125023e02341818a9d09062a4a046c1f925ce07ec9768017016e3ebc046447f82c2202454e8487155d106697591a4863715dc18d81c50a161f6c802880902c10c6e18d81c5200a15d455b431b838a0c6c80285770a16184c2e78161038e287c560431b86fe0c54285926f0e321a6489d81c7038a078e2bb8160838b142c0e2831503c615d418d859f0a161f6c8ed9005101222dc4af880f1dd50c6e28581c50b3e1f6c8ed90050aea0db43cd831b12ea106499e87610c6a1f2c2c985a3000a080c6ab4419899e2a8a18dc50b038a0c540f1d26f0e1e1c447c48731063507162ba850b03c6476c802879b038a0dfc30985cd200a11fa0e2c1e30a160dfc30985df23b640142ec87e10f12378427181c5050e22a44078f9f08321bfa3cdc96f0fc22a6223fc8e5101e496c554918115190c6e8df82d12435078e30985cd0636142c1bf85df0fb6476c802880903c61e6c919847f11591e6e4589181115d078e80287db0c260dfc28585751012173418d85df23b61f2c002806103c6496c3cd89b7230226a23cdc5d90da209e420cc50d1bc207249839037129650bc99e82f707be1d744c987970e7a460420c431b8a16184c3ed91db200a17642ba88090f3626d44e488b512ba3e7c4cb831b13811e6e2e6880f024a22dc13c88af116210343d2864d115a304c962450b8aea1ef430985df0fb61e6c4e591db137215dc265900512ee173c4ec929f0a16464c9da47bd8f36184c2ef87db23b640143de8a9b15662aac26581c724be2aea3dec79b06fe1f6c3de81c722761a5438091f117aa1ef40e3837f15a61d7489d86950e0247c496187db23b62e8a3dec79b0c261f6c8ed8bcd1736132c3de87ff9f6e3d9a3decb9b090e2f32285c16113b2142c4e9479b8c2617343cd8125096e093a3cdc575101e0dfc30987db23b61ef438b86e70ffe1e6c49088d1081a304c4aa89048fff203c3ed89128f7b203c3ed8913101e184c3ed879b101e2344609890528ea25123cdc7db1279134618c93d512a90dfe1bf84d10fb61764428880f0f363e7c89f479b86fe13443ed879b02262c6a3cdc37f09a21f6c428880f0f36476c2bb811316fe06ec1ef84cb090e3d8c6e08f6686ff15dc08586130b9a13443ed90df23b611bc86582ff0f360dfc49b8905125a251c1ef8725882a1c923cdc4d10c26042c2e687db23b6044c5ab82ff12411346268811306fe476c2ba879b16aa20dc4d147a383c245da3cdc5750aee13441bf86130216177c2e691db05fe437c865844b062a24943cd8b9108fe2c8a268c7db200a1f2c268811306fe184c08585cd0fb6476c802800503c222bc86f927509be4c1c2438f6689a3044c1bf8613021617343ed91db200a203c17f81bb09961f2c00281e114d6121c268479f8fb640143ff479b8f461e6c3cf88348bcf26f494b8b9e89a335cc7b3437f82260dfc268900511b90dfe2f384d10aee1f6c8ed90050bb2203c0898a87152606ec2ba8487151a0dfc6f08f9f09c5179e26887db200a044c54744d18216184c2e687db200a0bfc47386130b9a042c80290cb21be112c17f85770bbe476c471831511d611fc53b84cb129615d453e447f87be23bc7e943f788fe10a480285d90aee134424485e720f63e7c1fb45e79fd627c2268cfeb156d122623f92671fd61b844338a7c87ef047c9208e42866b))) (q (q (ReplayFast.packedGroup 6 0x34e0f18095011a0034228900512ea25ac141842f033a0bc489a80d302c2072417d8e61044e43120cec1e3200a0234006842f08a20254141896b0bb206744b992c10e9e3a5a069c1e3200a0234006842f1ca6114404a828304e625ac178913502c20bec86282291b3605ec06980890e96192c68b903d25450bee25f84bb12e225b44b984c705f60c42217c4510747154c18dd19705360b2a141c1d309c6398409d8015239109ce0f1800d08a2401405a813d04e6074c2718e6084e702e405a8095200a25ac39f800d08a21fcc0ce897326f20fea0f1c00d025e0254802856f095906760f182d1001a0f7c21c40fda906366a04ac5d90aea3e7c368895e801b003403f819d01fa02542ec86d081fb003403f80fd033b15d44db40fd80fe00344c980fd134640144b789bb033a09e418c81130a1e17c450989b2833b15bc4dc40fd801a01fc802896f04f202542b78575137226dc2f880fd132626ec286819d24b60c5403589b2833b102c38f89b30e4e277207ec00d00fe02543518fa112b1025600688b100ff003403f8575012a401407e9281115222bc45b82790ade22e42f8850d114e163c9a988b3116a103c900831081fb434c08f40958ade025407e857702c20f7c45640fd8aea15dc0b088b9116e22b4459850d251e22ea04ac095116a40144b488ae812b15dc4568575200a05842b788a90ed21db445b88b9063220d203fc00d012a15242bb9005063617dc2ec807f097647d41fd8a4908fe29bc26e902d224215d43be85910f5e0bc40ce93d106be344a03fc07f132e273408989c1081e35dc2ba89c880ff401418d81bb00fe25b204ac00d0bb213ac8ff857702c2401418d85750ade03f424689ab1352264428683df012903f62bb857502c2401418d856f01fa0f7c4c8896b13320a0c4cd40fd8aea15bc07e811304e6274c4cd842f0a1e2762139d00504e625ac4cc82838a1a2654188840f272e1b7a139c11311b22c344e140fd8aee15d4802831b0ade26a44d5850d02c2264404ac9ad251e269203fc5770d6a09ca006c56f0019013e2bb8924801b03f40068921200a03f4006857511be20dc48f403d823e011c3bf402382761d4c00a9478801b03f480285f709f2013c4b490d3004626bc1a7800d118a19ac2fb807f009a51e4348880a801b013c86985f7200a03f427c8023135e0d64335834f070a23140fc835f06c615d4394803d012a003414181531d563a9c1ca897885073c2c3788f00812b03f42ba804f200a434c46d8903106e241201ec03d001a080404a81531d6a36841c98eb6812b3cb43788f32807b071c4814023a1a610742ba85f7011a40142ec885722ae0d641b6833110860a0c23b91bb0e1206641d1802325d6025417494791a0600046cf81fd007a4b143d783b7069a060c082434d9bde080467c410581a60224082864700c24c020feccfb1c12054c6f6410599fa386c0a98dee81e3400411a409580524bac0fc89c4809f401404681b701fa047c27c85750aee17dc2ec8105009e465404a80f106c60d641a6834f138a152c3d781fd059a0b243c381951dc907f610992af0d9903c6923854b01e102562ba85f7200a4bac04a80f18e1217541658fef243902562fb9005069e0bc48ca87af1a46523c16685d50f0e065423d404f81fa15dc2ba84f9011a047c0829005036e17dc2ec82e905ba47f40fe92eb102e11cc1b1835f069e1ea4078804f20d2421404a879d223e130a239d2eb20421c2423985d50d163f2c167919b03ae0884024837707923e9496f41fd938a42b41b6837306c6164c92384a91c1a152c0ff90211b2e3882082d005011a06dc2ba81d3020a0ba44e290ad06da0dcc1b181fc85071e1c34b41fd8002074c9628e091c0e38043588e02820b02342ba81d3200a06dc2bb85f70bb2465408281fd05961e1c7608283138a0d8c34bd19f08e50a0e7e78245295233da0fec5d50ba60a14141870906c60d641a689c50fbe4abc02c4105a00a17dc16682c90f0e04142ea870906c633da0dbc1fd036e3e8a27cc57501fa401408584f922ae214434a8837248113e680285f706da03f42ba84f905161a5c69b814d1d591a5e085814f12f513e608581c125d61a5c20e84f922ad1a5e42886950f46490234ac11311b901a6167806905991a4696f82f0895f34fc0a78d1e886b071c18c828d0d2a1a5c38084ae81fb15dc2b780fd086a152480285750636179c3488ab30d422f3435ac3fb149213141ed935e8d4315d4802831b0a92179c3488b75167a044c1ef848d161a2ee2348d0050636071c3488a8f14fe044c18c869f89a216fc4474691838e401418d86910d3e44ec34a8701267e2df234fcb1b021611fc0dd8b7d07be071c6f34691822609e40e3888f22760c6434a870125ad179e55e8bdf16fe071c0898d9110b916f68568e748a93176445091fe886b03f421a85750ade2e6c5d281c70a922c940bf8ba28a93401454d85ed1746379c3d583df172510d607e856f14650dfe0e38a3081fb15dc046900501fa183c2ba837f063610d44fa8a2914a60784089850d144e44ec2a48690886b15d407e900506fe0c6c2ec84350aea16f428a8a508b7b4014046857513e2078413c85f10c1e152438185e7052e049c2de840b213d179e350871527c516f6802808d063615d4511860f0bb211dc23a835f098a292452291ff091a) (ReplayFast.packedGroup 6 0x3c0068451200a3b8c33588c5039242b43a58fc5008e02dc05c80ed000e15bc2ba81f506aa186411a92c50356043475484531d5d07262ba800d08a24014771800f020a33a40e481c700461e6414981e3890e24d20e4c8c5200a36920e2c08d038a0ba419881c90e86046a0e4c36d200a07140e4800f001a04142b7802303c6079e22884cb1251078e14982f5090e054493a84ae839315bc97641c586da02340e481c50c1e15bc80285d9108610fc67b41c583920db400781c5001907260068451200a1d4a0e2c359100906ae0828023001e003480292c5021a06ac432812f1cc6114c72f41ab89de246a0cec44f008e001a086cdff1cc2116c7824105801a114401184de80b71a5442881e1025e39bc7358e691b2a1ac4736402380b604142ba9005001a11440118d0d215a01b425b84bb023e15bc019800f021a13fc3e887e51f5e00648748a0d033a071c08f92411c5e240a086c02306e6141a082c023001a114482180b50172100c5a3402380b612dc25d811f001a11448028023251a33da011c10d00b612dc25d856f001e0034228808d200a141c20083ef00460ba42a9923506be2012011c35f05e211e4802808d25da0f6c08f800f0c1e15d41b2802324821a54428909d0cc5008e019800f001a114404690050bb2340c17a818f0356465c14d80231b0e00040fe8d9f1a660d3408283c3078106ae91f845508b6114c6f2410d801a016c8028451096e12ec08f810c80b70034228900500b615d485381ab25d607148d28cf6838b140c2ba81ab03a6431411388c905e106ae85381ab0a061424006845114de4294802808d00b615bc00785d9038a2014174861b232a07243d7821d032a0b320e4c00d08a242ec84841ab86be14220ced23f0d2a214492081e10cf9060e2b7919c8223390c74a81411db9024625c920a80671f4c019405ba51a140a019c05b006615d40e9405b8066119402d858f012200342289005021b15d407ed2eb027633da048d0ad1f8e15d428540338cbe016c019800f001a1144802810d1a1a15d41b18091001a114426f800f01fa3ec40e38798821b197c02d8033001a114426f8575001e00342289005012203f40e387991a0e0bd4102856f25da388a07ec00d1c12034e24184870375024622892410d2a415c0e385f304f2143c8f8870f121618ba044c56f21d1016e019865f023d00f62de811e806717648ff8575097a11940068451200a079c771856f007a00cc460800d08a2401477188c503f2121c0e9800f001a04bc3dc8d16806715d40e9900528d622f400682bb025e3922007c00d00660224007848700b603d445a405ba00a00342b7805b0aea00cc0488279116e22e445688b31176143404ac37b1cfd024601990051151003e0198091116a003480288a9025e11440078ee31166131c26f8e94812300cc4598033114e022425b800d200a00cc454812f08a2003c771866b08ca22b445d83892521003e0199005115209e4006808908a222cc0488111021a003c45a92a1096e527c1b38cf6801f04bc2f9876d0ed24eec7ee87b50de60c0431c8ff5052e090c0d5800f204e07a42868575116d024645988a9025e11446f2928d2542390c26388b481134014046800d08a200cc04488af0c16047c97e86df0d3622a409782791fea3794168831a811300cc0068483115d00ce0068033090602246ac84bb07f62924852856f098a0f6c0b0942f135502260068033090e401425f85750ade016c04484492956102c18a847f139225cc4e5850d127d02260068451006615bc2438089101a272a044c089200a0034019856f00b615d4243873f233a024404a8415138102564e482790a1a046406980950cf1037e72881531a29034e13c840b0c9a07049939204812b0c5492d4091801a11444064089801a00cc25f8487200a25cc1fd8a49214a13141ed942f02c100ce2ba803280b717bc2f98976806702340068451200a0e8c06980950066266400681e31ca615dc0b0805b133a143c13c800d08a226547ee880d132d016e13c87930f2e17cc4c8840d0226395432e869d0dda1cc40ab8ff5052e117422f80d90306090c1e1901f0b4500ce2bb8095001a11448028033279e465c771813b027a0ffc9468d0d0ea60bfc01580c7019212ec85e8385238e166461e8d6f029a37ac7218e331c762e5c71f403383c602348028e5300b60ba473d80df011200cc730819d215a089411186811ce500ce802808d03c60ba473d8033203a410c7378d17044a08ec11580fc806739ec05b80911b36067473093051cde08ec39b803f00663a2c1b68d16833b366c73d81c10e824ba4116408983c6058404483db03a6398402d82d1001a067419a946a833b02542ec8a0e80b705840f1809505e2016c7e7808901de471c0ce84bb215a1d2c0bd419d80b602542c882248113074c7308a491d260f7ca35405b85e2078c7298269033a0724730805b04e6345c11280d9045208746cd8e730112069c33842738fca1d2ca558de5022626a202dc2f104d2034c0f1800d00b642b43f2874b1b3652ac745910906320e4c4d287b50375016e0f182f103923984134819d1ca63a2468b80d9044a08a410e8d9b00b639ca112ccf703c6025487a90c526ca4c740b88e8b1b360e4c6bf8e90839309a49759043044e33dc87a91a4833b00c47d78d17006e00cc73082251b35)) (q (ReplayFast.packedGroup 6 0x484201fc6ef00b61254228807f007e008c44f403f9c9e00fc0298023083a12542288fc700d201fc15e925d01ee0902034c6ef00b7008c90880b3120100fe011803f2422434c377805b007f00fc37790d3018a008c1f9849508a201fc135888b0af100fe9ab86190dde434c7278023092a114411a910718fe02d48168241007e01fc15e8240807f484415f4033805e1e74a1f40238046177413e8033007e17fc20e8854807f393c37780531b6a360424a841d1dae42c2012c023006609f42ff841d0bba205c87d4023806609f42ff841d0bba008c01f80250bad00fe03486ef083a256c191803f022e00bc0118033011209f42ff85dd23a20b3c0b582330b5e08b2011c0690dde0c8c20e895b007e045c24a827d216204b409a808d005e07cc011408d817a09c44524069807e125420e8069088e3b4c0284069807e1254019827d0bfe10742ee84b7088a36d40cf80690a4e0064187842304364a247d5933880d3125420e90b106a204b49448fc106ed00fe24a90d3006609f42ff841d0bba462c0348e4f1b6a0bfc30c8331007e14ac3fd808c817b1254869803304fa17fc20e85dd017a36d4069918b00d20bfc30c808c81a717742ff827d083a02f40198db5004a360444d91d11dce02242bc40bd892a1074858813304fa17748cc911d01a602f444d8fef271102f624a841d216204d4099812d002602f405f811b10c21392069d18b1c9e1864198852b005d02ee2ff813302120b14159403384fa36d420e8597011217fc2ee9159065e125444886ef01a6438c1e9853d01760a8c178803281a70cbc37780d304fa36d4290841d0b2e163404485ff213643c436340d384fa36d4290841d0b2e02242ff90d3065e2244a4486ef0a6a2cc42b980870552016a044c089065e09f420e85dd0bfe022424b80d31da6215c0288307201e000ca3f9401004e1e9c8e8835908ee41bc164405180a2046a069c08904fa17fc20e85dd0c3212f425f8db5060e15bc046c52721f6005c49c4089892e09f42ff93c722ae403c6da85751b0215442a7906f0d8d01a61918e4e80b70314480403f86d217fc099803e80a304cc2ff937f007f0d6468940338a3a14840e782c10f29008e2fd8351002e06fc291856d2205003e615861a801b0af4003c56f000d002e0d693fa800f0034011800301a6401422880071a1a00cc007803f1f8a15d426f800b022100fe006802308a2137c006800f0066008c00390050006034c01f8faf002e07e48218dff0aea002e265800a807f4014046800d0046001c00190ad08a202dc05c80ed09c207ec01f805100d215d400680230006034c8028451000e34348568033001e205ca48835500b64704005406985e20a940544051a3c615d4975403fa00a02dc0fd8023001a114427080b9001e001c00180d31a1a37fc01f936506aa04340e385750f3100fe003836d200a02dc0fd800d00461144270800701da0d8c2ba800d0046000c069800f1bfe401422880071a1a42b4019810d133e07fc0058ebb09e23cca003c575001a008c0019005001e00cc005803f000e143497d870f1f124efa003c03f200a0234006800f0066008c00185770016001c30785d901a601445468b1916f204bc0f083df1d26485c7994051a00a003400780330046000c00584cb07ed00fe802800d001e00cc01180030aee002c2f3803f16ea132c244403fa00a0234006800f0066008c00185770016179c0e3800708a2034c01f8a8f163604bc1ef81b71d2634147859197027a01a410c90ba807f071c20681132456134413c8a7e801706ec206800b179a2cdc0e3811309a1002e2f7800b15524bf413c812f03c249c2005ca212675001e003800325d646940068451200a00cc011857724f604f467b4007801a11448028033004615dc93d813d081207ec1af8003001e20148e383c901a633a43dc829308aa35b468b40038ade000c003800b24b652ac08c873f0f8a40148ce926300463afa005d005030602341b6860f0006001c802800d08a212fc1ff8033001e17641ac880521ea0ba439f8051023210fc191881923a21eca001c003000e14e487a40038382001c802800d08a212fc1ff8429004600cc2ec81d3102e1d44001925b29560e24761911521ea42140d181af044e0224821837306c615bc17880b909c20b449c6800b08de22643cc400b9a16002ca138f7a8017035c0e280fd007e002c79e8f4081af3de46eb800b1edd0226019838900460034228856f01be0cfc044835f06aa0edc06b846f0f3217bc7ed40d78852003c06b8105001635ac79a82031e9d04166de8cf50406371206bcd5f1e5e080c7a4400b81ae012c00582f91db1037e2b7800724b652ac76181a3097e48c4802800d08a20ffc011837707b60bc4168859309be037c0828d0b1efa06c40e2ce8d08b23db20d8c03f1e7a3af40a98d46820b008c006845108d63c6c23740df88a2137c36c8105107633cc22980de820b3df407ecd9d08b23732001c08d0ea2205c0e98007097e176402b81d70366183c001908502f5001e08280fd215a01247e3857520020db400341ab836206bc9b58fca81fb40140068451020a15d439480fc820b0714082800d08a240140d5844f089618642e893cf0a7e33dc011800f001a1144856837306c607240e3879903c604420e4c1e71e1a3c1c7878db70d623c0a0d5c1c5020a) (q (ReplayFast.packedGroup 6 0x524c60c8c53196e32cc1dd9113028e0d2c6588c410d7204cc32492bf007651b21d9c5c50b860d1c1e340458bb617640228578874717746fa4399a92e30021cbc5db1a2107ee0d2820121d643f2022c1fb01d609b430b85db0b8617642ee85c70b620db42d581d306ea0d8c23b872100e21a2416093d70c5a01141c9cdf7288e38321a6cdf718490cd66b4800e83f707ec141c26d0bb6074c216936683f717642ed826d03a607ec2cf82590b86172419a834d1bee2fe46318c6900ba0ba462682b318d6054c1218c7508ce31dc141946e869b09b42ed81d3069a16ac63c434d84da07ec19a9465051e07ec1a68397072600121cbc26d0bb6123c14781fb0b86172417482b30726313c64585b108ce1264644853719190e4e2478201225240540c782430cee4b3a1a6c5ab18210cd62ec85db03a60af46008c69000a37dc100804112bd07ee1a68335048e07ec0fb91d700521264123826d0b924634054948f26e10d9e1508c38869b42a48a34335848e0c6e2ee81fb03ee005c014831b0542048467b431b8bba0484038407d891a132403e43118a822022187c7270ebe1702183c30707650c2e477892886031d147c48747204623ec18988fc85ff446411a425184a24c342ce42f595ce26e417a85d917460bfc5c983011736071c8f8871112421cc43688b2527422e946a08b57171611bc20d43018aea0bd217fc0d305eb0bfc17a8b9a85ff28cc17f8b930bb61634890892085ff026417a8b9b146640443a689210c6a0aac592857327422e9217ac09920221d1c38889b9038e47c45d1410d821a2b642b48ad705f22b7c80887470e220bd456d42f985fe04360868ad705f215d456f41c981c60ef40e442f986023e34168827d05921f9c56d410d85f22b742948541061e0c2c086897e861f0be456e85e9237e21fc4bf430b85f22b74185830f0b410c2e17c8add0616168c187c7310e224cec4bf430b877a063c180828f0fea08f4071910b03910ad6286828f20220ad431d913327323e343a6864f0e2a18d48238f3f0b420eec0718218860302cc56f857515ae0bec1fc8ade85f70bec17fc56f15b10bee56b8a63106e25fa17cc2f90ae62b5a17cc2f915b615dc56f8ad907f24e3c3a3874520463e248a242f585ea47c217ccadb0aca2b5c287856b05ea496456f42f5838e25fa16fc515030d09fe0e6827e85bb4c249c442bb8baa09dc90a844c800300043b84129800204a2154c001263d0a9600090c68537000426c42938002531a141c0010eb109ce000942884e30004819422d80021a92112c00110e9086e00092648433000479d41fd800219420fac0010c5107ce000862483cf000432d40af800202ba0f1c0010d85076600086548393000432c41c5800218aa0c1c00103b1040e00086868057040408180f70306119c01541838a9a01c60c18cb8805700ac880810327260d44099800102060404079801500520dd46ae854d000a32cc65b8c01196a443463480dd00e105f61eb817c837f353469041b78632071c34f41b183c214420cfc007056d060ea248c2a82d74f4c08f412d85421582088cd3d0af1043656b90ef15b104261e4888c820b031c16e81630b7205d40bb885b1eee0b3207ec2db0edd03b625d91f514920fec5378e39080e473206fcc3317e2052c61040d78ad2026205ec0011291028e9f2871d0e2a408c3b0831280fb243c3e48705227901ee4c6814902a6346a03cc4cd2251000600080790c0e1784000407980f61d1c37b807d00f2220203ec6f71f0d01ee979800080f301e403e8869223612d4258884110b213146d94001800201ec3b9408d893e2062000c07b102a01ec05e800080ef17e473c4069822606ea000c7b70cbe01a406b93cb00ee028c00083c507120e1c04680c907a20c2c6ec811316bd035e03480770146000403e80df1b5603b46e980d709bd03b603e80771baa0f2c6e784f11001037e034807700fa367c0b184e51ba61ff4264880081af01f403b8141029e36642338dd08147035c0348d9f02da028a06bc069070e03241e783890616035c0bb84bf26c9035e0b6947f100203b406f4069813601e403e8069246215c406b8823103e20748a586fb0e3644ac41340d7900e01e403e807701ae217c0dd911b0632459a06bc7fd00f201f403b914b0df61b3c38d839922560c6442040699022026c400807d01ae01e403e8077224a01a436593ff10d103b6408807d00ee449403486cb0dea4c0a06fc07d01af209c916881c81471764051861a811b50c420f838880f7023403d80d3894a001a05ec0a3251501ee3c0808d097601ec3eb94770f6222540e38cef1145023604680bd10e201e403e807b22961bec38d8581114502f605e80d3000e01f4251849d105a0f343da87e281a701f403c93f3223502f600380bd093a212a05ec0bd10661ddc05190f4817b001c23e85d900fa01dc08992fd0dca1ba43678661079a1fa43bb812f1fd647fc0aa839710390236444885f000e11f41e687ed011a213c24b914903750236003847d00f2133c525406980fa01dc03d914d224900fe16f8de8800700fc86980230006494c978856f065e0c5497580c51286434c4a686d522d1000e034800300464eac001803f065e15e2035d071046901a6011803f065e000c18a90d301662c4c5678b0900d62be202dc06f11f1000e24a80230006) (ReplayFast.packedGroup 6 0x3c63385d9299a318c0a58c69057a0a8461d40a5831e0f0c052883c815b010c00780dd17fe02b40ff813117f502b606e8365180a010c1af8c07001e2ffc04e854107b605840988bfb28aa19ec360883d015a189a098c557182103761af800f006e03746528cc1040a036c03986430d1a40bc62c40dd86ca00dc021835f013a150400780dd1946081406d80730c7a40e4a2a8c830aae333a06ec0dd026104d62ab8cae8263003c0a98c5081bb0bdc01b854107b6081406d816100e618f435b883d069202b622b8fd2813b15040078c0d1956334c1b28037040a036c665807305ee18f435b903919ce155c6458091834a02b2035d4491851010e2ed85d90af1005600a8c0500862fe2022c06b008901b630b825703363a0c0be4045808a01b2030ceef03a501162ed85dd06de4bac02291a5024e050c06f40458bb6177420c85d90bb601842bc8541012230b46108039057a003c614828f0542011461340918bb2176c03092eb06de003c160809120420bc2048c151188d01b61b78c0d0bb61774a24841917e101860308cb100d7015c00785db0bba18540e98817221a0cf41d5806a80c3003c2ed85c50b8617642ee8817193e300401c857906be0dbc2a08cb319720184002856304065334426863d077e1adc65a862708a23e2c1fa93b280c342d465e4045840608ec0f694cc807726c418c89a0805718b46fb4015807200dc636400fa8e6003a009c5db0bb217747c59461038e1f1c5d0400f8c2e177400785bd001e0114009801500c22fe4626803b00550186007801300da0184048809c80c3003c2ec85db00da37dc00980610026027604e85d90bba071c4d889bf1342044c2068d7713c102762ed85d90bba2e845bd92fd0dbe1bd45368b4280db004c02285d9002a0b04055806d0122018404e80dc812317642ee847d0122157a06ec5e10bb6177471289a8813b1784a32936306f901b62ec8045002a0b04055801320221d1c37085dd0bb6071c820806128ca044c7fb8a3a80c316d48ad8c5d181a03740a38c46802b004c00a40458c2e1774a339408802b0184022400f802a04d42ee811f002609642ed85c30b92176404e800f051e0b0417482b3241e05aca23813118062fd43348bfd072e2fe403692c48263185c30a813082d7004c30b85d90bba2fc41ba8373259630ca09ac5dd023e176404e800f054204d4a238c2317e230841ba8149186504d60ed85dd023e096430b861520221d3433f820b0c1604c45f8400f8bba047c30b85d90c2a003c6009447026303ac7e390ad0fca0dcc1da80c4813b176415e8246802b00542ee811f0c2e176430a809d1846003c0a382bd0542308204ec5db0bb217746b48143029a0d9c629406d84da44cc331401580da177408f80130bb2027400a84a70abe31740a68c32813b170c2e485d924ee1c1c16040158c2e177408f81310a120d84282824f0026176c2ec8615033252d40228029002a4434160809d04960f5c91e87af01ce18c40559447069902762ee811f0bb617142e185d90c2a158c2bc826d04de027431880ab072504c630b85db0b8a170c2ec85b106de140c67b8199068e474a06ec6170bba483c2d340619802314c30b85dd0c2a0e640a68191001e03dc0b5404598a6185c30a8c010732053400f800e807731342ec82bd0c2e17740a683c1184a0644098816a80570f040a6801f1849004e022854108a2177401d828f05060abc099833500260184234846706d20dbc06e80d9005607ac6428c831912343c0a68c1527a2309a06ec05d189e316462a8c5f18b6315c121818f0786037431380a58d82079a015c0610bb600ac01d8283066a0114157846906de0da4233801300ba150422880a52826074a052cc6318ee31bc6358c6d18e60f0c12182730c4d0186009802b00760a0c2e18335055e04d414780450a8211442e285c700c24d4432b834b03f602940a98c4c814b02940a98c4e814b069410081eb014a03648248c5883f731746458cc518ea036412181fa8697176c3a887af03a501861a88044802701141a8806100760a0c2e182af026a01142e285c726ba4d441258657069603ac7d7801329510d2e14185c5008a4d74125803b055e04cc09a86170bba3034a248bf1023e4afc90183b306ed01861418335055e01142a0845108d2119c1ba8c0f17f62fdc6038c0307860184121836f0696302c139c6c104e50cd601d82d900550abe141803b005601142e185c9055e0ba49fb4283808a155c2ad8335050631840a38c4a850701142e3828320e50f062ed85dd029a051c610841918750e661cc8c40866b00ec153802b05420bba141c375182109262ed85d903a6118a01dc5db0492074c01d90bb005617642ee82bd18d237dc0208a23091e32e41ba82828493185c2ec85dd04920af401e837500e1092612480c90bb20af4141cc0118a6185c30a814d028e003c8168c40849300ac134826328e6176415e8c0105de314c87281471881091e30b85db0bb2177430a811f066900ee2b6804480570f0401d828304da185412385d9057201142e285c30b8e092498d887b0ca651143ad847b005604da1e0c03b050609b406580450c2e171430a83e3049a468ca2242838bb20ae42ed81d3085a31a2123cedb04e900ee2e185c90bb200ec1248247248900ee1418045263621ec96a854108a217642ee83510582))))) (q (q (q (ReplayFast.packedGroup 6 0x185c31b8057018a1fc445d4057801e176402b89670d7a146c4cb40578c2e1412025c5db0bb217744eb89a90bca181472a87468087002c2b685d90056003c2ed85dd008626dc4df89a30bc2030c45889930d7a2562021c00f0016017c01586150b6601948eb941f045e00dc1b4804317f231cc63b8c6718ca31bc6369471031a0ef49d886bb2571010e2ed837e806f003c242402b8c2e170c2ec85dd0b8e11f4280802b024e11d42af4035801e00da015c00f006a00ac01bd47101c62ffa01ac00b188a00d4a248c30806b03dc2ee92bf001e185c2ed85d90bba18548d293d1196e31cc9eb8235058202ac6fb402b8bba00ac6078bf3077a13b4a248bf101ee4afc9e88c0500962fba015c00b006a00ac36b903d0c2e11f4280800f0b8617642ee85c70abe11d42388037193e01c4a2680f7234a00e40b58c68806f003c2ec82c1057a0a7c1784035801e185c23e85010c2a16cc2e185d90bba171c6568c490abe32ec23882bd289204b41478133186a32348d28a0118ed00ae27683bd2126002e005802b001e010c2a0803700ae01845ff8c9118fa51c431990390c7a003c2ed85dd21fa01cc6338031006a4bac0908c2880c3015c01b80430a82002c015800f0bb6185403081d31dde068c03694710106322411d8fbd28a5020e00794710c2a176c0e98eef0346005c97585410bba020c03980350242309c61b84610aaa30ba041c63d0c8640e4346945304be08e463d406d806e185400785db00c2074c77781a30462015c0218541001600ac6058bfb0106514a02bc0370086002c015800f0bb6185403281d30462015c0368c0b17f630045fe85410bb20af414781ef010719ec3608c110aaa0212036c5db0bba080c20c8c27029a313a02bc037001e002c0328043005632a45ff8c9118fa327c0368ca306d2015c655406d8a82003c2ec806d194a3efc35f9027057a0a3c0f7406d801e15546574057801e176c2ee8151083230a201bc02b001e176401b81af20d24434018805700a601b46548bff182e328c6149471219a0e541f28ca502a20d84655406d80da00dc0d7910d00a6015c01890690086002c015800f0bb203540418203191230546418c27219a0e541f28c8502a215541b08ce68107003c015803720d203540d7910d00ae00c402185d9011501b601b9069005606bc886805700a600c4021800b001e176403680d50106022e6058bef180a43341ca8c1107ca155460340838106034460e40838a82020c6418ccf08c2155466340838a8206a431e863f0d6e19247df90cd183e155460d406d801e32a45ff8c171946022c0d44037801e0184633800b18fa06945ff8037005651c465485d900ca058402185410bba43f40f581cb0c7a1adc81c81e928ae3dcc13c8555136232946df8fbf0e4617cc20682fd0cf10186005806500861504015800f0c2a01b40418c0b17f65154608867b00c215543608235010b301c9708fbf2935020e021800b00ca01b42a0802b001e1854a3880831912323c0308555046a321487e863d0d6e422c7df8c87289e320a041c0430016019403680370a8249aca2a406d8a82002c0158bf918c601b4639406580ca020c5fc820318c5020e10281d480cb003c5ff8c67040231f2030c0430a82176c2ec8061001600ac007816100ca2ffc6338c7d28e207ac7b98df680cb15040328bf918c601b663c84610aaa31ba032c0e30bb617646fb8f8d225208f41de818f04362fec01b829280c3002c015800f181632246548c7328e2080c6ba94548017176c2ec800b0af1011600785db0c2a06b4030400b8262156c0058065005601142ab85d90bb6074c2a0836919c631e46738205006e37dca328cd7090236fa022c5db0ab6002c0e980650056155c67180150a82335c6678c791f7e42840b5400b8262002c2ab8cd68017155c03285410056176c0228ce3199e00e47df86b90d82192432290cd02d6307c0058c78808b003c30a8045046a513c0368c7319b200dc764816a80db31e466e803702d642848454065801e04d2022c057216500ae1b780450bb617640158c7506be02742bc402b805602b4022806506be0d9400a808301ba18f435b9039027e003c0368ca518fa328c17b8201012101b610294550286320c9708627107a321c2288c8d010a01b46474083808a02b4015806506be0d9400a80f3010606d481d80dd0c7a1adc6598cb10c4e20f42288cbb00da32f2079c0f30c7a037606e8153001e31440b5c20503bd03ce12983650d6e04fc0798c93192a189c41e92e108a2326c64b819b010a1dbc0be8c9c827f31bc63692e10c4e20f4638845118ee02140368c7881e71adc02e800f034e05ac6528ca305ee189c0f9845108b203cc61f82a7027d05ae10280db047241f403940658a82010a015c5d90bb600ac2a0857880570d7c6038365180a01145fc8c0d001e2ffc05685db0b8a170c2ec802b17f6474c12b806503fe4aca032c62725c220f4a308c09181e100c0cd87f6805701145fc80ad001e176c2ec861502d60fd46008065053a08bc01582b882d702b42ec85db0af201145fc8c0d0b8e004c1d890b120de30020a1c00f194a515464240ad86de010c2a08045001e17642ee835f015a319c5fc8c6f18d631d406d805d06ca08f400a8c6d014a31dc06e863d0d6e4b843138c7108a231e42ab8c6304063e2c1fa93ca81bb) (ReplayFast.packedGroup 6 0x170c2ec86150b8e00142d9836f08ee004c65e4005800a0054005856d1b0500562e48015059500c602280050016003c30a85b30ada23a4a0e4015800a002c0078615032a1b14018801507420054018944f000a00ac1bb849910d900c60028015079e002c4c7886c802b017c018805d002a00dc007803500ca51c403986450d56012a01bc00b00ba00c400a803500ca017c00280810b3e003c20281090b5208dc3208cae8063002c01b805f006a167c00785db20d2362c018805300c20dbc02b8a71191651246134061800a002c00786150b660f5c8c4405d806e002c2b68005001e185402e405f80be00da02ec36500ba16ca02fc00b0ada0014608805d87ae42ba02bc00f00d632aa01bc00b0ada001401b8d83077100de00281950016003c30a85b308023e9c0024035806e002c01a802b0b86171c02280570ada07e4014870880af0dbc01a40458016100400283c90b92139a01bc00b006a1004002856d06de00dca0180c7063500de0078615001615b48eb8045045e00d41b784010056170c2e38477054232e41d18248806b00ac00284c50016167c00785db0bba18542d9856d216a4d246a991d7045e005c01681a3006a2fe46398c6718de3bd46328c6900ba0eec11c82a1053a30ec635818b276207f435d838d067a005463692b905ee04a201ac5db0bb2017a015c005098a002c00785db0bb21854015856d06be16cc01a90b523ae01845fc403580560d84606835f1816003c30b85c90bb217745fb850909e600d417894990b36165201ac35f001e002c30a85b30ada360c002402b86be002c2cf800f0c2a16cca38856d06c20d640158ccb1956337c01c803518ea00dc0b5823f0c86336c346826104a2326201ac00f1956002c2b6859f0c2a241c5388c8a805700d4a24800f00160d8401585db0bba015c0e992eb01be4b7403880531b1501c604d838280af00d4005800f0c2a16cc2b68005098a176c2ec805704a20186117805fa25237da02bc02b029630ea01ac35906c200ac02b9449001e51c42ed85dd006a1b5c81e805f00e6037c20c806480af003c005861520f216ca01ac00f001651c42cf805f006a015c005859f001e32a471b8ca6806b002c2cf800f0069017e01c814b1885012e005859f001e00d400794710016167c025805794e2321c71b8c88806b328c5388c8280570014005800f0c2a0664236802b0b660ac4036402b800a11b40cc800b001e1854200873480270a7c15e4005800a0dbc002800b080200ac00785c30bb217742e3805708e200d402f80610ada0d947c5801300e232bc02e80db0406020c6428c83190208f40524083801e475c0228ee918da31ac0528c6e80e3003c6568c77040632348eb804480c3002c2d4800480bf001400585a919cd00d62e385c300ae11c4002800b07e2100420280350b52339c2ee85d9105e3e043d482b880af0d7c00240438bba047a01ac005001632ec01a8c5308020dbc65c84ef06be32e465d85c30b8e32cc238845315c500d600782f28057001400585c30b8e00d40218c0d08ea00aa021c005001617642ee904b006a00141ae92b4806b001401a836f181900d6007800b0bb2177430a944917e203dc9e891a5046a1004515402b8bb21774200855e800b0014600800500ae010c5f9802b181a11a460380631816303c1de803508a2176402f8c0525721aec15e829f054201c4601405f805600141b48c0c800b015c015800b001e18542d9947100be018400785d9000a0d841ac8cab19ca32e466583bd057a04b401c829f19160214662400588a2003c2e185c708e20da40418cb31962327c17b80391a5a08141018c69216a0012041c00f0bb20af414f82a10106331c6518ccd197e320c1dd823d031e080c1524083801e00e40418cd5194a330464283bd010b063c11e82030459020e01c805d001e0eec95c82f70d7634b40418071195a080c6464083801e32041018ca080e3003c0c7821903b208f463e4061801e51c422885d919be338465b846919a20f0c1b482bd19920a7c15090cf1986322435d821880bf170c2e3847a80af003c02f947100ba002c021802b0b3e17640308cab1972337c6728c470aa60af415083bd198a322c0c7823d00ad018630b85d90bba1414253405f8016003c021802b0b3e17642ee8bff1816303c5f98c0d006a0ef41b08c0700c6129c9078c0109d62fd42a983e70312300c369823d03c5012e005859f001e32a45ff823f194d010e09385c30b8e11ec015800b001e18542d985db008607040e992eb216a012c02f85d90bb62e8400785c90c2a2eac5c68cef041a368ca47823102d2026c1d3405f8bb2049c00785c30b92405416882b305da02ca025c00f001618542d985db0086205c03690b50056167c2ec85dd00be33846078cad19aa323411d83bb04061184347856d2252150c0258fcd1361017e02f818d08b60182036c3d521910186005859f001e33446528c07190a00d41de823b00af080c08140438056002c00786150b66176c2ec804300ae01942ab91d7283e08bc0308df7200e116c6528205180d018663b845b18dd015e00786150b3e185c2ec85dd0ada012c02b89b1013217bc2868fcd134227843f8871d21e61514441845b19c232b411d868e80af15b402585dd0bc218143a6871500ae26ac286900708b6151202bc56d0bc218143a386150096)) (q (ReplayFast.packedGroup 6 0x47c457440fb95ca071c17a80fb27322bb207dc2f515ca03ec08684b7094204b4085844f25b20c5420585cd0a5e4a5c309870f14ca3e24081412d95ca03ec08681c715a61d7417a917d0e321a6489d8a6514ae040e835807681f70bd40e3811315a606dc3ae8ac52592131499e40f5838e2602002c005060d03ce0028b008013001400440df800a1df206ec00505450366002842481af00144ab40d5800a0a02008c0050021034600290fa8187001436840c1800a1d9a05ec005258102b60028820814b00147cf409d800a49f2048c00501f502360029120811700147ef4089800a4a6a042c0052109020e00285ac810300142ae4073800a3eea037c0050bad01ae03784a3000e01ac15b806f094601ac039832b21a60e948b6811925ee024c7d7824080e701bc251800721f2163c4614071800a47fa037c00500de47fc95e806f80d643e42c5858f00de0fe4467406fa1f2163c46b406ba38a12f40378005097a221c03580f500e21a14072407180d615e2037c587007901ae5a580f52209019600f813908421132030c1af2319017e089805b8d92182201ec0050c3500d64698313227d0056a1d800f806a005424e800700d600d400a8577093a001c57b805f15e200f44c187f908a217a4877887f13fe46fc044818f05f2003c56383191d46095438883bd07c20f7c39885310535003e0078035002a1274003805f15e215dc57b806113fd00f602d800f007a00d400a849d000e017c578857715ee01860bf8af4807b00d400a849d000e15dc57b805f15e200f45778ac707be016c00182f9063240ac57a403d806a005424e8007001e016c00182f914ce017c578857715ee1fe42b7803d15e62b1c18c80bc80b700d400a849d000e27fa00ac0350aea00d400a84a5000e15bc579806100b634e44c1883714cd016e01a8015094a001c5708061130600d425280070ade2bcc28685eb056e4bec386805a802b001401a806f000e128c23e806500c2003c00a8aa1152e2a24265926702261b848b889ed0e0a0b4436884f5226a29e41ef8aa4802b00d40378007094611f4032806104f200545a88113245626ca00ac0050bda09e401a800708fa003c00a84cb09ae13545af812f25fa044c2068e550dbe197434e86d10c5e05540ab8ff5052e2cac289850d01b20b4c21a8182802b137c01a8007025e184400a406f80ca137c01a800f15c22bbc53384cb090e04bc7f582fb097e128c1ff8e9480cb0184037807100ca132c5774071806a0f34570406f806a01942bb8af7130643bc035c56f15e501961e6803480c300d45788b89000e12942518baf16c24dec1e68aa280bf15d401a403d8136163c96483f5070100d601a803d016609f401a90110e8a3e243a3902300c20c4c01e8af30ada017a030c03d15e9017e01e8af7006a00f405990110e8a3e243a68635051e1784899927f0c3e168411e818f0ff2017616b86a90391016e5788af504fa0c3a02bc95b011900f601a800f00ae010480887470e2200f415a805b0182071c8f88bc680b700140078fdf00ae00f428688cd006900f601e803500ae40443a3871100b602ac0e091f1178e15b45e0405b800a016c01e803500ae40443a390230e22178400784171fbe2f1a02dc035145a015e02d8057007a15cc5204057806a21ac00280350ae6003c1558087038216342f09121176a438402b8b6680b7001401a800f00b612ec51d886b25362ef202dca3b175e00d42f0805b177a181c3a687450c6a3e2401a85e1001e4e84899861f0b422cb412c82d107b60c1202dc005175e00d42f0800f1fbe35040558b610382015e24581130c11012e80887451f121d3431a85e10c3e44cc2d0934b05aa0b4c112403d90d600d601e8bbf0faa2be4521800f00962edc5e484bb006a2ccc01e8bbf00ae000c909909716d22f2c1ed8d6480af2f2401e8bbf006a2ccc02b8b69148e1d5a02bc04b176e003c25d849f0089012e01a8b33007a2efc0258bc900ae2f2c1ef8de680af2a9c521803d177e00d4599800f24622da496d87190d32044c89d404b979200d4599804b17960f7c01e8de7177d012e52191b315f101161fd804394920414848403d81ae0014521800f0ae62f2c01a8b330b1a44845db83df179216843978f890e661c4c3989023138e4f948a28aa6806f0b6405482ef05e209f48c693891c264abc0b28215224500d6002800f0da249445df4031800a4372015c0051f29005694a8e8480271c34187400f91ea004c0078933002a24ac015856f125900ae47085ed04f222cc99d81c703c219f438787190d361a642ef8296802b001c47088b30ace24b43088310801f24bc009806f125615cc4988893001d004e47a83cd125e24cc009892b125e178428790b71165004e80887451f121d1c811827d0626003e2b4892c80170a3c02d4005800a176c30a800b0092074c88681af2669002e0028375002651240058005001e176c2ec861518ea37dc85682348027001430b85dd007a18540078013046a002c2ed85d90699002ea2f800b0bba001430b85bc802742b4002400b800a0dcc00283750086002c2ee8013002a00ac66f913700d100ae2ee843128a206ea00ac043186600142e185d90bba171c2af836308e1004e0098015289230b200ac36d0009004e002836d1995002e00286170a0a0dc42814005802a00c4015800b001e) (ReplayFast.packedGroup 6 0x9644d340678bc2018405990110e8a3e243a68635051e01040258803160e44cc2d0861f24fe096c0c7805c80c3018425d8089011601043168a0280c302a40308067016609ac00780b30c06269c98b406781520184045901104fa003c3a48041099206041cf91cf00ce000c591837b1739019e5bb837b16310186045804120221d1c8118bcf166a003c1bd92210ada2f32025c00f00c2400c3a28f892876012a030c491009500563a28f890029012e02580611155012e025918d041a019c03090110e8e408c45a88bb1a6a1604007837b1159019e0308041116d01860208061130e018403381090c5a21ac045816080c3019c025857300c202568fa8109006d01862b9816120221d147c4874d0c6a1e342f08060810b35e484440678f4201044e490110e8a3e243a686350bc215cc0b08061a4fe187c89985a1031e08f4112404b8166010402589c9116e04244af404b80c2229c4a887830cca012c0b04061816615cc0b0806102121e84025897280c315cc0b08769009622a2020d0110e8e1c440958061018a0704299831500ce0104007841d0baa102c569810b29420c2c1ce4061a0221d1c03380e5097e021404a8ad302160184115817a812b070409780410baa019c808800f083a060407a4085a1ea019a030c04100ce107425f90110e8e1bdc388800f081647c4299831515a6042ca50812f01ea2bfc263945a80830fe403380e5004604ac05580c501b20514042811702321784020800f00c20a1c07a850f012903660428067025602ac062814520221d1c3889431062a48bc72640ab8382021680887470e2214cc18a806723e205145698ddd11f901868088745050e01842f1850d15d218bc20a800e80c30364585404180ce0104072808502fa04ac29480ab1222075a020c085008204ac03080aa82fb40443a38711025603140e088ca810b02cc808827d0e9205f40958acc80cf0fe40959011010a0514033874904fa2b340bec5e1061d051609580e501560514110918c828b03948c6821f1a460b72097c12b01550216042812b0bc240443a4827d061e2c72042c14520221d1c81180851706143c00791e5041a463456e4085801e0214808874d0c6a1d1c097936c810b05f413e80e520221d1c38885290c0614b42dd839d0992085c042810c82fb04ac80887470e2203140e091f11229051680887470e2205f40e08145025605fc58890110e8e1c448f88acc82ff051480887470e2205f40e091f115b505f6072812b018a02f409581450bc214a4086890d00ce42dc2878acc828b04ac055814520221d1c0e0871122fa40443a38711038247c42b68b7c828b0704808874702262b4a095c0e5014a01ac0958145005603920a2c0e50b1e051433192f520ad0516808874715a6071c45a90110e8e2b4c0e388af20221d1c3709385001d04ae1fc80e5236640443a3871109f623f2013c751004d039609580e50a5218b406188d28257039402090110e8e1c448f881c101561d147c4902304fa0c4c0618f8f12c1039646180e50bc227ec80887470e2206f4503850f245e47c4215812a81cb003c80885290c061d1c3888145062a49bc502856d01c905160a2910482af0464a1841459b8e27f4199818081bb174406e412995864d5454241098f22021206fcb85028a2c7a042c4bb010a42b490491091f2e011c6c2408581a600ac25d81090156021406f817d1acd0426084817f05e212ec17986eb0252034c0df849f01be0224a1184c500560b441278a81057a0a745a989cf007634bc0a38e5a82530424178817f01a60bcc01591f51192037c05581290792055a06fc4bb01bd04a60bf8183001e0edc84b80d30976042417882f311924b2c692824f0112508c262802b0dd60b440aa8a47139e2d3c0948b85163e3f845ae412986320c5c18e89a1169a2ca412d85eb0d0604a40e1925e82af100c0ab4183821246b417891f5007e0424069889e82ff042406982f105e647d4804840307de055e01f82bc8213098c13491f5097600f4114817702ae292408483fa82af12ec01e8229044e034c0158499093e2ec40c1815702fd060e8849209088602c401d8d4e82ff034c15e417d9dee47d410a403b838202ac0aa81c7007505ae24c880e82ab250c584817d14aa2f4c007816b000605545bd8493022641d4723416b94aa2f945d0800f02d62f4c0bf89431612225c260809b26c248b44f9837902b60d5c1f4417f971e05ae584816b128505f652a816b897602245f3816b23f62ae416885ed0c3e1d8431a9219113d05ae5848a5502af12ec3dd803c82ab2dec03e89428297127400341438992003a09fc429027e052c0118143079a003c9aa8ac88297052c0a8c3cd15f5052e011814317a61e648944143971e146c1079183164504fe8e2800f037613248948b7b079a2b5a09cc58d04fa07341098fd7231a07c209ac5510ab201ba098cf591eae12ac74e4103800e230a07dc1f50d7103d657480f501f627f42c48131158a23cc046800f15c60dec26491610ad60bd207dc981026a2b940988ac515d6040c07d873127422b8a09ac57501e904c64fe80a511e503ee07a856f01f503d607a8aec825f408c388850f224e48ba07ac12f01ea2b92097c0b30ad20bd480887451f121d1c811914515d103d63018ae915da40443a3871101ea47c2096c48d02262c32081c1c70e22))) (q (q (ReplayFast.packedGroup 6 0xb6c9d686b2801b034c00681b502b900369a0810b097605d4018800d2212034c6c490ad24ee04248fa803f806e0af2006c00d05e2442452484bb02ea065453780e9101e001c3e6400da212292407484bb14de47d401f800d101d00c625d80830ae6042c88480e7037e0bcc17891f5149211f4018808f0f163fc406081548063042c8848109097605d40738031014202e423e81950ae603040aa849b09d106fe13384bb02ea1e14524847d0ae60304252815481cf12ec84a407585e600f4073822900e906d608584b7049e52820a0ce8102823b2a0d6cf6509563a7a088c1110212027a0d4c1c702a9069e251800680f701ec4c68e97028e35ba028c05500a104e613f8138834b02e41d4407f88a201fa0d1ce790ec906661ed837902bd063e478800e831b14542f489dd06f6103c39393df268a2892012c51d0bfa00920c5ca6f080e0fb20c4c40f0b0505661428158811717a49f6403b82aa33bc01d903e808b01140454001800251a2094c0010251037e00080de82ab00040aa418380021f020c0c00106b50266000809882ff00043d6417d80022b7a0b2c00111ad05860008fb282bb0004a23414580020ff2097c0011a8904b60008900825700045cc411180022c52072c001163d038e0008a8481b7000450d40d980022ca2067c001159d03160008b3a8167000445f40af80022422055c0011275027e000894e811700045894089800229ca043c00113a102160008a5e80fb0004505407980021f62037c00113ed019e00089a080c3000451b405f8002249a02dc00111d9012e0008918808b000402f8b4d001e0114025810917ba4c6402d806117da0f7c0968b8500061c945d540618002017c5a68045009604246a08573170a055408981b713c1017e02280a50095016e000894d00022b0c9c4815b05b2003c022810906122f745f6805b00062e14096807d07be2d3202dc001001e27cc5d5404b80022532022c00114b9010600089f924a2055201ac58b064e19b2012c27d00dd005612681f9246a4e42005c4c90375000600585690016000400a84bf008251dc0544015801e00d4000804100160054012857300d6021201ac0010082002c301832f00d6021c0e08067006a000c30090110e8e1a4c022830b2251011625f82bb280e2cbc4298b1700dd00d602080a9002b019c00580410ae6022a000c06700c2002c02282ab010e0704020857320221d1c3498089006a012c00a800122760a5402d4001808200d4044800b00c215cc80880450556021c0e0804b002a017c3a2869b0e9a19fc3a385e10512045408780af0e7a145c28c800115822f6c44e81e11fe601e4103820905aa0b4c06d82708003010401a8089001601842b99011008a0aac04381c10096005402f85e105121d1c057873d0a32145c08781150e9a18d40008b39155a21f404f85a12266071416a82d301c60f740ec4001a0221d1c370848b08663d14412800080bf2fa45a28f4517a90056808874d0e2a1d1c00a80ab0916017a057c40f001d02ae5eb93e5155d005680887451f121d3431a87470dee1a4c00a85a30b42097412d88930bc221e459b8aab24fe187c1ee913b031e043c057800f0cce05749d24045801615cc808874d0e2a164c0224061808202a4030808ba27e234c44988d48113010404480a9118d022602090110e9a18d438a81bb006a002c02585730116022415580ab27422e0c9f28b7e81572c6c9f28b1c8113012c01a808b20221d3438a808881172a3c54888931525022648a93e51225011601a804b0c06047c15e8e2d10a2415c9f28694806b002c2b48045231a09f4a0382d92712022403080410016475c01a808b0b96350a01ac603041a0ce408f90110e8a3e243a39023035e00d40e780ab0176258a055c603023e164c1078095894e3912045c60302220312044c00b0082018402280a904fa46349c49407055615a4007821302ca021c0e78963010b09f480887451f121d3431a87472046060417a914517522c9c9d08b9480cf15a40054045808a01862b9800a808b0104005804500c2019c2b488fd112623ea033c58d21ea02cc808810d001e15a413e881b15fe1d147c487472046206c1898afc80c3002c05990110e8a3e243a390230ad209f44184045a20a0106020804480bb0dec7c885bb0af9010600585730082017446a860311a6224c46882eb1f1e0af202ec045001616342b98041001e4f649b4886b122d0116059800b0082404413e8569060101060058791008a010480887451f120174503913304b20bc416884fd16c6402a02ec0450082002c80887451f12178489988930c3e096416882f10ad22812022c00b0b160232020c00b0ae612ec0209489093e01145044041801e002c04390110e8e1bdc5148a1914b64e940ad80848017002c02e8041119d002e02e804100c2250480887451f121d3431a85e100ba012c301927f2266168430f825d04b60ef40c7806705ae0a3c409800a80cf01043538779015d0186030805d008202240678067282623e2033c86f016501860308015802a4042030c05d008224d202ec04b0082018403385e120221d343a286351f12022c14780952712056c00793e910e62f4493f91330b42187c269825b00b9022e03386030116042431683f5057a45fc804408b801e40443a28f890bc2019c02080610c064d3c5e891330c3e) (ReplayFast.packedGroup 6 0x5222004c41d004617fc021803f00b214fc28e805d1c9e015c01f80430236110409980090ae60d8c033c59300f50176a44804280b301cc0e840579b8e008c054403f8086107419d8157007d010e0118057097e010c24b807f1185015e01180570086125c03f910480af010c1278a3c8087008c016c02d02c900fe0118164805b00b401f8042808301042814043800a05540de847d00fa02342c884bb07f603b4021404194de13a201fc005008100de002807d0063015c0168a4908fa001402080db008a01e4018803700de00fc0b5800f075e018201fc00500f200c401f4057800a01e401684bb020a03f41ed8005005a010406d80450062021404682f104b203bc914815b001e169439886f720460172018c02d09760414046800500f216140aa81bd08fa062c524402d800a02a200dc00500f9002e07193ef01b10016022802d00b2042401882c505a2003c0b1815b0016055400286dd243e006c001904f019e0dec30f90250759006e28780cf06f64f7c0864005805a00c4161805902120b140b1801b05c6015c2ff80670976042405e858f0136487c0028b8701960e2a033c0590212015c001800b02aa143c016800f02b6019c1bd93df02f9019e02c8109019d015e02b803105a200b4007815b142d015e02c810901e900c602c81090062000c007805700b204240188003005a003c0ad800b02aa019c164827704fa413c01580450a1e1c7c37c8f91019d019e02c8003005a003c0ad800b02aa0834022850f005615fc395871b0dfa1d847c8833701b100ce4f980d88063003c02c810900620b2402282110066002c0aa850f005a003c0b1815b00b2042400d817d030e4f7c067837907d6057a019c40f021900c600780590212023c02c802d058e003c0ad80bd0062011439986f902123e44067921f04b2044425981990b4900c602c800b04fa04240aa80450a1e4fc4044402d80b204240058155001e00b41669261059608342ea8277050a01142878d5b0afe1c9c371803100ce000c0194067a09e1c7c02bc41501e900ce25d812100ce05e2018c4bb0212025c5088179021605f42078056805b01640158059005a00cc00581550212011428784c5001e006c018840b0baa0b3c10682130afe1dac39580df0dfa47ac067403180b200b4019800b02aa0424022850f098a0b44007801b00620564051820d0afe1c9c38d86e30ec2021c2db8620810f037c089805792aa033a019c4bb1af500c602c80bd00160424016819b28461314168800f00360554019805722d6415417385cf0ba613a412983530062011202bc04504fa4f84167402d80b2042400d8087011628440518033005a015a051c02900ad022e6ad80590212022c0be8059001604240aa8319019d022e0058155011609f4167820d207e0112045c0590212022c043800f001605548b59055057e09dc2e78285026e01141c38131250e413c0a281e48117021c16880590212006c25d800b02aa0b940cb88451af603043ce8033059e045c022820d0146022c33a809881830164339802d00b2042400d80570147003c0a2904f00160554022850f014609dc39e875d0c3d028e0058155008a413c167820d27d9021e2ea8059059e12ec8f78067844600f202cc00f00e201640058155008a019c062837b110a0eb4095872700061c34371816103764b6c145940a80cf011400581550a1e13249aa806701b2000c072840f010e08349da91ab063e038a043c4c9059a0b3c168827704fa29342f6812880cf10542f592c30eba408c39e93a70afd016602c808700e2002c0ad8059035205540628067000604bc148804480cf03140dd8189008901660ad805900e20114264812926aa4d2c4f9875d01b21bdc00191b901c9016602c935500890166264815b00b2000c038935901b101660ad800b02aa01c413e84c901ca46e437d86fd0e361d8c02293eb2326188a005c569001e002c02282ab00630264067851511e20634051400b801e042402282ab0016131426f800300620dec02c40318ad202640bf85150bd21d7401890230f8501662b491610131002e870800b00b100c606280e301ca09e420784c90e7a1d740bf400b855604242e780450ad2026403385ff001600c2033c099008a18040a2938902b60b7c06280e51642036202cd477017e15042b9858d00ce4e2416c827d21b204e4424816302de05b498481a3065a1ebca098963069e06e402c837522f5019e08480450556002c062806701c613240d8400b86f606340059160817f15a404c40a3821a000c07a40a1835a3d7a047c40f02f9020e2b481548063038c0518066802f15e42c6808f0132011428a801704d2069411782d1041a17a4955857e802f020c2bc858d011e14ac01e8d3502121ea4018816701423e64a4780170ba60472050c5790b1a023c2958083007a00c43d4816705e20bbc109811d0ba60b2c0c880dd0579023e2bc8109001a164c3ba811f1c5a504c15e40838af20034047808301720fbc82180bf0a4a042408f8d35270606041db84eb0b26390468480a10a7638d2050c395219a4164396408f8132011428a80bf0af2149469a8109098a136c007814527ba02ba041c099008a14541f785791a6a164c041851f001e0e241ec833f069e17a42a2871d0e2a408c3b089dd02fe133c06c408387de163429f92d3064a0e241ec4031819a)) (q (ReplayFast.packedGroup 6 0x5c0eb81af0366205c0058027016e00ba050c00b1eba00642c9409f813e01be0378046813f002c7b4409b89e63b3a003c007160d0036003800c804f001c0134099800e281203bc0070859000603b8000812f001c4fe4095800e2b8a049c0070db9023e00380ca811b001c13a408b800e23e2044cd390001021e0038ae4810b001c5044083800e43fa040c00711e501fe41f800080fb001c47d4079800e23da03ad1db000101ce252800080e317e4000406f8bea0002030c4a30001017e0038afc80bb001c582405b800e261a02cc00712f9015e0038aca80ab001c5644053800e262a028c0071605013e0038984809b001c4c4404b8c220002023c613000101160038a028087001c534403f800e2b4c583403d800e4504061897c8077001c4554037800e03d201ac007021900ce24e80008063001c4a9401f8002001c0188d510aee3b2c0a9814d1dfe3d8c71484a3093a03dc70291a527a2007c7a98ef91b9609d47a182050e7500c676580311ec605240a78e811c5203dc829800323c500c60008033215a0dac251849d006a0504714804723c64d9408f8faf01f2477405c809309c200c400740358002001c24e84a3215a414c9078e2902e6363a019c001094a00049068f631a7200cc7148ee31d0205247654033829e3b2a017c001000e1e7441f90608057001c4614021800e0ada008c8ff000f0004003861100020f3400c801100560084428860b06221a52010c001005e0f34010402f800200440158007024e0dd40534021802200ac08f802108a220aa010c0010296004402780010296004400c82f5004215d43f0891e80430004008814b116100762f485eb05e9004600e800b002201d40bb4011800215d4003860d0ade052c1778021005e065c00840218002052c069800f09be001c1b7836906c20bbc7028171004200040a580d309be001c1b483750aea00ac01981231a9e13c407090f7077a06ec988866f06324d0a00ec0010ade052c177802b000e0b0c16280370c1a15d401a8265102e007406840358002001c01b82f306de0d8417781930e7e1ebc0a580d30056137c2b78035001601d42c9817b07b24d941c440378002034c05440358002034c038403386ea0dbc00091a70c223bfa018c385014100be0009111000d00b626784c9123900ae0d3800080370544000400b8aee0002002c0010aee15d425f84bd0006186400380050c2617342fc802d00160db4120813b027a4bac05a827505fd00160008005097a12fc88385770aea1864003802d1cca142c0d09334800b00042bb84bf003610f4002810280370004001802f24ae15bc00d802b06a9006e000802f096e15dc25e800306ee49ec00d402f8002001c25f857708760014461402d800212fc081402b8192006e0c28cf6800b00042ba8005003315bc00040058002001c25e80050016186441c80190bf203cc19180d5005d00660cf80008017111c092901b0896496c002800b0002005c6758619000e003407840178aea0002006c5b11a95002e000925b000a002c2ba800903ad002e000901b24b6112c001856f001a31fc88380b9001500360008577088e15bc30c901b24b600147cc844b0006001c676824525aa032c005c3770cd60d52002c0010006001c00c8ed30c3215bc198844b008e014c0268ced046615dc12290830196211a000c01b001e00340028017008a00b425b802b000251dc0aa850f001a000c19b888500161d7a016c02d001a000c030402d801a000c002810900bd00160028182802f00b42b480310f9e005c0024031801a01ac04c8003008a1454030818f01b500962f5918723cd003601880050066006c01880250b3e005c00680370096016c059802b04f202bc21a80828067006c0008031806e0592012c01b004a1f3c2b9802c8053512c0204025803600c404f4023881a17ac317401b803604b200ec107084d00061e6802300660f34022918d041a0004015803b21b2010c01f918d0426147408e4001879a00c401f90d9231a1fbc10e827d008600f40198213041a130c000851d004a00d4014842680030554000801c808700fc2fe938905b209f407f8107026a0aca019c3cd0062000c01f85fd05b246349c487cf04fa483c70780330e86046c335830d02d2015402380c9032a0e2c178821d007a4f6474c8441087a418c040837680670b6401f85fd0006383c9c483cd0062504c007918d04fa00cc7c281348067000c022815b01920654178821d007a4f6425e812f00660e1c1bd8e3d1e1100fe1e687cf05b246342c98031008a08349c4815b04fa003c00b91d7007e000c021403f82ba047c01f85ff01760acc0c88168808704bc99b806b006500fe2af80948047504c011401d82aa33bc022400580460014055801d2712056c021805f0006012c9fa800e803b0014055804500b600fc02f92c30eba408c028815527d6003c9aa801d015e01ac0254051a5861d7c38980b327ca02fa01fc00500b602ac0228003009600fc007801da45a1324207857b003a4d2a01fc00500b617b4028871b007d01469f59375017e0552021c0232712056c4f9800e807f1d840a1861c80534a940564023800a04b2004c0290355000e0018023001200b2011c00900060e440b24009892e01fc00482b7201d002602185750046060c021800923e6014408b91f50651002602180090c32) (q (ReplayFast.packedGroup 5 0xc2868289004617a400384110c5d002600181c715a6143499d870f0e2e1c643738699051a16fc21b8317063a1d7438e85e90c3a15140048007081a45e2004c27b082618ba003c75d0e3a18742a285470786018c0ee80fb068900160c6800e800700440028019002e000c1c6803d00b5000e001804d00b60164029827d0bd2004c7514005802e0064008804d00b6358c0294003806a000600890d9000600ac00f80050002113c19884490ed6001c008801900424c9a003c0090007004400f80050002113c1988449003243d486d817b0042003411587548003001c00f836d0016006400180110002006c03340078216006400b801f000a000c223800721ea0464008873f000200841688029001a07040e980110016006400b8003003a187c3ae8ad3007e04fc02e400d801601ac00b93270b21001e00f8005088e108483f80070baa0054005806b0032000c00888c5033a0ddc00680c705ca49ec0fb87eb0565003600f8005033a0ddc005806b0032000c0328041001a10240fb8df30075001e00f80050006111c20f801906aa0324032806d06c601ea000c001000d008614c8006803f012c003401b853e001a00ac07100230084003c02700e600640138033002a01c401380070a520184008801b102e1d4497582ad234a175404e92768037001c008802700c20054038837505c249dc05893c30122006c9e8933101ae01fa008d20f003e002c2c98011021605cc8568ed1029a355a00fc02700c20054038802708fa007c13e8765054e0254713800e803f00dc77680348023002c0138061000e047c008807d004a37c41b7803b003e43bc2788078804b009c0308069006a2c84040401b8a5201da003c017010e001c013806100a2131401293bf0eba1b849338034800f005400384cb0035001e0138061000e00960dd80690049001e028802d1eb60d0c1a08063004e002c23e837506de0da46aa801f1eb200e40178f61000e4efc1ef87631ed60c84385808307a2430c3578f471eaa0aa427b402f80720d041c783210d5e1ab493984150736051c847402d86c2009a00ac019005a009c0198061002a00dc5908034802b017c0278043002a0c0a016c073004f01bc013800b002e00c4023802f0059011e0138075012d00c60138030805f133c007402d810a009c022802721de0262013c089005a01d4013919702760404165402d80ea39c4013c2410016009c046808f01d6024c3c782c90b9e011a013c02d06e6009c8568ced0a1100b6856807506c6027c1b9801f005e414c8cb8173001e137c03c802d013500be050800b00de164c03a809f1d0e116401b402780923ebc02385cd0092) (ReplayFast.packedGroup 2 0x17000e00040028019018601f2000c007000200d400280190006015c08981b6800f001400c8050800b005c00380090016000401a80a500aa001402e400b800e005c0454009802e0114003c001006a000c0e3917d0e221c3c004810f022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31943 : (runProg 6 (evenMask 217) (s31943,get4 s31943 0) p31943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h93 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31943 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4443 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R (R Z5240 u22 22) u32 32),Z973,Z973⟩,⟨(R u100 Z2073 100),(R Z5990 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z3069 u127 127),Z7087,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5460 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z6414,Z2245,Z2245⟩,⟨Z3519,(R Z7252 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4989 u14 14) u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1678 1),(R Z5636 u32 32),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2501 u128 128),(R Z6738 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3756,Z7542,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5118 u32 32) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1898,Z5781,Z1898,Z1898⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6891 u28 28),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4530,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,(R Z5270 u22 22),Z1109,Z1109⟩,⟨(R u121 Z2119 121),Z6102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7124,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z296,(R Z4714 u117 117),Z296,Z296⟩,⟨Z1375,(R Z5481 u109 109),Z1375,Z1375⟩,⟨Z2280,Z6498,Z2280,Z2280⟩,⟨Z3577,(R Z7398 u80 80),Z3577,Z3577⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5024 u14 14),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1735 u36 36),(R Z5717 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2542 121),(R Z6782 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,(R Z7590 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5146 u84 84),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1954,Z5805,Z1954,Z1954⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z6933 u80 80),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,(R Z4161 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4575 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R Z5289 u22 22) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,(R Z6194 u28 28),Z2175,Z2175⟩,⟨Z3353,(R Z7166 u55 55),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4922 u14 14) u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5503 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6574,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,(R Z7437 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z547 12),(R Z5044 u14 14),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1779,Z5740,Z1779,Z1779⟩,⟨Z2613,Z6815,Z2613,Z2613⟩,⟨Z3840,Z7679,Z3840,Z3840⟩⟩,⟨⟨Z864,(R (R Z5165 u84 84) u109 109),Z864,Z864⟩,⟨(R u7 Z1992 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6986,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4221 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4626 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u22 22),(R Z5432 u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2219,(R (R Z6346 u55 55) u80 80),Z2219,Z2219⟩,⟨Z3439,Z7211,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4958 u14 14) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1585,(R (R Z5617 u32 32) u109 109),Z1585,Z1585⟩,⟨(R Z2449 u109 109),Z6678,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3708,(R Z7491 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5068 u22 22) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5762 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2658,(R Z6862 u55 55),Z2658,Z2658⟩,⟨Z3884,(R Z7756 u28 28),Z3884,Z3884⟩⟩,⟨⟨Z926,(R (R Z5188 u84 84) u117 117),Z926,Z926⟩,⟨Z2046,Z5855,Z2046,Z2046⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7042,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4448 u32 32),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5244 u22 22) u32 32),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2080,Z6006,Z2080,Z2080⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7091,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4667,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5465 u109 109),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u12 Z2252 12),Z6430,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3546,Z7261,Z3546,Z3546⟩⟩,⟨⟨Z436,(R Z5010 u14 14),Z436,Z436⟩,⟨(R u65 Z1695 65),(R Z5641 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6747 u55 55),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3761,Z7554,Z3761,Z3761⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5122 u32 32) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5790 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2813 126),Z6895,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4129 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R Z5274 u22 22),Z1118,Z1118⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4906 u14 14) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1388,Z5488,Z1388,Z1388⟩,⟨Z2306,Z6514,Z2306,Z2306⟩,⟨Z3611,(R Z7404 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5029 u14 14) u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1746,Z5723,Z1746,Z1746⟩,⟨Z2560,(R Z6790 u80 80),Z2560,Z2560⟩,⟨Z3806,(R Z7594 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z823 1),(R Z5151 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1962,(R Z5811 u117 117),Z1962,Z1962⟩,⟨(R u116 Z2910 116),(R Z6939 u80 80),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4590 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R (R Z5294 u22 22) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,Z6222,Z2185,Z2185⟩,⟨Z3373,(R Z7188 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4928 u14 14) u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5602 u32 32),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u63 Z2404 63),Z6610,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3670,(R (R Z7446 u28 28) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u12 Z553 12),(R Z5049 u14 14),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1789 u36 36),Z5745,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2637 u52 52),(R Z6829 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3860,Z7709,Z3860,Z3860⟩⟩,⟨⟨(R u26 Z884 26),(R Z5172 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2012 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z6995 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4635 u109 109) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1222,(R Z5436 u32 32),Z1222,Z1222⟩,⟨Z2224,(R Z6362 u28 28),Z2224,Z2224⟩,⟨Z3447,Z7219,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4962 u14 14) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1637,(R (R Z5621 u32 32) u117 117),Z1637,Z1637⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6706 u55 55),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3715,Z7501,Z3715,Z3715⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5089 u32 32) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5766 u109 109),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6874,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨(R (R Z4049 u14 14) u84 84),(R (R Z7765 u28 28) u55 55),(R (R Z4049 u14 14) u84 84),(R (R Z4049 u14 14) u84 84)⟩⟩,⟨⟨Z940,(R Z5212 u22 22),Z940,Z940⟩,⟨(R u100 Z2057 100),(R Z5863 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7054,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4339 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4459 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1051 93),(R (R Z5260 u22 22) u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2091 57),(R Z6026 u55 55),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3117 116),(R Z7097 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z287,Z4683,Z287,Z287⟩,⟨Z1358,(R Z5469 u117 117),Z1358,Z1358⟩,⟨(R u12 Z2261 12),Z6450,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3563,Z7279,Z3563,Z3563⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z5015 u14 14),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u65 Z1703 65),(R (R Z5647 u32 32) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6753,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3776,(R Z7563 u55 55),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z742 71),(R Z5138 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,Z5796,Z1928,Z1928⟩,⟨(R Z2821 u117 117),(R Z6900 u55 55),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4139 u32 32) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4558 u109 109),Z35,Z35⟩,⟨(R Z1126 u94 94),(R Z5279 u22 22),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,⟨Z3326,Z7147,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4912 u14 14) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6538 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3633,(R Z7412 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z531,(R (R Z5033 u14 14) u109 109),Z531,Z531⟩,⟨(R u100 Z1753 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6796 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3827,Z7614,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z845 65),(R Z5155 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1974,(R Z5818 u109 109),Z1974,Z1974⟩,⟨(R u116 Z2923 116),(R Z6943 u80 80),(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R Z5299 u22 22) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R Z6306 u80 80),Z2189,Z2189⟩,⟨Z3382,(R Z7195 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4932 u14 14) u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R Z5608 u32 32),Z1553,Z1553⟩,⟨(R u63 Z2415 63),Z6634,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3677,(R (R (R Z7452 u28 28) u55 55) u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5058 u22 22) u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1799 100),(R Z5753 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2643 116),(R Z6843 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3864,Z7727,Z3864,Z3864⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5176 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z5840,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7023,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4237 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4643 u109 109),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1229 u84 84),(R Z5440 u32 32),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2236,Z6378,Z2236,Z2236⟩,⟨Z3491,Z7224,Z3491,Z3491⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4981 u14 14) u32 32),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5626 u32 32) u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2463,Z6726,Z2463,Z2463⟩,⟨Z3722,Z7513,Z3722,Z3722⟩⟩,⟨⟨Z696,(R (R Z5094 u84 84) u109 109),Z696,Z696⟩,⟨(R u100 Z1862 100),Z5771,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2703 116),(R Z6882 u55 55),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R (R Z4070 u14 14) u32 32),(R Z7822 u55 55),(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩,⟨⟨Z954,(R Z5216 u22 22),Z954,Z954⟩,⟨(R u100 Z2062 100),Z5958,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3033 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z5265 u22 22),Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R Z6062 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3207 126),Z7102,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z291,Z4702,Z291,Z291⟩,⟨Z1369,Z5475,Z1369,Z1369⟩,⟨(R u100 Z2273 100),Z6478,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3570,(R Z7291 u55 55),Z3570,Z3570⟩⟩,⟨⟨Z484,(R Z5019 u14 14),Z484,Z484⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z6761,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3783,Z7581,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z749 71),(R Z5142 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5800,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6911,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R Z5285 u22 22) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6174 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3339,Z7158,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4916 u14 14) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5497,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z6554 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3644,(R Z7418 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5038 u14 14) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1757,(R Z5734 u117 117),Z1757,Z1757⟩,⟨(R u116 Z2599 116),Z6803,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3831,(R Z7631 u55 55),Z3831,Z3831⟩⟩,⟨⟨(R u65 Z853 65),(R Z5160 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R Z5823 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4209 u22 22)⟩⟩,⟨⟨⟨Z87,(R Z4607 u117 117),Z87,Z87⟩,⟨Z1182,(R Z5305 u22 22),Z1182,Z1182⟩,⟨Z2198,(R Z6322 u80 80),Z2198,Z2198⟩,⟨Z3388,Z7202,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4953 u14 14) u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1580 93),(R Z5612 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2423,Z6654,Z2423,Z2423⟩,⟨Z3692,(R Z7476 u80 80),Z3692,Z3692⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5064 u22 22) u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5757 u117 117),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2648 116),Z6852,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3880,(R Z7745 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2024,Z5845,Z2024,Z2024⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7035 u55 55),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4653,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5456 u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2240,(R Z6398 u55 55),Z2240,Z2240⟩,⟨Z3505,Z7243,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4985 u14 14) u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),(R (R Z5630 u32 32) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6733 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3737,(R Z7526 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5098 u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,Z5776,Z1871,Z1871⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6887,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨(R Z4097 u14 14),Z7843,(R Z4097 u14 14),(R Z4097 u14 14)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5236 u22 22) u32 32),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z2069 100),Z5974,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z3048 121),Z7082,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4437 u32 32) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4445 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R (R Z5241 u22 22) u32 32),Z976,Z976⟩,⟨(R u100 Z2074 100),Z5994,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3071,Z7088,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4662,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5461,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u12 Z2246 12),Z6418,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3521,(R Z7253 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z428 65),(R Z5006 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R Z5638 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6739,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3758,Z7543,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1919 u109 109),(R Z5783 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6892,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4121 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R Z5271 u22 22),Z1112,Z1112⟩,⟨(R u121 Z2123 121),(R Z6110 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7125,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4715 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1376,(R Z5482 u109 109),Z1376,Z1376⟩,⟨(R u100 Z2282 100),Z6502,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3579,(R Z7400 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5025 u14 14) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u100 Z1740 100),Z5719,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3801,(R Z7591 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z811,(R Z5148 u84 84),Z811,Z811⟩,⟨Z1955,(R Z5807 u117 117),Z1955,Z1955⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z6935 u80 80),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),(R (R Z5290 u22 22) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6202,Z2177,Z2177⟩,⟨Z3357,Z7167,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1485 93),(R Z5504 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2396 u109 109),Z6582,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3661,(R Z7439 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z548 12),(R Z5045 u14 14),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1782,Z5741,Z1782,Z1782⟩,⟨Z2629,(R Z6817 u55 55),Z2629,Z2629⟩,⟨Z3854,(R Z7692 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z868,(R (R Z5166 u84 84) u109 109),Z868,Z868⟩,⟨(R u7 Z1995 7),(R Z5829 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6987,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4223 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4627 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1210,(R Z5433 u32 32),Z1210,Z1210⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨Z3443,Z7212,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z344 7),(R Z4959 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1590 93),(R Z5618 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6686 u55 55),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3710,Z7494,Z3710,Z3710⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5763 u109 109),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2665,Z6865,Z2665,Z2665⟩,⟨Z3885,(R Z7759 u28 28),Z3885,Z3885⟩⟩,⟨⟨Z932,(R Z5190 u84 84),Z932,Z932⟩,⟨(R Z2052 u36 36),(R Z5857 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3020 57),(R Z7043 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4450 u32 32),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5245 u22 22) u32 32),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7092,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z4668,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5466,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2254,Z6434,Z2254,Z2254⟩,⟨Z3547,Z7268,Z3547,Z3547⟩⟩,⟨⟨Z440,(R Z5012 u14 14),Z440,Z440⟩,⟨(R u65 Z1698 65),(R (R Z5643 u32 32) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6749 u80 80),Z2507,Z2507⟩,⟨Z3762,Z7557,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5791 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z6896,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4554,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z5275 u22 22),Z1121,Z1121⟩,⟨Z2138,(R Z6130 u28 28),Z2138,Z2138⟩,⟨Z3321,(R Z7133 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨Z2310,Z6518,Z2310,Z2310⟩,⟨Z3613,(R Z7406 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5030 u14 14) u109 109),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u100 Z1749 100),(R Z5725 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6792 u55 55) u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3808,(R (R Z7596 u28 28) u55 55),Z3808,Z3808⟩⟩,⟨⟨(R u1 Z827 1),(R Z5152 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1963,(R Z5812 u117 117),Z1963,Z1963⟩,⟨(R u116 Z2911 116),(R Z6940 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4591 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z5295 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,(R Z6230 u55 55),Z2186,Z2186⟩,⟨Z3375,(R Z7189 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5603 u32 32),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u63 Z2407 63),Z6614,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3671,(R (R Z7448 u28 28) u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5051 u14 14) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1790 u36 36),(R Z5747 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6832,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3861,Z7715,Z3861,Z3861⟩⟩,⟨⟨(R Z887 u22 22),(R Z5173 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2013 71),(R Z5835 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z6996 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4638 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1223,(R Z5437 u32 32),Z1223,Z1223⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨Z3449,Z7220,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z366 71),(R Z4963 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5622 u32 32),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2454,Z6713,Z2454,Z2454⟩,⟨Z3716,Z7503,Z3716,Z3716⟩⟩,⟨⟨Z683,(R Z5091 u84 84),Z683,Z683⟩,⟨(R u100 Z1859 100),Z5768,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2697 116),Z6875,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨(R (R Z4050 u14 14) u84 84),(R (R Z7767 u28 28) u55 55),(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨Z941,(R Z5213 u22 22),Z941,Z941⟩,⟨Z2058,(R Z5864 u117 117),Z2058,Z2058⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7064,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4462 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1054 93),(R Z5261 u22 22),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2093 57),Z6030,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3120 u128 128),Z7098,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z288,Z4686,Z288,Z288⟩,⟨(R Z1363 u28 28),Z5470,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2269,Z6462,Z2269,Z2269⟩,⟨Z3564,Z7283,Z3564,Z3564⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z5016 u14 14),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u65 Z1704 65),(R (R Z5648 u32 32) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),(R Z6754 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3778,(R Z7565 u55 55),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z745 71),(R Z5139 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,Z5797,Z1931,Z1931⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6902 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4559 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u94 94),(R Z5280 u22 22),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6154,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,Z7148,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4913 u14 14) u84 84) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,Z5494,Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6542 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3635,(R (R Z7413 u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z535,(R (R Z5034 u14 14) u109 109),Z535,Z535⟩,⟨(R u100 Z1754 100),(R Z5730 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6798,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3828,Z7623,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5157 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1975,(R (R Z5819 u109 109) u117 117),Z1975,Z1975⟩,⟨(R Z2928 u128 128),Z6947,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4598,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R Z5300 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,(R (R Z6310 u28 28) u80 80),Z2194,Z2194⟩,⟨Z3384,(R Z7198 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u63 Z1571 63),(R (R Z5609 u32 32) u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2417 63),Z6638,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3689,(R Z7464 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1805,Z5754,Z1805,Z1805⟩,⟨(R u116 Z2644 116),(R Z6844 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3866,(R Z7736 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5178 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z5841,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7024,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4649,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1231 u84 84),(R Z5441 u32 32),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2237,Z6382,Z2237,Z2237⟩,⟨Z3495,Z7234,Z3495,Z3495⟩⟩,⟨⟨Z387,(R (R Z4982 u14 14) u32 32),Z387,Z387⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5627 u32 32) u109 109),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2472,Z6727,Z2472,Z2472⟩,⟨Z3724,Z7515,Z3724,Z3724⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5095 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5772,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6884,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨(R (R Z4071 u14 14) u32 32),(R Z7829 u55 55),(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨Z958,(R (R Z5218 u22 22) u117 117),Z958,Z958⟩,⟨Z2064,Z5962,Z2064,Z2064⟩,⟨(R u57 Z3034 57),(R Z7078 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4522 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,(R Z5266 u22 22),Z1105,Z1105⟩,⟨Z2105,Z6074,Z2105,Z2105⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7103,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z293,Z4704,Z293,Z293⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨Z2274,Z6482,Z2274,Z2274⟩,⟨Z3572,(R Z7322 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5021 u14 14) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1730,Z5712,Z1730,Z1730⟩,⟨(R u57 Z2525 57),(R Z6763 u55 55),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3784,Z7584,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z751 71),(R Z5143 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5802,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2876 u127 127),Z6913,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4153 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R Z5286 u22 22) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2167,Z6178,Z2167,Z2167⟩,⟨Z3341,Z7159,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5499 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6558 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3645,(R Z7419 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R Z543 u76 76),(R Z5040 u14 14),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1758,Z5736,Z1758,Z1758⟩,⟨(R u116 Z2602 116),(R Z6808 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3833,Z7637,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5161 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6967,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4211 u22 22)⟩⟩,⟨⟨⟨Z88,Z4614,Z88,Z88⟩,⟨Z1189,(R (R Z5307 u22 22) u117 117),Z1189,Z1189⟩,⟨Z2207,(R Z6330 u80 80),Z2207,Z2207⟩,⟨Z3390,Z7204,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z340 7),(R Z4955 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1581 93),(R (R Z5613 u32 32) u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2432,Z6658,Z2432,Z2432⟩,⟨Z3696,(R Z7479 u80 80),Z3696,Z3696⟩⟩,⟨⟨Z599,(R (R (R Z5065 u22 22) u84 84) u109 109),Z599,Z599⟩,⟨(R u100 Z1848 100),Z5758,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2649 116),Z6857,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3881,(R Z7751 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z917,(R Z5184 u84 84),Z917,Z917⟩,⟨Z2030,(R Z5847 u117 117),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7038 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4318 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4654,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5457,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨Z3506,Z7244,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4986 u14 14) u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),(R Z5632 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6734,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3738,(R Z7527 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5099 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1879,Z5777,Z1879,Z1879⟩,⟨Z2738,Z6888,Z2738,Z2738⟩,⟨(R Z4099 u14 14),(R Z7847 u55 55),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5237 u22 22) u32 32),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2070,Z5978,Z2070,Z2070⟩,⟨(R u121 Z3058 121),Z7084,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4438 u32 32) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4446 u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,(R (R Z5242 u22 22) u32 32),Z982,Z982⟩,⟨(R u100 Z2075 100),Z5998,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7089,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4663,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5462,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2248,Z6422,Z2248,Z2248⟩,⟨Z3524,(R Z7254 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z430 65),(R Z5007 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R (R Z5639 u32 32) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6744,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3759,Z7548,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5120 u32 32) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u117 117),(R Z5784 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2809 126),Z6893,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4537 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z5272 u22 22),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,(R Z7129 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z306 7),(R Z4716 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1379,(R Z5485 u109 109),Z1379,Z1379⟩,⟨(R u100 Z2285 100),Z6506,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3609,(R (R Z7401 u28 28) u80 80),Z3609,Z3609⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5026 u14 14),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1741 100),Z5720,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),(R Z6788 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3803,(R Z7592 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5149 u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z5808,Z1957,Z1957⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R Z6936 u28 28) u80 80),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4582,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R Z5292 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z6214,Z2180,Z2180⟩,⟨Z3359,(R Z7169 u55 55),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4926 u14 14) u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1487 93),(R Z5599 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2401,Z6586,Z2401,Z2401⟩,⟨Z3663,(R Z7440 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5047 u14 14) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1787 u36 36),(R Z5743 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6823,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3858,(R Z7693 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5169 u84 84) u109 109),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2007 71),(R Z5830 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),Z6989,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4225 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4630 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1212,(R Z5434 u32 32),Z1212,Z1212⟩,⟨Z2221,Z6354,Z2221,Z2221⟩,⟨Z3445,Z7216,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z361 71),(R Z4960 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1591 93),(R Z5619 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6690,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3712,Z7497,Z3712,Z3712⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5070 u22 22) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5764 u109 109) u117 117),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2693 116),Z6866,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z3903 u84 84),(R Z7760 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z935,(R (R Z5209 u22 22) u32 32),Z935,Z935⟩,⟨(R Z2053 u36 36),(R Z5858 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3021 57),Z7049,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4454 u32 32) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5258 u22 22),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z6014,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3105 116),(R Z7094 u55 55),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4674,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5467,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u12 Z2255 12),Z6438,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3550,Z7269,Z3550,Z3550⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z5013 u14 14) u109 109),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u65 Z1700 65),(R Z5644 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6750,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,Z7558,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5124 u32 32) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,(R Z5793 u109 109),Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z6897,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4137 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4555,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u94 94),(R (R Z5277 u22 22) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2140,Z6138,Z2140,Z2140⟩,⟨Z3323,(R (R Z7136 u28 28) u55 55),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4910 u14 14) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,(R Z5490 u117 117),Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),Z6522,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3620,(R Z7407 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5031 u14 14) u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u100 Z1750 100),(R Z5726 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6793,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z7608,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5153 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,Z5814,Z1966,Z1966⟩,⟨(R u116 Z2916 116),(R Z6941 u80 80),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R Z5296 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R Z6294 u80 80),Z2187,Z2187⟩,⟨Z3378,(R Z7191 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4930 u14 14) u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5604 u32 32) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2409 63),Z6618,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3672,(R (R Z7449 u28 28) u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5052 u14 14) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1793 100),(R Z5748 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2640 116),Z6835,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3862,Z7723,Z3862,Z3862⟩⟩,⟨⟨Z897,(R (R Z5174 u84 84) u117 117),Z897,Z897⟩,⟨(R u71 Z2016 71),Z5838,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7019,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4230 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4639 u109 109),Z141,Z141⟩,⟨Z1224,(R Z5438 u32 32),Z1224,Z1224⟩,⟨Z2233,Z6370,Z2233,Z2233⟩,⟨Z3472,Z7222,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z367 71),(R Z4964 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5623 u32 32),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2459,Z6723,Z2459,Z2459⟩,⟨Z3718,Z7506,Z3718,Z3718⟩⟩,⟨⟨Z685,(R Z5092 u84 84),Z685,Z685⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5769,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6878,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨(R (R Z4051 u14 14) u84 84),Z7800,(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨Z942,(R (R Z5214 u22 22) u109 109),Z942,Z942⟩,⟨Z2059,(R Z5869 u117 117),Z2059,Z2059⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7068 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4463 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1060 93),(R Z5262 u22 22),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2095 57),Z6050,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z7099,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z289,Z4687,Z289,Z289⟩,⟨(R Z1364 u28 28),Z5471,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 Z2270 100),Z6466,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3568,Z7287,Z3568,Z3568⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5017 u14 14) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1712,(R Z5650 u32 32),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,(R Z7568 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5140 u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1937,(R Z5798 u117 117),Z1937,Z1937⟩,⟨(R (R Z2873 u117 117) u127 127),Z6904,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4561,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1128 u94 94),(R (R Z5281 u22 22) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6158,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3335,(R Z7151 u55 55),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4914 u14 14) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1427,(R Z5495 u117 117),Z1427,Z1427⟩,⟨(R Z2321 u61 61),(R Z6546 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3641,(R Z7415 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z538,(R Z5036 u14 14),Z538,Z538⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R u116 Z2590 116),Z6799,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3829,Z7624,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z849 65),(R Z5158 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1976,(R Z5820 u109 109),Z1976,Z1976⟩,⟨(R u57 Z2939 57),Z6953,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4201 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R Z5301 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z6314 u80 80),Z2196,Z2196⟩,⟨Z3385,(R Z7199 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4934 u14 14) u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1572 63),(R Z5610 u32 32),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2418 63),Z6642,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3690,(R (R Z7467 u55 55) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5062 u22 22) u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1817,Z5755,Z1817,Z1817⟩,⟨(R u116 Z2645 116),(R Z6845 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3868,(R Z7738 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z913 u84 84),(R Z5180 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5843 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z7026 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4243 u22 22)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4650,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1233 u84 84),Z5454,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2238,Z6386,Z2238,Z2238⟩,⟨Z3498,Z7240,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,(R (R (R Z5628 u32 32) u109 109) u117 117),Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),Z6728,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3733,Z7517,Z3733,Z3733⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5096 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5774,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6885,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨(R Z4082 u14 14),(R Z7831 u55 55),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩,⟨⟨(R Z964 u84 84),(R Z5219 u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z2067 100),Z5966,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3046 121),(R Z7079 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4429 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4523 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,(R Z5268 u22 22),Z1106,Z1106⟩,⟨(R u121 Z2112 121),Z6082,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z7104,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z294,(R Z4709 u117 117),Z294,Z294⟩,⟨Z1372,Z5478,Z1372,Z1372⟩,⟨(R u100 Z2276 100),(R Z6490 u55 55),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3574,(R Z7354 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z488 u76 76),(R Z5022 u14 14),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1732,(R Z5713 u117 117),Z1732,Z1732⟩,⟨(R u121 Z2535 121),(R Z6779 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3786,(R Z7588 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5144 u84 84) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1951,(R Z5803 u117 117),Z1951,Z1951⟩,⟨(R (R Z2877 u117 117) u127 127),Z6914,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4570,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z5287 u22 22) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2169,Z6182,Z2169,Z2169⟩,⟨Z3351,Z7160,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4918 u14 14) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5500,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R (R Z6566 u28 28) u55 55),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3647,(R Z7431 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R Z544 u76 76),(R Z5042 u14 14),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨Z2605,Z6811,Z2605,Z2605⟩,⟨Z3835,Z7674,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z856 65),(R Z5162 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z5825 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6968,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4213 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1201,(R (R Z5308 u22 22) u117 117),Z1201,Z1201⟩,⟨Z2212,(R Z6334 u80 80),Z2212,Z2212⟩,⟨Z3433,(R Z7205 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z341 7),(R Z4956 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1582 93),(R Z5614 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2434,(R Z6670 u55 55),Z2434,Z2434⟩,⟨Z3701,(R Z7483 u80 80),Z3701,Z3701⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5066 u22 22) u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1849 100),Z5759,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2655,Z6858,Z2655,Z2655⟩,⟨Z3882,(R (R Z7753 u28 28) u55 55),Z3882,Z3882⟩⟩,⟨⟨Z921,(R Z5185 u84 84),Z921,Z921⟩,⟨Z2033,(R Z5848 u117 117),Z2033,Z2033⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7039,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4325⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4657 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5458,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z3509,Z7245,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1675 1),(R Z5633 u32 32),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2481,Z6735,Z2481,Z2481⟩,⟨Z3739,(R Z7528 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z705,(R (R Z5116 u32 32) u84 84),Z705,Z705⟩,⟨Z1893,(R Z5779 u117 117),Z1893,Z1893⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6889,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨(R (R Z4105 u14 14) u117 117),(R Z7850 u55 55),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩,⟨⟨Z969,(R (R Z5238 u22 22) u32 32),Z969,Z969⟩,⟨Z2071,Z5982,Z2071,Z2071⟩,⟨(R u121 Z3059 121),(R Z7085 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4439 u32 32) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4447 u32 32),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5243 u22 22) u32 32) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2076,Z6002,Z2076,Z2076⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7090,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4666,Z247,Z247⟩,⟨(R u30 (R u26 Z1293 26) 30),Z5464,(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u12 Z2249 12),Z6426,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3545,(R (R Z7256 u28 28) u55 55),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5008 u14 14) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z5640 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6745,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3760,Z7549,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5121 u32 32) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5786,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2812 126),Z6894,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4539 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R (R Z5273 u22 22) u117 117),Z1115,Z1115⟩,⟨(R Z2131 u109 109),Z6118,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3318,(R Z7130 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1384,(R Z5486 u109 109),Z1384,Z1384⟩,⟨(R Z2291 u76 76),Z6510,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3610,(R Z7403 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z493,(R Z5027 u14 14),Z493,Z493⟩,⟨Z1744,(R Z5721 u117 117),Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R Z6789 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3805,(R Z7593 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,Z5809,Z1959,Z1959⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6938 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4584,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R Z5293 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,Z6218,Z2183,Z2183⟩,⟨Z3372,(R Z7171 u55 55),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4927 u14 14) u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1490 93),(R (R Z5600 u32 32) u109 109),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2402,Z6602,Z2402,Z2402⟩,⟨Z3665,(R (R Z7445 u28 28) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u12 Z551 12),(R Z5048 u14 14),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1788 u36 36),Z5744,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6826,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3859,(R Z7694 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5170 u84 84) u109 109),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2010 71),(R (R Z5832 u109 109) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),(R Z6993 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4634 u109 109) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1217,(R (R Z5435 u32 32) u109 109),Z1217,Z1217⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z363 71),(R Z4961 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1604 u127 127),(R Z5620 u32 32),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2452 u127 127),(R Z6698 u55 55),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,Z7498,Z3713,Z3713⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z5071 u22 22) u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u100 Z1857 100),(R Z5765 u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2694 116),Z6869,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3967,(R Z7763 u28 28),Z3967,Z3967⟩⟩,⟨⟨Z938,(R Z5211 u22 22),Z938,Z938⟩,⟨(R Z2055 u36 36),Z5860,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3022 57),Z7050,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4337 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4458 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5259 u22 22),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u57 Z2089 57),Z6018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3106 116),Z7096,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z284,Z4682,Z284,Z284⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨(R u12 Z2258 12),(R Z6446 u55 55),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3551,(R Z7271 u55 55),Z3551,Z3551⟩⟩,⟨⟨(R u26 Z450 26),(R Z5014 u14 14),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1701 65),(R Z5645 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z6751,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,Z7561,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5125 u32 32) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,(R Z5794 u109 109),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6898,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4556,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u94 94),(R Z5278 u22 22),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,Z6142,Z2145,Z2145⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4911 u14 14) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,Z5491,Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6530 u55 55),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3632,(R Z7408 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u100 Z1752 100),(R Z5727 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6795,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3826,Z7609,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z843 65),(R Z5154 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1971,(R Z5817 u109 109),Z1971,Z1971⟩,⟨(R u116 Z2917 116),(R Z6942 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z5298 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,(R Z6298 u80 80),Z2188,Z2188⟩,⟨Z3380,(R (R Z7192 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z334,(R (R Z4931 u14 14) u22 22),Z334,Z334⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5606 u32 32),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u63 Z2413 63),(R Z6626 u55 55),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3675,(R (R Z7450 u28 28) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u12 Z559 12),(R Z5054 u14 14),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u100 Z1796 100),Z5750,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2642 116),(R Z6840 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3863,Z7724,Z3863,Z3863⟩⟩,⟨⟨Z909,(R Z5175 u84 84),Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z5839 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7022,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4231 u22 22)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4642 u109 109),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1228,(R (R Z5439 u32 32) u117 117),Z1228,Z1228⟩,⟨Z2234,Z6374,Z2234,Z2234⟩,⟨Z3475,Z7223,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4980 u14 14) u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5625 u32 32) u109 109),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2461,Z6725,Z2461,Z2461⟩,⟨Z3719,(R Z7512 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z687,(R Z5093 u84 84),Z687,Z687⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5770 u117 117),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6880 u55 55),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨(R Z4062 u14 14),Z7812,(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩,⟨⟨Z943,(R Z5215 u22 22),Z943,Z943⟩,⟨(R u100 Z2061 100),Z5954,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3032 57),(R Z7069 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4513,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R (R Z5264 u22 22) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2097 57),Z6058,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),Z7100,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z290,Z4688,Z290,Z290⟩,⟨(R Z1365 u28 28),(R Z5473 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2271,Z6470,Z2271,Z2271⟩,⟨Z3569,(R Z7289 u55 55),Z3569,Z3569⟩⟩,⟨⟨Z473,(R Z5018 u14 14),Z473,Z473⟩,⟨Z1720,Z5710,Z1720,Z1720⟩,⟨(R u57 Z2521 57),Z6760,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3782,(R Z7578 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z748 71),(R Z5141 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5799,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6906,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5283 u22 22),Z1129,Z1129⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6166 u55 55),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3337,Z7155,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4915 u14 14) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5496,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6550 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3642,(R Z7417 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z540 u76 76),(R Z5037 u14 14),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1756,Z5733,Z1756,Z1756⟩,⟨(R u116 Z2598 116),Z6802,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3830,Z7627,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z851 65),(R Z5159 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,(R Z5821 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6956,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4606 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R (R Z5303 u22 22) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2197,(R Z6318 u80 80),Z2197,Z2197⟩,⟨Z3386,(R (R Z7201 u55 55) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4935 u14 14) u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5611 u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u63 Z2420 63),(R Z6650 u55 55),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3691,(R Z7475 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5063 u22 22) u84 84),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u100 Z1846 100),Z5756,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2646 116),(R (R Z6847 u28 28) u55 55),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3875,(R Z7742 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5181 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z5844,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7031,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4651,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5455,Z1235,Z1235⟩,⟨Z2239,Z6390,Z2239,Z2239⟩,⟨Z3501,Z7241,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4984 u14 14) u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),(R (R Z5629 u32 32) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6731,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3735,Z7518,Z3735,Z3735⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5097 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1866 100),(R Z5775 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6886 u80 80),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨(R (R Z4091 u14 14) u109 109),Z7837,(R (R Z4091 u14 14) u109 109),(R (R Z4091 u14 14) u109 109)⟩⟩,⟨⟨(R Z966 u84 84),(R Z5220 u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z2068 100),(R Z5970 u80 80),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z3047 121),(R (R Z7081 u55 55) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4434 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4527,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R Z5269 u22 22) u109 109),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z6098 u55 55),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7118 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z295,(R Z4711 u117 117),Z295,Z295⟩,⟨Z1373,Z5479,Z1373,Z1373⟩,⟨(R u100 Z2279 100),(R Z6494 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3575,(R Z7357 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5023 u14 14),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1734 u36 36),Z5715,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2541 121),(R Z6780 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3787,(R Z7589 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u12 Z776 12),(R Z5145 u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1952,Z5804,Z1952,Z1952⟩,⟨Z2878,Z6926,Z2878,Z2878⟩,(R Z4155 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4574 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6190,Z2171,Z2171⟩,⟨Z3352,Z7163,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4919 u14 14) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5501,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),Z6570,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,(R Z7436 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z545,(R (R Z5043 u14 14) u117 117),Z545,Z545⟩,⟨Z1765,(R Z5739 u117 117),Z1765,Z1765⟩,⟨Z2611,Z6814,Z2611,Z2611⟩,⟨Z3837,Z7675,Z3837,Z3837⟩⟩,⟨⟨Z859,(R Z5163 u84 84),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z5826 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5310 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2213,(R Z6338 u80 80),Z2213,Z2213⟩,⟨Z3437,Z7208,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z342 7),(R Z4957 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1584,(R Z5615 u32 32),Z1584,Z1584⟩,⟨(R (R Z2448 u109 109) u127 127),Z6674,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3707,(R (R Z7485 u55 55) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5067 u22 22) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5761 u109 109),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2657,Z6860,Z2657,Z2657⟩,⟨Z3883,(R Z7754 u28 28),Z3883,Z3883⟩⟩,⟨⟨Z924,(R (R Z5187 u84 84) u117 117),Z924,Z924⟩,⟨Z2044,Z5854,Z2044,Z2044⟩,⟨Z3018,Z7040,Z3018,Z3018⟩,Z4326⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z5459,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,(R Z6410 u28 28),Z2243,Z2243⟩,⟨Z3512,(R Z7249 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4988 u14 14) u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1677 1),(R (R Z5634 u32 32) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2482,Z6737,Z2482,Z2482⟩,⟨Z3754,(R (R Z7530 u28 28) u55 55),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5117 u32 32) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1894,Z5780,Z1894,Z1894⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6890,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R (R Z4107 u14 14) u117 117)⟩,⟨⟨Z971,(R (R (R Z5239 u22 22) u32 32) u109 109),Z971,Z971⟩,⟨Z2072,Z5986,Z2072,Z2072⟩,⟨(R u121 Z3060 121),Z7086,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4442 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31943 ok31943)
