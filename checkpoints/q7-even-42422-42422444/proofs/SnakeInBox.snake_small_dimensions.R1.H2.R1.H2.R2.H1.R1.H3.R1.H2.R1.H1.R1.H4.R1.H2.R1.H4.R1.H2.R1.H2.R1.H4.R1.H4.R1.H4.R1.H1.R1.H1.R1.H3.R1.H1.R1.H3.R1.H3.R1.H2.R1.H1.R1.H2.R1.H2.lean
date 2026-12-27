import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810733704162213916) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 9150422824656682041388) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 8634103163766457532500) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7453232291282698944544) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 864791193341919286) (lf 352267) (lf 352267)) (node (lf 32438613270563) (lf 918833286473154612) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964745) (lf 134700241453078) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 936845485422542896) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715085) (lf 1035937872303685643) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 981884780768084022) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376005711) (lf 1103512763743715396) (lf 6376005711) (lf 6376005711)) (lf 2007269)) (node (node (lf 85232590831888008332066826) (lf 6641602571436743295004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 8634058116775067467840) (lf 12953526453) (lf 12953526453)) (node (lf 14295916741) (lf 7010528436916257636364) (lf 14295916741) (lf 14295916741)) (lf 3277083))) (node (node (node (lf 1597573) (lf 819749699509993516) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 8486457131592242069548) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 9150639022727563657306) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 7453232293481722200100) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 1116992772206690358) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 8855419039062914973748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1103478676735262756) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 7453376422963449479230) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 981901276328181844) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9150666024534118629430) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 7305631303900850290696) (lf 16040714439) (lf 16040714439)) (lf 17181868268)) (node (node (lf 17594132414476) (lf 8043600157037493141532) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911211163) (lf 8043735289215570313288) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549304248956297288) (lf 7453178242589612261398) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 1116987273641295883) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 9150666019036560490540) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 1103464381204840456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974503) (lf 936838888352776228) (lf 1974503) (lf 1974503))) (node (node (lf 647179) (lf 1080966174479351866) (lf 647179) (lf 647179)) (node (lf 130303739076749) (lf 9150666023434607001652) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314768067) (lf 134701315194918) (lf 129207314768067) (lf 129207314768067)) (lf 16040911023)) (node (node (lf 12147990661) (lf 1035947767908483083) (lf 12147990661) (lf 12147990661)) (node (lf 12550824083) (lf 8634031091878768312378) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487312) (lf 7453340364479616499720) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3187075)) (node (node (lf 4228112411) (lf 8634031075386093895708) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405487) (lf 1080973869248675912) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 720660608680460314) (lf 120410617757850) (lf 120410617757850)) (lf 3211591))) (node (node (node (lf 1368199) (lf 98962489376779) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 8633913994989921583156) (lf 1450151) (lf 1450151)) (node (lf 12027736546106405347334) (lf 1103472078054785036) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 60480320979018) (lf 891803991590617126) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433759) (lf 1116998269764829248) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 8633977046484216512566) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 134703329247300) (lf 114912724082829) (lf 114912724082829)) (lf 9445818464107209818288)) (node (node (lf 1319063) (lf 1035953265466703883) (lf 1319063) (lf 1319063)) (node (lf 105015642841239) (lf 9150666026733141884986) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107603027) (lf 6272586616372495335436) (lf 6107603027) (lf 6107603027)) (lf 3293453)) (node (node (lf 35736342749213) (lf 7527082324569524437036) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362584112) (lf 1026932871938179148) (lf 4362584112) (lf 4362584112)) (node (lf 53332287299617) (lf 7674638252865355120666) (lf 53332287299617) (lf 53332287299617)) (lf 3342681)))) (node (node (node (node (lf 548869) (lf 954848892238331932) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 864785692898099244) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 9150639019429028773972) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 891813892027105312) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1400971) (lf 954863185621057590) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 9150503893848021368884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 1103472079396962336) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177957) (lf 909834889216999492) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 1117002668079775816) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 9150566945342316298294) (lf 12953460911) (lf 12953460911)) (node (lf 7449731147) (lf 134703731114058) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 102814874558611) (lf 6715425576528734748700) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581241) (lf 9150611986836148224064) (lf 1581241) (lf 1581241)) (node (lf 14161600663) (lf 7453277316283856453644) (lf 14161600663) (lf 14161600663)) (lf 3244321))) (node (node (node (lf 1204363) (lf 900814492802809900) (lf 1204363) (lf 1204363)) (node (lf 10773348927599370608644) (lf 8412697176895033917484) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55530505150469) (lf 1080989262411497568) (lf 55530505150469) (lf 55530505150469)) (node (lf 531481387455791142) (lf 765702102512386084) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 112710479093893) (lf 864793392365174842) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 1053941275965521972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979639883) (lf 1103490771363348516) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 936853182003937342) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286291) (lf 116557561462868) (lf 1286291) (lf 1286291)) (node (lf 3557187603) (lf 7527172404258653405242) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412361) (lf 7453223270889304653832) (lf 53331750412361) (lf 53331750412361)) (lf 16040845503)) (node (node (lf 2147721228) (lf 8412553052910864777244) (lf 2147721228) (lf 2147721228)) (node (lf 104466155389082) (lf 8634031099575349706824) (lf 104466155389082) (lf 104466155389082)) (node (lf 51683154083914) (lf 7453232285785140805654) (lf 51683154083914) (lf 51683154083914)) (lf 3178801))) (node (node (node (lf 1155205) (lf 837768490630152203) (lf 1155205) (lf 1155205)) (node (lf 1368103) (lf 8043600170231632674868) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1103475376321282056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081637) (lf 828759099599880230) (lf 16712081637) (lf 16712081637))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 7822284278442500816950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634058123378647646346) (lf 134702523826218) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7584202832)) (node (node (lf 954862087519223940) (lf 1117012562409111563) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 434226) (lf 9150566947541339553850) (lf 434226) (lf 434226)) (node (lf 132505178595529) (lf 7453376393276635529224) (lf 132505178595529) (lf 132505178595529)) (lf 3318163)) (node (node (lf 6375858207) (lf 1053928081825988636) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 8855464086054305038408) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393756454942) (lf 7453223280784909303834) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 1035926879402246196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 8633941016587685855284) (lf 11879620745) (lf 11879620745)) (node (lf 13893181639) (lf 134702523580428) (lf 13893181639) (lf 13893181639)) (node (lf 131407546245323) (lf 7010555475006696325162) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187857) (lf 954873077803057159) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 918834385984782390) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 16443179096) (lf 114912724033677) (lf 114912724033677)) (lf 811091)) (node (node (lf 1319049) (lf 1117018060974129252) (lf 1319049) (lf 1319049)) (node (lf 828762948696850582) (lf 900825485033406528) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14295916691) (lf 7453178237092054122508) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 53330676293649) (lf 8855247897879028072492) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389105) (lf 9150621000632472748108) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332220182560) (lf 936849887898239002) (lf 53332220182560) (lf 53332220182560)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 1035913683047514123) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8043681230626878980140) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1053962166686449754) (lf 14161633475) (lf 14161633475)) (node (lf 6778798116) (lf 999900283084193824) (lf 6778798116) (lf 6778798116))) (node (node (lf 42334217707533) (lf 100064618610742) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218878664867) (lf 8486457135990288580660) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027399367) (lf 1103486373048336416) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 108863999901766) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 1026932871938015243) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 1080963973644025910) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 134706147213400) (lf 14027448523) (lf 14027448523)) (lf 991350)) (node (node (lf 120409073901723) (lf 810733701276532764) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 7822338331533634011208) (lf 1531963) (lf 1531963)) (node (lf 14094483606) (lf 891813890684928012) (lf 14094483606) (lf 14094483606)) (lf 3227941))) (node (node (node (lf 1597587) (lf 954857688331354156) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 1026915279752134700) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853827) (lf 1117024657037197408) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 909828290805055524) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 954865384912748602) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 8634103146174271488052) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 1103512761596231716) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194343) (lf 1071964470836396100) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295474323) (lf 1035944469373550603) (lf 14295474323) (lf 14295474323)) (node (lf 12282405043) (lf 8412616119798322495546) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 7453250292487068925960) (lf 62127843418185) (lf 62127843418185)) (lf 15973728446)) (node (node (lf 10805813389) (lf 7527172387765978988572) (lf 10805813389) (lf 10805813389)) (node (lf 35738356244527) (lf 8412697192288196706376) (lf 35738356244527) (lf 35738356244527)) (node (lf 423388398255423514) (lf 909828289865531414) (lf 423388398255423514) (lf 423388398255423514)) (lf 3309873))) (node (node (node (lf 1613957) (lf 918833285130780683) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 8633895980591412068404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1103489669972656136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876169) (lf 891813892429758502) (lf 1876169) (lf 1876169))) (node (node (lf 1433745) (lf 954868679756480523) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 8633941017687197483062) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 134701583630378) (lf 44535388921869) (lf 44535388921869)) (lf 132507192107185)) (node (node (lf 1252030385236402182) (lf 125353654517856) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1098979476296319140) (lf 1080966172667281466) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132505178546321) (lf 909801897425715208) (lf 132505178546321) (lf 132505178546321)) (lf 3227913)) (node (node (lf 14966595743) (lf 9150611967044938924060) (lf 14966595743) (lf 14966595743)) (node (lf 12819325111) (lf 9150620998433449492552) (lf 12819325111) (lf 12819325111)) (node (lf 1827035) (lf 7453232287984164061210) (lf 1827035) (lf 1827035)) (lf 3211601))) (node (node (node (lf 1122437) (lf 1080962874132037643) (lf 1122437) (lf 1122437)) (node (lf 1351817) (lf 8043681235024925491252) (lf 1351817) (lf 1351817)) (node (lf 15503843527) (lf 1103496267310956556) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962027) (lf 936849888971980842) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 109957605818375) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8855355989767643299894) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 1103490773108179006) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007267)) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 9150503900445091135552) (lf 12416639157) (lf 12416639157)) (node (lf 14698569923) (lf 7453205258689818394636) (lf 14698569923) (lf 14698569923)) (lf 3162391)) (node (node (lf 10625756967207516225552) (lf 7822239236948668891180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 869299194036617376) (lf 8855419056655101018196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806339) (lf 7453367395972985421850) (lf 6778806339) (lf 6778806339)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 1116978477548142603) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 8855337969871575646252) (lf 15235113123) (lf 15235113123)) (node (lf 42336097181763) (lf 8855464095949909688410) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676933) (lf 7674755349754201849888) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 1035927978913873974) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 981883681256456244) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455598217) (lf 134700912541728) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 1071967774337515594) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1237139) (lf 1053954472319729740) (lf 1237139) (lf 1237139)) (node (lf 12953460881) (lf 8855464076158700388406) (lf 12953460881) (lf 12953460881)) (node (lf 13893198023) (lf 7453115184498247565320) (lf 13893198023) (lf 13893198023)) (lf 140754200461496)) (node (node (lf 8043618172539944263818) (lf 8855247889082935050268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34088820293658) (lf 8486421118188385828936) (lf 34088820293658) (lf 34088820293658)) (node (lf 66526963769429) (lf 1071957875780075532) (lf 66526963769429) (lf 66526963769429)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 9150611975841031946284) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 9150666049822886068324) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175128805) (lf 891802892078989348) (lf 16175128805) (lf 16175128805))) (node (node (lf 139275) (lf 1026922976333217803) (lf 139275) (lf 139275)) (node (lf 24741830492172) (lf 8855473082258443518004) (lf 24741830492172) (lf 24741830492172)) (node (lf 129206375243971) (lf 1103489671985922086) (lf 129206375243971) (lf 129206375243971)) (lf 131407411994831)) (node (node (lf 1745053) (lf 1117009263874179083) (lf 1745053) (lf 1745053)) (node (lf 12550856883) (lf 9150485882748046737466) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 909828288926007304) (lf 53331750363153) (lf 53331750363153)) (lf 17249018097)) (node (node (lf 2214846487) (lf 8486403079600620503068) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 9150566955237920948296) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410684874907) (lf 909809594007109654) (lf 120410684874907) (lf 120410684874907)) (lf 3178821))) (node (node (node (lf 319495) (lf 981883683873701940) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 7822257255745224917044) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 134699301928968) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040009) (lf 999900283486847014) (lf 2040009) (lf 2040009))) (node (node (lf 1695883) (lf 105559559241739) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 8043681236124437119030) (lf 4228243499) (lf 4228243499)) (node (lf 43985633099788) (lf 1103490772168654896) (lf 43985633099788) (lf 43985633099788)) (lf 16175177937)) (node (node (lf 12282224791) (lf 128649974775819) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576742) (lf 9150611983537613340730) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1080978823360118928) (lf 5682272791614206427148) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3178765)) (node (node (lf 12819095703) (lf 9150666010240467468316) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 8855392030659290234956) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 7453250302382673575962) (lf 1826975) (lf 1826975)) (lf 3342673))) (node (node (node (lf 1646729) (lf 1116991672963498036) (lf 1646729) (lf 1646729)) (node (lf 1515657) (lf 8633977045384704884788) (lf 1515657) (lf 1515657)) (node (lf 48933166964805) (lf 134702523662358) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690218) (lf 8781532978078582079530) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288604689) (lf 1026930675263766600) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 8486457137089800208438) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027648652) (lf 1103490773510832196) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1859763)) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 8855392024062220468288) (lf 136902151184567) (lf 136902151184567)) (node (lf 48384216547396) (lf 738667310608580620) (lf 48384216547396) (lf 48384216547396)) (lf 3293463)) (node (node (lf 12953329821) (lf 9150404810258172526636) (lf 12953329821) (lf 12953329821)) (node (lf 1153027619828400288) (lf 1053958868151566420) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772459235) (lf 8191264180520473935898) (lf 15772459235) (lf 15772459235)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 819740903416971292) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 7379562415175108132908) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 8855464092651374805076) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7674593220167616217120) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 900819990092513334) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 8486421107193269551156) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852101) (lf 134702523695130) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 909831590682116158) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456909) (lf 1053952273296474184) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 8412697182392592056374) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 1103496271203270726) (lf 7449747535) (lf 7449747535)) (lf 2007253)) (node (node (lf 85232590957989897410068490) (lf 7379472334386467536924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 9150566950839874437184) (lf 136902151184565) (lf 136902151184565)) (node (lf 134154714497220) (lf 7453250294686092181516) (lf 134154714497220) (lf 134154714497220)) (lf 3326235))) (node (node (node (lf 1204359) (lf 837764098019508268) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 8634031084182186917932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 9150666044325327929434) (lf 55531042054213) (lf 55531042054213)) (node (lf 531485236082262086) (lf 828755800930730020) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 112710479126669) (lf 1116992771199516683) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 9150566944242804670516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033081294923) (lf 134702523777060) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833839) (lf 891817185730150462) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 116554675683335) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 7379562422871689527354) (lf 3691421747) (lf 3691421747)) (node (lf 16040845519) (lf 7453205256490795139080) (lf 16040845519) (lf 16040845519)) (lf 17248936159)) (node (node (lf 2147721242) (lf 8412535038512355262492) (lf 2147721242) (lf 2147721242)) (node (lf 102816351084699) (lf 954873078608461896) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 7453205264187376533526) (lf 1794139) (lf 1794139)) (lf 3244331))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 7379517383576880857140) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 1103469878763061256) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999689) (lf 828755801064947750) (lf 16711999689) (lf 16711999689))) (node (node (lf 385055) (lf 1116994970222804999) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 7379535399074901999670) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 1103503965637296166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8855513644349823500462)) (node (node (lf 14295474309) (lf 1035947770391609434) (lf 14295474309) (lf 14295474309)) (node (lf 6863008549520194945170) (lf 8855392020763685584954) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 7305793433487435923464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195139)) (node (node (lf 6375596059) (lf 8855392004271011168284) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405471) (lf 1117002666804510792) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 6272631660065350516762) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975))) (node (node (node (lf 1630343) (lf 98965375418420) (lf 1630343) (lf 1630343)) (node (lf 1515687) (lf 9150422829054728552500) (lf 1515687) (lf 1515687)) (node (lf 12027736546106338197510) (lf 1103473177566429196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320978986) (lf 7674755353052736733222) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695903) (lf 1116998268757737483) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 8855337975369133785142) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871749) (lf 134703463465030) (lf 130305886871749) (lf 130305886871749)) (lf 974947)) (node (node (lf 1237129) (lf 1053967664244621323) (lf 1237129) (lf 1237129)) (node (lf 105015642742935) (lf 7527172407557188288576) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 6493947545257412608012) (lf 1745107) (lf 1745107)) (lf 3326221)) (node (node (lf 53330676293663) (lf 8043591158634331406380) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362584096) (lf 1117004865827766348) (lf 4362584096) (lf 4362584096)) (node (lf 53332622901328) (lf 792718202718519322) (lf 53332622901328) (lf 53332622901328)) (lf 3162463)))) (node (node (node (node (lf 155659) (lf 981870490002604060) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 9150666041026793046100) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 909828290536620064) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 954863185889493046) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 8043735278220454035508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 1103473178908606496) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175177933) (lf 936856486981271620) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 954875280248963148) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 1026920777310273590) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 1103503968053215306) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 120407060603027) (lf 7379508363183486566428) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 9150620994035402981440) (lf 16711688377) (lf 16711688377)) (node (lf 14966907031) (lf 792710506137124876) (lf 14966907031) (lf 14966907031)) (lf 3277089))) (node (node (node (lf 1335435) (lf 918828887084204043) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 8486484153190006341676) (lf 11611185315) (lf 11611185315)) (node (lf 97926090784102505085681668) (lf 1117018059967332448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 7010555471708161441828) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552835717) (lf 900822189384204346) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 1080962874132398132) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1103496268921569316) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090855) (lf 7674737355146901635140) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1482899) (lf 1026937272333533268) (lf 1482899) (lf 1482899)) (node (lf 3959873587) (lf 7822320309438543102010) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 828753600028393480) (lf 62127843434569) (lf 62127843434569)) (lf 17181819102)) (node (node (lf 10805813403) (lf 8633913981795782049820) (lf 10805813403) (lf 10805813403)) (node (lf 102816283967642) (lf 8855392028460266979400) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154083866) (lf 828755799991205910) (lf 51683154083866) (lf 51683154083866)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 837768496066019380) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 819754094670823476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 1103478674856214536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175112393) (lf 7453277330577507614758) (lf 16175112393) (lf 16175112393))) (node (node (lf 1187979) (lf 900825487650652224) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 8043645207327418089526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8634058124478159274122) (lf 1103489672254357546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584202800)) (node (node (lf 1237015) (lf 1117012563684425818) (lf 1237015) (lf 1237015)) (node (lf 3557179428) (lf 1026922976333529146) (lf 3557179428) (lf 3557179428)) (node (lf 132505178579145) (lf 7674737322161552801800) (lf 132505178579145) (lf 132505178579145)) (lf 3350935)) (node (node (lf 10805829787) (lf 1116978477548699676) (lf 10805829787) (lf 10805829787)) (node (lf 12953575607) (lf 9150611991234194735176) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 738675007189975066) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162443))) (node (node (node (lf 9740205138888510980100) (lf 1035926877187244043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450149) (lf 9150449850652492824628) (lf 1450149) (lf 1450149)) (node (lf 15503794375) (lf 1103486371706159116) (lf 15503794375) (lf 15503794375)) (node (lf 131407546245291) (lf 7453277332776530870314) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1140957193) (lf 954873081225707592) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 8412634131997808754742) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 134705074077790) (lf 130306155323533) (lf 130306155323533)) (lf 811059)) (node (node (lf 1515681) (lf 1117018061242564708) (lf 1515681) (lf 1515681)) (node (lf 855785096552431766) (lf 8412616123096857378880) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794259) (lf 7674539165976971395084) (lf 1794259) (lf 1794259)) (lf 3260687)) (node (node (lf 10625612834976808796176) (lf 9150395803058917769260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 9150639015030982262860) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 101165405241370) (lf 1859683) (lf 1859683)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 1053928083772227612) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 900814489917128748) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1080983764853325914) (lf 15235375299) (lf 15235375299)) (node (lf 55531914428452) (lf 7453340377673756033056) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 42334217674757) (lf 100064887046198) (lf 42334217674757) (lf 42334217674757)) (node (lf 102816082665643) (lf 8634031088580233429044) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 1103489671583268896) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906480301) (lf 936859785516154954) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252833928) (lf 1026932874555457612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 1116992771199860790) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448519) (lf 6051162634893771505672) (lf 14027448519) (lf 14027448519)) (lf 8121139288)) (node (node (lf 120409073868947) (lf 8412526031313100505116) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 8043699260418551283784) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899789974) (lf 909828289194442764) (lf 14899789974) (lf 14899789974)) (lf 3162407))) (node (node (node (lf 1597603) (lf 981879286095626284) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1035922479141093420) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 8855473108646722584676) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 7453340379872779288612) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046280383705464964) (lf 981886979388424203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 8855464075059188760628) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 1103478676869480486) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 936857580050448454) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295670931) (lf 1053958868151468043) (lf 14295670931) (lf 14295670931)) (node (lf 12550840499) (lf 8486403096093294919738) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 7453277314084833198088) (lf 62128917192781) (lf 62128917192781)) (lf 2105593)) (node (node (lf 87971467575436) (lf 7822320292945868685340) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244511) (lf 8486484168583169130568) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 7453340372176197894166) (lf 122610245066955) (lf 122610245066955)) (lf 3211583))) (node (node (node (lf 13221798021) (lf 918833289358835764) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 8855256909476329340980) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167501956) (lf 1103490769484300296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712081609) (lf 909828290939273254) (lf 16712081609) (lf 16712081609))) (node (node (lf 1695889) (lf 954868683447631936) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 9150449851752004452406) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 134702523875376) (lf 42336231399437) (lf 42336231399437)) (lf 16175194321)) (node (node (lf 10256632915856606773254) (lf 126452897726560) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 1116994970223116346) (lf 1499191) (lf 1499191)) (node (lf 1080978823360118984) (lf 8191264170624869285896) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3260681)) (node (node (lf 10671579287) (lf 8855473069064303984668) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 9150639012831959007304) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 828755800259641370) (lf 14967070879) (lf 14967070879)) (lf 3244369))) (node (node (node (lf 1187977) (lf 1116991671687872519) (lf 1187977) (lf 1187977)) (node (lf 12416589961) (lf 900818887963639860) (lf 12416589961) (lf 12416589961)) (node (lf 8486430125394151096454) (lf 134699570364428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 101166478983210) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 109960223260744) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 9150503894947532996662) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 1103492972131467326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007251)) (node (node (lf 32437673631771) (lf 1117019159478976523) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 954868680561950784) (lf 12416639157) (lf 12416639157)) (node (lf 14698569875) (lf 828752500785184780) (lf 14698569875) (lf 14698569875)) (lf 3211543)) (node (node (lf 10805829789) (lf 819749696624312364) (lf 10805829789) (lf 10805829789)) (node (lf 1153027620231119024) (lf 9150566961834990714964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181492323) (lf 7453376403172240179226) (lf 7181492323) (lf 7181492323)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 9150485875051465343020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 9150612001129799385178) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369543845) (lf 8191264183819008819232) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 1035927976698888203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 8412697181293080428596) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 1103503965234642976) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929871) (lf 114361558040656) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269907) (lf 1080976068271767563) (lf 1269907) (lf 1269907)) (node (lf 16174817457) (lf 9150611981338590085174) (lf 16174817457) (lf 16174817457)) (node (lf 14966972619) (lf 7453160220494521352200) (lf 14966972619) (lf 14966972619)) (lf 2105589)) (node (node (lf 8043618172539877081226) (lf 9150395794262824747036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 32438948806682) (lf 8633995070778330677320) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426865737) (lf 7453340366678639755276) (lf 66526426865737) (lf 66526426865737)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 1053936877918584843) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 8855473077860397006892) (lf 12148056197) (lf 12148056197)) (node (lf 125907840344261) (lf 9150639029324633423974) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023753) (lf 7674755351953225105444) (lf 15504023753) (lf 15504023753))) (node (node (lf 385041) (lf 1026922978950807610) (lf 385041) (lf 385041)) (node (lf 26391299260428) (lf 9150620987438333214772) (lf 26391299260428) (lf 26391299260428)) (node (lf 129207314784459) (lf 1103490771497566246) (lf 129207314784459) (lf 129207314784459)) (lf 16040943823)) (node (node (lf 1482885) (lf 1117009265149542484) (lf 1482885) (lf 1482885)) (node (lf 12282388643) (lf 9150503897146556252218) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192721) (lf 936849886690279432) (lf 62128917192721) (lf 62128917192721)) (lf 17249018049)) (node (node (lf 4228128799) (lf 9150485866255372320796) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935505438) (lf 1026930672914923592) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060489244874) (lf 936831191771381782) (lf 122060489244874) (lf 122060489244874)) (lf 3195205))) (node (node (node (lf 581639) (lf 981883680853491723) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 837768493180338228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027628456416746422278) (lf 1103503963624030216) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117024664420122824) (lf 1071957877524906022) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1302663) (lf 105562445185088) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 900819987475267638) (lf 4228243495) (lf 4228243495)) (node (lf 42336164282380) (lf 1103496269726875696) (lf 42336164282380) (lf 42336164282380)) (lf 17248952529)) (node (node (lf 1302679) (lf 128652189450336) (lf 1302679) (lf 1302679)) (node (lf 531458844581576726) (lf 8855473085556978401338) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1080978823360086160) (lf 7453160222693544607756) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3195149)) (node (node (lf 14966579351) (lf 6715425585324827770924) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 9150539935839179931724) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018385) (lf 7674611231267590848538) (lf 53332690018385) (lf 53332690018385)) (lf 3178841))) (node (node (node (lf 1138699) (lf 837769590141796363) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 8855337974269622157364) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 1103486372377247766) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 891806190613872682) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5436088337) (lf 1026930672914726923) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 8634031089679745056822) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 1103492972534120516) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 50031738740763) (lf 1117024658043895920) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515703) (lf 9150539929242110165056) (lf 1515703) (lf 1515703)) (node (lf 5906276434) (lf 828753600296828940) (lf 5906276434) (lf 5906276434)) (lf 3162395)) (node (node (lf 106113677893777) (lf 7379535393577343860780) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 1080980466318442580) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 8781559990880253329434) (lf 15369789635) (lf 15369789635)) (lf 102263909990407))))) (node (node (node (node (node (lf 155653) (lf 837755301926486044) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 7822284272944942678060) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7453277327278972731424) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 900819990360948790) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 8633995059783214399540) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120437257) (lf 1103486372645683226) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 104465953390654) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940557) (lf 1080973871060746312) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 8634058111277509328950) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302214727) (lf 134703462678598) (lf 5302214727) (lf 5302214727)) (lf 2007221)) (node (node (lf 102815008792731) (lf 8043555121041219354652) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515701) (lf 1116998268757999680) (lf 1515701) (lf 1515701)) (node (lf 14967005383) (lf 765688908372852748) (lf 14967005383) (lf 14967005383)) (lf 3178785))) (node (node (node (lf 1335431) (lf 864785690750451723) (lf 1335431) (lf 1335431)) (node (lf 10773348927599370608674) (lf 9150539918246993887276) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55531042086981) (lf 1035953265466703968) (lf 55531042086981) (lf 55531042086981)) (node (lf 531485236082262054) (lf 7010528450110397169700) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 112711552868493) (lf 1116992772475125814) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 1026919677798645812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50032947060803) (lf 1103486373316771876) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503521126143666798638) (lf 7674755366246876266558) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013756563) (lf 116557293027412) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 8633941019886220738618) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 6272631650169745866760) (lf 1712209) (lf 1712209)) (lf 17248936127)) (node (node (lf 17594132414476) (lf 8633895967397272535068) (lf 17594132414476) (lf 17594132414476)) (node (lf 104466155454634) (lf 8412670170690432434248) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909840411) (lf 7453223278585886048278) (lf 52232909840411) (lf 52232909840411)) (lf 3260715))) (node (node (node (lf 1122437) (lf 819754091852234763) (lf 1122437) (lf 1122437)) (node (lf 125906229436549) (lf 7527091336166825705524) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 1103472077786349576) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040039) (lf 7231889380094826070054) (lf 2040039) (lf 2040039))) (node (node (lf 647199) (lf 1116994971229945914) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 9150422830154240180278) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 1103512761730449446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1974385)) (node (node (lf 14295670941) (lf 1053962168901124186) (lf 14295670941) (lf 14295670941)) (node (lf 1482805) (lf 9150539925943575281722) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 7674728314962298044424) (lf 114912858317001) (lf 114912858317001)) (lf 3227907)) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 12953575611) (lf 8486529204579442917448) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 6493992588950267789338) (lf 1826911) (lf 1826911)) (lf 3260743))) (node (node (node (lf 1122313) (lf 1026919677798285323) (lf 1122313) (lf 1122313)) (node (lf 1368201) (lf 7379562419573154644020) (lf 1368201) (lf 1368201)) (node (lf 113812943986883) (lf 1103475376589717516) (lf 113812943986883) (lf 113812943986883)) (node (lf 60480320782378) (lf 909818390100131878) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695919) (lf 1116998270033264704) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 9150485880549023481910) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 134703731900490) (lf 112713566560397) (lf 112713566560397)) (lf 974931)) (node (node (lf 1515671) (lf 1080989262411497483) (lf 1515671) (lf 1515671)) (node (lf 855785096552530086) (lf 7822320312737077985344) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14698586323) (lf 828747003226963980) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 35736342732817) (lf 810742497369554988) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738289045536) (lf 8486529206778466173004) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332622901280) (lf 855785094605422618) (lf 53332622901280) (lf 53332622901280)) (lf 3244383)))) (node (node (node (node (lf 286731) (lf 85771235885084) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 7527172396562072010796) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1026940568519573594) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 936849888300892192) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 981884780365135883) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 954862083492184116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490512069) (lf 1103478676466827296) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 909835988728627270) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 112159514951756) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 1035927976699232310) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 134704133767248) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 120409073885339) (lf 7527082315773431414812) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 9150639008433912496192) (lf 16711688377) (lf 16711688377)) (node (lf 14899888326) (lf 855785093665898508) (lf 14899888326) (lf 14899888326)) (lf 3326241))) (node (node (node (lf 1597579) (lf 918828891312324652) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 8855419034664868462636) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 1117019159478976608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 7453277329477995986980) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 918836583665713163) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 1116991671688233012) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 134701180977188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 891820484265033796) (lf 16175194347) (lf 16175194347))) (node (node (lf 1745043) (lf 1026937269984591883) (lf 1745043) (lf 1745043)) (node (lf 3691405347) (lf 8043681238323460374586) (lf 3691405347) (lf 3691405347)) (node (lf 62128917192783) (lf 7453232278088559411208) (lf 62128917192783) (lf 62128917192783)) (lf 17181819070)) (node (node (lf 88521223397517) (lf 9150422815860589019164) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 9150539933640156676168) (lf 1564735) (lf 1564735)) (node (lf 51683154018330) (lf 7453250300183650320406) (lf 51683154018330) (lf 51683154018330)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 864790088797028363) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 8412535051706494795828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 134702523547656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974501) (lf 855785095410728998) (lf 1974501) (lf 1974501))) (node (node (lf 1187975) (lf 918839882200645643) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 864791190456238134) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1103490771766001706) (lf 1679437) (lf 1679437)) (lf 62129789599792)) (node (node (lf 10256632915856606773254) (lf 125353386082400) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434212) (lf 1035930175722487866) (lf 434212) (lf 434212)) (node (lf 114912724066449) (lf 891787498916200456) (lf 114912724066449) (lf 114912724066449)) (lf 3178761)) (node (node (lf 10805829783) (lf 8486529180390187106332) (lf 10805829783) (lf 10805829783)) (node (lf 12953575599) (lf 8634112164368642523208) (lf 12953575599) (lf 12953575599)) (node (lf 1576312652513787934) (lf 6272640667264605274138) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3195211))) (node (node (node (lf 1188989884648439812) (lf 1053941277911760948) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416491657) (lf 7527172400960118521908) (lf 12416491657) (lf 12416491657)) (node (lf 13893165251) (lf 1103489670241091596) (lf 13893165251) (lf 13893165251)) (node (lf 130307900137643) (lf 792726998811541546) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731789) (lf 954873077803057163) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 8486421108292781178934) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 134706147819630) (lf 130305886822541) (lf 130305886822541)) (lf 679987)) (node (node (lf 12416458889) (lf 1053968763756265483) (lf 12416458889) (lf 12416458889)) (node (lf 855784546461073558) (lf 8486403099391829803072) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728707) (lf 693631314334793740) (lf 1728707) (lf 1728707)) (lf 3293455)) (node (node (lf 10625756950164884652048) (lf 7379517379178834346028) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197744801) (lf 9150666036628746534988) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 7453340374375221149722) (lf 6913040483) (lf 6913040483)) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 1053928084040663068) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 8412616112101741101100) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1117012562409160794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778552356) (lf 7453376406470775062560) (lf 6778552356) (lf 6778552356))) (node (node (lf 42334217805837) (lf 1026920779659116598) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 8855392017465150701620) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512009) (lf 1103490771094913056) (lf 13490512009) (lf 13490512009)) (node (lf 8855504637150434525356) (lf 111063023157322) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 1035940071326973963) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 8486529194683838267446) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966989007) (lf 6272523563778688778248) (lf 14966989007) (lf 14966989007)) (lf 991320)) (node (node (lf 6862900449933387776138) (lf 8486313007608072929308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32439015923739) (lf 918844281589432392) (lf 32439015923739) (lf 32439015923739)) (node (lf 122059885166742) (lf 936849886958714892) (lf 122059885166742) (lf 122059885166742)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 94564442800139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1053936877919010860) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311491) (lf 9150621013826612281444) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7453367401470543560740) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 981886982677020730) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26391299309604) (lf 9150611980239078457396) (lf 26391299309604) (lf 26391299309604)) (node (lf 129206509478091) (lf 134702523793446) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194287) (lf 8781587038866296668234) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286277) (lf 1053958870366240852) (lf 1286277) (lf 1286277)) (node (lf 12148170915) (lf 8633977048683239768122) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 882806691161735176) (lf 62127843418129) (lf 62127843418129)) (lf 2105585)) (node (node (lf 1302559) (lf 900805693824106524) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 8634058121173113978952) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 7453367393773962166294) (lf 122610245066907) (lf 122610245066907)) (lf 3309887))) (node (node (node (lf 73735) (lf 954862082686615559) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 9150404814656219037748) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 1103492968507588616) (lf 1630279) (lf 1630279)) (node (lf 2040049) (lf 936849888703545382) (lf 2040049) (lf 2040049))) (node (node (lf 1302667) (lf 981890281211904064) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 7527172402059630149686) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 1103486374122078256) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363505)) (node (node (lf 12282159251) (lf 126450683084811) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 8486529196882861523002) (lf 30239992635415) (lf 30239992635415)) (node (lf 941365585509941392) (lf 8781559980984648679432) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 12819095707) (lf 9150620974244193681436) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 9150666034429723279432) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 7231889373497756303386) (lf 14967070927) (lf 14967070927)) (lf 3260753))) (node (node (node (lf 13490069641) (lf 1116991672695062580) (lf 13490069641) (lf 13490069641)) (node (lf 1515697) (lf 8412616116499787612212) (lf 1515697) (lf 1515697)) (node (lf 1646665) (lf 1103469879702585366) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 7453340383171314171946) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 109957605818379) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 954863183003811894) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062963875027697804) (lf 134702925807678) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007219)) (node (node (lf 50029859676187) (lf 1117019160754192486) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526455) (lf 8486457142587358347328) (lf 12953526455) (lf 12953526455)) (node (lf 1744981) (lf 7010501415318493364236) (lf 1744981) (lf 1744981)) (lf 3227927)) (node (node (lf 12953329823) (lf 8412535047308448284716) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231119008) (lf 1026937269984690260) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181459523) (lf 891797394520850458) (lf 7181459523) (lf 7181459523)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 819749699241558060) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 8855473103149164445786) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 8781559994178788212768) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 1053942377691824182) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167055019) (lf 8486484157588052852788) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399305) (lf 1103473179177041956) (lf 14027399305) (lf 14027399305)) (node (lf 62129856929839) (lf 999913478834339920) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1466515) (lf 1117004866834595916) (lf 1466515) (lf 1466515)) (node (lf 132504104607889) (lf 9150620988537844842550) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (lf 2105581)) (node (node (lf 1286173) (lf 7379517370382741323804) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 8855355999663247949896) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 7453367388276404027404) (lf 66526963769417) (lf 66526963769417)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 1080958476085461003) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 9150620983040286703660) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 9150666050922397696102) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 909817290588504100) (lf 1892581) (lf 1892581))) (node (node (lf 253963) (lf 1035930175722176523) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 8855491096656953032756) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509461699) (lf 1103492970520854566) (lf 129206509461699) (lf 129206509461699)) (lf 16040943791)) (node (node (lf 1745029) (lf 119856096346202) (lf 1745029) (lf 1745029)) (node (lf 12282388627) (lf 954865382027067450) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 101164197281800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17248952513)) (node (node (lf 6375612447) (lf 9150503880653881835548) (lf 6375612447) (lf 6375612447)) (node (lf 11732412989545260630046) (lf 1035937872303882312) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489244826) (lf 828750302701420570) (lf 122060489244826) (lf 122060489244826)) (lf 3227973))) (node (node (node (lf 1122439) (lf 981883684142137396) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 8412553066105004310580) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 1103512759717183496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 7453340380972290916390) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 1026926274868150283) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8412616117599299239990) (lf 7449468967) (lf 7449468967)) (node (lf 43985633050636) (lf 134701986283568) (lf 43985633050636) (lf 43985633050636)) (lf 16174948529)) (node (node (lf 1499287) (lf 136348502524000) (lf 1499287) (lf 1499287)) (node (lf 531454995955236886) (lf 9150620990736868098106) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1080978823225868432) (lf 6051225687487578062860) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3244301)) (node (node (lf 14966841503) (lf 6862999537914772619308) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 981896875395989580) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 765696604954247194) (lf 53332690018337) (lf 53332690018337)) (lf 3227993))) (node (node (node (lf 106507) (lf 837769595577647158) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 9150485879449511854132) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1103489670912180246) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062978719843958954) (lf 909828291610361904) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436219409) (lf 1026930675532202056) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 8855392018564662329398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 1103496271069052996) (lf 5436465227) (lf 5436465227)) (lf 134155586912434)) (node (node (lf 50031738707987) (lf 1117024657037197323) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 981890278326222912) (lf 16711622839) (lf 16711622839)) (node (lf 5704925252) (lf 7453232280287582666764) (lf 5704925252) (lf 5704925252)) (lf 3195163)) (node (node (lf 12953329809) (lf 8043618180232095678508) (lf 12953329809) (lf 12953329809)) (node (lf 4765294659) (lf 1117009263874277460) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7453223284083444187168) (lf 15369789603) (lf 15369789603)) (lf 136348770959367))))) (node (node (node (node (node (lf 286725) (lf 864776899690758172) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 8043645201829859950636) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 9150621005030519259220) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 855785095008075808) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 918834388870463542) (lf 1269899) (lf 1269899)) (node (lf 58827831861283) (lf 8855355988668131672116) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933166948361) (lf 134700509888538) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 891820490707484740) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 1117002667811340360) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 8855419040162426601526) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989323) (lf 1103496271471706186) (lf 6375989323) (lf 6375989323)) (lf 8121147495)) (node (node (lf 120407194837147) (lf 9150359765465805717532) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 8486529200181396406336) (lf 16711622837) (lf 16711622837)) (node (lf 14967005335) (lf 7010555458514021908492) (lf 14967005335) (lf 14967005335)) (lf 3211553))) (node (node (node (lf 1597575) (lf 900814488306286603) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 981879283209945132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128261) (lf 1053967664244621408) (lf 46734412128261) (lf 46734412128261)) (node (lf 495452590436827174) (lf 7453250307880231714852) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 95118293049477) (lf 864793387331960843) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1035926877187604532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 1103489671851704356) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143398363182) (lf 909831584239665214) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 116554675683339) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 9150449853951027707962) (lf 3557187619) (lf 3557187619)) (node (lf 53331750412365) (lf 6493992579054663139336) (lf 53331750412365) (lf 53331750412365)) (lf 17248805055)) (node (node (lf 1946370060) (lf 9150404801462079504412) (lf 1946370060) (lf 1946370060)) (node (lf 104466155454618) (lf 8486457146985404858440) (lf 104466155454618) (lf 104466155454618)) (node (lf 50033349713947) (lf 828753600967917590) (lf 50033349713947) (lf 50033349713947)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 819754097556504628) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 7822239241346715402292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 1103473177297993736) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892553) (lf 7453250308979743342630) (lf 1892553) (lf 1892553))) (node (node (lf 647215) (lf 1116994970222805003) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 7527136373262611120182) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634058124478226456714) (lf 1103478677137915946) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129856716849)) (node (node (lf 14295670917) (lf 1117012563415990362) (lf 14295670917) (lf 14295670917)) (node (lf 3557179428) (lf 8634058113476532584506) (lf 3557179428) (lf 3557179428)) (node (lf 132505178595533) (lf 882780299661443080) (lf 132505178595533) (lf 132505178595533)) (lf 3252619)) (node (node (lf 6375596055) (lf 9150566931048665137180) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 8634103157169387765832) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034767) (lf 828752501724708890) (lf 53332690034767) (lf 53332690034767)) (lf 3293511))) (node (node (node (lf 1188959098322862084) (lf 1026919680415924276) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589989) (lf 864790090944610356) (lf 12416589989) (lf 12416589989)) (node (lf 13490512067) (lf 1103478675124649996) (lf 13490512067) (lf 13490512067)) (node (lf 58830449360938) (lf 936839987864404006) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7600842271574581133446) (lf 918844284206678088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 7822338321638029361206) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 134704134553680) (lf 130306155323589) (lf 130306155323589)) (lf 974899)) (node (node (lf 10805764233) (lf 1080989264223535204) (lf 10805764233) (lf 10805764233)) (node (lf 855785096552530070) (lf 8043681241621995257920) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14295916739) (lf 7010456379322219577356) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 53330676293661) (lf 8486313016404165951532) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362469408) (lf 9150611993433217990732) (lf 4362469408) (lf 4362469408)) (node (lf 53332622835744) (lf 909828290133966874) (lf 53332622835744) (lf 53332622835744)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 1026906486007955484) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 1035947767908532314) (lf 15235342531) (lf 15235342531)) (node (lf 6778798148) (lf 101165807894560) (lf 6778798148) (lf 6778798148))) (node (node (lf 24740957921293) (lf 981884783653765174) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532267569981440010) (lf 8412670159695316156468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 110514274869385) (lf 134702523744288) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 936857586492899398) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 1026932874287022156) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 1053942375477149750) (lf 11879686289) (lf 11879686289)) (node (lf 7449862223) (lf 134705073340504) (lf 7449862223) (lf 7449862223)) (lf 8121139288)) (node (node (lf 120407194820755) (lf 7822230220953321111580) (lf 120407194820755) (lf 120407194820755)) (node (lf 2039993) (lf 9150666030031676768320) (lf 2039993) (lf 2039993)) (node (lf 14899888278) (lf 882806691430170636) (lf 14899888278) (lf 14899888278)) (lf 3195173))) (node (node (node (lf 1335443) (lf 954857684640038923) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 9150566939844758159404) (lf 15369281699) (lf 15369281699)) (node (lf 112713432342723) (lf 1117021358502264928) (lf 112713432342723) (lf 112713432342723)) (node (lf 15503777959) (lf 792723700276658212) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 918836587893719098) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8486529193584326639668) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 1103503965503078436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090831) (lf 936856480538820676) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147990675) (lf 1026937272601968724) (lf 12147990675) (lf 12147990675)) (node (lf 3691405331) (lf 900822186498523194) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 6494019600652427411464) (lf 53331750395977) (lf 53331750395977)) (lf 17181687998)) (node (node (lf 10537361549) (lf 9150449837458353291292) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244535) (lf 981894676372734024) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033282596890) (lf 7453277321781414592534) (lf 50033282596890) (lf 50033282596890)) (lf 3260721))) (node (node (node (lf 1351813) (lf 864790093830291508) (lf 1351813) (lf 1351813)) (node (lf 10847144912193109417990) (lf 8486322028001467220020) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670170696942895236) (lf 1103486371437723656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040037) (lf 882806693175001126) (lf 2040037) (lf 2040037))) (node (node (lf 1302673) (lf 954868683179196480) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 8412580088802280210486) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 1103492970789290026) (lf 44535388921925) (lf 44535388921925)) (lf 7583957040)) (node (node (lf 1252017190627065862) (lf 125351037239307) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12148170917) (lf 1053944574500405306) (lf 12148170917) (lf 12148170917)) (node (lf 132505178579089) (lf 7674755336560062316552) (lf 132505178579089) (lf 132505178579089)) (lf 3211529)) (node (node (lf 12819112095) (lf 8855464061865049227292) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 8855473093253559795784) (lf 12953575583) (lf 12953575583)) (node (lf 14967070927) (lf 828753601236353050) (lf 14967070927) (lf 14967070927)) (lf 3178833))) (node (node (node (lf 1188989885118226438) (lf 1053941275965161483) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1515685) (lf 7822320306140008218676) (lf 1515685) (lf 1515685)) (node (lf 15503777987) (lf 1103490769752735756) (lf 15503777987) (lf 15503777987)) (node (lf 131407411962059) (lf 909828291207708714) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 954873081494143048) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 8633995060882726027318) (lf 16040583343) (lf 16040583343)) (node (lf 1062963875027697860) (lf 1103489673596534846) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 64877763379250)) (node (node (lf 101165808402568) (lf 1080990361923141643) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115288719541) (lf 9150485886046581620800) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728659) (lf 828750301761896460) (lf 1728659) (lf 1728659)) (lf 3326223)) (node (node (lf 87046201075363972919820304) (lf 7527091331768779194412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197630113) (lf 981901273442500692) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 7674701303260138422298) (lf 7181475939) (lf 7181475939)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548142599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8486403088396713525292) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 8486529214475047567450) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 891800693055733792) (lf 15369789637) (lf 15369789637))) (node (node (lf 80999653353768227677749252) (lf 1026920777309929483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 9150539922645040398388) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399365) (lf 1103492970118201376) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 999910180299456586) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1053954470104891403) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 8634103147273783115830) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730831) (lf 6493884492663606050824) (lf 16040730831) (lf 16040730831)) (lf 17249018041)) (node (node (lf 8043492070650799079562) (lf 8633886960198017777692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34088820293674) (lf 8412634141893413404744) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287332425) (lf 101164465717260) (lf 53332287332425) (lf 53332287332425)) (lf 3227943))) (node (node (node (lf 872488965) (lf 94567328907308) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 1116987273641721900) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182403) (lf 9150639028225121796196) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 7453376408669798318116) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980775231620) (lf 102263910301754) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299309580) (lf 8634112153373526245428) (lf 26391299309580) (lf 26391299309580)) (node (lf 120410282221763) (lf 1103486373450989606) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943847) (lf 1071971067906162768) (lf 16040943847) (lf 16040943847))) (node (node (lf 1482909) (lf 1117009264881107028) (lf 1482909) (lf 1482909)) (node (lf 12148170899) (lf 8855337977568157040698) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 891813890416492552) (lf 62128917192777) (lf 62128917192777)) (lf 2105537)) (node (node (lf 2214846491) (lf 8412616103305648078876) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 8855419050058031251528) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 891795195497594902) (lf 122610245001371) (lf 122610245001371)) (lf 3350935))) (node (node (node (lf 188423) (lf 954862086109429812) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 7379535397975390371892) (lf 15503646887) (lf 15503646887)) (node (lf 43435608825923) (lf 1103496267042521096) (lf 43435608825923) (lf 43435608825923)) (node (lf 1974473) (lf 101166210547750) (lf 1974473) (lf 1974473))) (node (node (lf 1433739) (lf 105559559241735) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 7822320307239519846454) (lf 3154468903) (lf 3154468903)) (node (lf 43985633099844) (lf 1103489672657010736) (lf 43985633099844) (lf 43985633099844)) (lf 132507191877809)) (node (node (lf 1237139) (lf 128651921014880) (lf 1237139) (lf 1237139)) (node (lf 34638307581975) (lf 8855464078357723643962) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855378520966094717072) (lf 936823495189987336) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3326217)) (node (node (lf 14966579355) (lf 9150638988642703196188) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 954875277631717452) (lf 12819292335) (lf 12819292335)) (node (lf 1827023) (lf 7305676349792728727578) (lf 1827023) (lf 1827023)) (lf 3293521))) (node (node (node (lf 13490069641) (lf 1116991671687872523) (lf 13490069641) (lf 13490069641)) (node (lf 1450121) (lf 8486403092794760036404) (lf 1450121) (lf 1450121)) (node (lf 44535120453701) (lf 1103478675795738646) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690250) (lf 7305793452179133595690) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957257) (lf 1026930672914726919) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446957) (lf 8412670160794827784246) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062962225558880396) (lf 1103512763341062206) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1859795)) (node (node (lf 32437539397651) (lf 1080992560946429963) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953526455) (lf 8634031095177303195712) (lf 12953526455) (lf 12953526455)) (node (lf 48933972369477) (lf 7453223273088327909388) (lf 48933972369477) (lf 48933972369477)) (lf 3277079)) (node (node (lf 10805813393) (lf 8486322023603420708908) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231053472) (lf 1035944469373648980) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504023779) (lf 7674755346455666966554) (lf 15504023779) (lf 15504023779)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 819749693805658123) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 954857685445673004) (lf 55528357404707) (lf 55528357404707)) (node (lf 46734412161093) (lf 9150621008329054142554) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 828753601907441700) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 1080963973643681803) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167022243) (lf 8634058110177997701172) (lf 129205167022243) (lf 129205167022243)) (node (lf 936859236700815496) (lf 1103475378200330276) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856897103) (lf 7453367415764194721854) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1728659) (lf 1117004867103031372) (lf 1728659) (lf 1728659)) (node (lf 8855301943827497320592) (lf 9150639002936354357302) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966972615) (lf 828750301493461000) (lf 14966972615) (lf 14966972615)) (lf 2007277)) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 9150503904843137646664) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549291054346960968) (lf 7453376395475658784780) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 1116987274648551468) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 9150638997438796218412) (lf 15369281669) (lf 15369281669)) (node (lf 125908377215173) (lf 1103458883646619656) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175128777) (lf 8191264186018032074788) (lf 16175128777) (lf 16175128777))) (node (node (lf 385035) (lf 1053944576715079738) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 9150639001836842729524) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 1103496269055787046) (lf 129207314800843) (lf 129207314800843)) (lf 16040911055)) (node (node (lf 1745077) (lf 1026940571136852058) (lf 1745077) (lf 1745077)) (node (lf 12550824099) (lf 8412670162993851039802) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 1071957875511640072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162371)) (node (node (lf 2080595991) (lf 8486457122796149047324) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405495) (lf 1053952271081799752) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060489179290) (lf 7453205266386399789082) (lf 122060489179290) (lf 122060489179290)) (lf 3162439))) (node (node (node (lf 1237127) (lf 98965106982964) (lf 1237127) (lf 1237127)) (node (lf 1368229) (lf 8486340042399976734772) (lf 1368229) (lf 1368229)) (node (lf 12027736542807803314182) (lf 1103469879031496716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076604459) (lf 7453367402570055188518) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 1035933474257109003) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 8486403093894271664182) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 134702926594110) (lf 114912724082885) (lf 114912724082885)) (lf 141303419117745)) (node (node (lf 12282159251) (lf 136348770959456) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 9150639005135377612858) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 6125012663782550487052) (lf 1728595) (lf 1728595)) (lf 3260685)) (node (node (lf 1318945) (lf 7379508371979579588652) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 9150566957436944203852) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 7453277323980437848090) (lf 53332689952801) (lf 53332689952801)) (lf 3277145))) (node (node (node (lf 221195) (lf 864791188308672523) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 7822338320538517733428) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 1103492969447112726) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 7453340386469849055280) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731940489) (lf 1035937874518523976) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 9150539923744552026166) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 134703328460868) (lf 5436465223) (lf 5436465223)) (lf 2040053)) (node (node (lf 85231410240267290920763402) (lf 1117024658312331376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 8412697187890150195264) (lf 12953526453) (lf 12953526453)) (node (lf 5906276420) (lf 828755799320117260) (lf 5906276420) (lf 5906276420)) (lf 3244315)) (node (node (lf 864779649745649808) (lf 837764095133827116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 828753601639006240) (lf 15772475619) (lf 15772475619)) (lf 774704907143184412))))))
set_option maxRecDepth 524288 in
private def p31657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38cc02580af020a3a940a78ea70ee212243fb8fc4877b3f5c28085df0eca1fdc3c287cf03e20bdc2a0428d851a392c7238d2d1ba236a41c981c1022e0ef47f1877501020b4c147820504de38821dec117038201541c982d302a61de43da83bc851b01ac16d828d1fc60d5c6d08daf1b5a01fc0e0839304120a3c3d087f90f6605ac6d183bb87be0eea146c2db00b2106468e8ddf1bb236840408209038a3e7479a8dbf0f2e1fd43d18f5d05560a2a035c06b08ae1e9c7258e471a5a37446d48d7d05a602041c981c1022e0abc3ba828c8f4f0d5c7f28da088af01ac7b7806b00fe070420c8e4b1c8e34b46d48d7d05a60e4c02a8117055e115c1464419838201fc02c82db083239ac6d783930412045c3a3c28f08af1d1c3d1441985b6016403f84190726082414787a30fea1e5c79a441985b607047f38dac80d7397473f8ded1cea35046d98d9b00b20b4403f820901ea06fc08b8037055e0a2c7b487a30f421e9c30f87f50ff21fa43a287510ece1eac3b0801700d6032417f809b0832115c7f5c52b1d3e3a842498ea49edf37446ef8d691bb2016416d807d055e3dba7f4c781051d3f9e69880f51e7d3e3634382c68f033e343c04fe580fe016416d83571b5e346c6d68d5b01ea0e4c1048037051e1e8c3fa875100cd1ed63f487b49fc7394c1ab8db09fc3152c277477b8fee1dea7efc07d01de0acc01e80969fbb046c01a4fdb839a039a7ecc46b0b21093602c824c9faf03f428080c88ed71dac0644fd58222144c0734fd382223f4628a80e69ebf3d7c04d4fcf8406092a7e6c30901cd3f2e363853e9f931efc3a64fc786f60d927e2c74d00dd3f0e16b8f348f831f043e6c7f90f993f0604482df01cd131e04584c6862f0c5c07344cb8116132a7dfc4850a793ef60378fbb9eea07c27dcc3571e7d3ede01b809a9f6b3dcc3d14fb38f9e14fa7d8c54f01cd1dbe3b780c88eeb1e8c3fa87751f593ebe06487650fee1d340354fad80aa053a7c9c5df1f253eae7b987d29f530e543774fa78eca032279bcf3704991e6e3cd87e90ef2054a7cfc0551f3d3d067a087a29f4b3dcc3d64fa381e63e8602a806e9f3f00e40334f9d81e60b4479f4f9b80aa3cba7ccc3df06013d9e2ef85429e7f01547b387e90f36092c00880071e7d3d9e02a87550ef23d9a7a3c0c91e8e07c23bfcf610efd3d2e00b80c91e961d0a7cbc7e90f4d3d3e0448f4e8f7b1fd43de47c98f6e1f227afcf5f01913e563b380c89db3032476c853c9f2703242a18ed99db21d927c8cf7503d53e3e7b9875c829b045c0a6428981020a223c4cf610f113e363f787a49f171e9c3f487609ee3021408182bf1ee11d263a487d88edb1db40644f89864a0d2277ac26f05951e7e3cf8ef505f93dbe1048f6f1e693e1e1ba83f29f0b09741b24f5d82023d727c1c32507313e062b086ee9eff145c073474b81fe1d2a796c0cf01aa3cb27bec325068d3dee3fb879e9ef307740734f778fea1e5a7bac7891ee71fd43a847478e8e1dd40a94f638f423d8c17f475b8ff21d6a798cf3105fd3dc602580ae9ed3020402c82091ed23dbe14587951edb1fe43d04f6b80b23da27afc7650fee1d623c9c0ef05660bfa3a5c085008602ba3a4c0c90e961dba3a0c7930f361d043a4874d0f8e3d7a3b4c76901913d7e7af806a8f871fd43e14f69841209327b3c067000a05327b2c75b1ec71fe43d54f618fea1dd23d8c7490f613d7e004845c9ebb02140d88f2c9eb71fdc3b84f4580ae3d127acc057007203cc797c06701923cbc3a64f578fde1e027aac7bf0f093cf679e87929ea706fc0a64f518fee1e4a3bec7f90ef93d3e10582a88f7f1fdc3df4f4d81921da43a387c308b53d2e3fc87669e931e140f64f479e5e1e120ccc08703313d1608b8f4381921da47a0c7470eea053a3bbc7770fde1e6279fc14d00ce1dc479ec7f70e993cee3a4879a9e7317bc3304f378f3603243a4876c8337021c0cd4f358412092a0cdc12103353cce17e8f3181921ea4797c7f70ec93cb602480ae9e5714942774f29810e066a793c7350d621cb2792c7030872160a38cc7030e31085610982150df93c8e29b85e29e4301cc0b74f1f82ba0da278ec0a309f13c6e20b84f89e331c1c3874f1782f2068a78ac2f107c13c4e37f873b06f21c62788c20f00693c3e2b085aa9e1b079c1f14f0b8e763c2637f838b0e313c1e2a786e09e0b043c1fc4f03874e0ea419f82a286170c7418580e69e03086417482a29dff0b9c150455d85ca0a8a2a9c55301a6157277ec01d0062112a77dc3a70756022410582e705453b5e2058ed69df3022c28c840b09953bde382837f06a13bd63fb87a89de71cdc3904ef18012001400084ff08fa116c0a78eef8f8a3bb63f787769dd711cc31586fc9dd30ccc1a84ee781b2037c01a420f841a083c37e4ee58a46039a771c6f70b1d1f8e3fb87e29dc31bfc38c4edf8a2a156a76ec0e103fd3b6e29e87bf1db31fdc3e74ed78116146426144938a26018c245840308e5091628984930ab508ce2b6856f0df61bcc1a88245046600d276ac6f30e413b4e25385a89da308441504ecf894e1992766c6930e413b2e37d837b04ae0da2764c4a70b5d3b1e09381968e271c243894ec58ace15a401a4ec38e261b9c1a34ec185ee1b3a75fc32b075e0e5a75ec21105ca096a75dc2f705693ae6298853717c5) (ReplayFast.packedGroup 6 0xa2c7b187a31eda3dcc7ca852b1f413f96004845a8f1317740f68789029d3ece0378dd09e931fb47a44d518fda3eca6a4c02f048d1e5e20480f9036e01bc1048059059e0204035879701a2033c07f81051a9e3d7c6a885e11cca1db43f68f970f0a0a3c3b281f08f2f01ac037840902ca012407c81b704120164167808104f2346c08b8d511a92353c3cb8f429d8f1c9c390479782ca346c08b8c550092380415580b309d61c8439287270f2d380610482cf0191352604280811a9217843b687ed1f2e1e1414581ed05563b1a6a4c4fb0a0213fc2818d531a9235540ee80631c011dfe2e3814f0efe06027c8c1b70f461e947b68f611eae1e2c7ca818103da171c6a987291aaa14340a78d490b16346a7afc35306be397c68d47979aa6143c6aa440980de0824040806b075a3e4407a87971ebe10227ebc067006e364a7e7c2091ea23dec125828f06a60e441ed4f5f8f2e3e4407a806f04120b3c0b58d93055e00dc7af47978f2e3e447e78e0a9fab3bac7d04fcf9f6a09bc6fe478182fe1e0414747979f221e5c0354fc580d23cf47104fc39ee601a27dfc5211f7b100c2394797839e03d47ae81b105561e5c1ee8fb7820207fa79ac0f509123cd27dac0f5059e0ab47b34fad87b60bbc3954fa787fa11727cec7251d3110266b882af08113e660df8117029d3e467c8816902d634e27c8cf911a453d8e1678f6305153e4613c8e0a9f17100c246844e9d7b1f3c29e4e658a02140c6a987291aa9398e34287209cbf38843bb8dec9c030bbc0734da9875a0f8a696c61b089d1d961c883dd07b501be75e8e0101f201bc69687651afa0abc0cf8037012e36a43ae47658eca394a3cbc2cf01020bf43cb87ad000e36a67b980668ecb05946d4804901f21d94155845700ce3e8401d8e5f1cca398c08284e9016539962448e649edf100c227476580aa03e40db82cf01023dbc003803b0516397c3d18f6d1ee61eac7ca8fa105fe13ec23a852b0d8a398c08287649edf03e47b4c11700ce1d347ad87f69ecf081401c8f5f85163ed40334f59807a08147a9c0971f160a2a064c0c905153d067da806888130f8c3cb44078812101c37e44ed80960b0427680b29e6f070c3f64f358d8e140c29f4f018e663b8277fc0671dd71d347ad814e9dd314c426b4ed18ac21e6620f857882a71e6477681529c4f09bc7134ec7833a02ba75ec16b1ca50ef607e83bc9d4f070c7a2477180aa1dc23cbc2cf0f2d3a8603e8f5e9d3f016479b4e7f80c63baa3a0c05b0e8139d60dc8f5884db0b641364e6b81ee3efa72ec5011ecd392e1698f988ff3018c7ea47f783723eb23fac1b91f391fce03e8fb68fe30b5c7b4406780aa019a036c05500d901a602a806882ff01fc0bf424b80b2092a04dc07d01350a2e040828a830301fc0c0418380fe060a22fc05b08bd117602d845c812f01f404b44ad810612b222dc05b08b5118e02d846288c3016c230425180b20942127c059049d054e02b8152829f015c0a7415180ae0542255c083095512be04184ae813301f404c409d80fa02723f7c53309ad0a3e040828e802f1fd400b47dd8fea1f723c8c7f50f211fb63fb8fa68e7f1fdc39f47eb8fee1fb23e5c7f70f951ede3db87f28fd31edc3f547e18f6e1f823ecc7b70fb11f9e3f487f08fbf1fbc3f347bb8fde1f7a3c5c7ef0f151d0e3fc87428f1f1fe43dd47458ff21e3a00bc745002d1d0e3a180168e7f1cfc00b477581e601543ba4e2180b23f0a6f6c11700ae3d4a3dac0891e011576044855c8f67022477f4245821609123d3c10f1dbd130e04584c2816f021405b40b3810a02ca262c08b0989132604584c884b7018412d42a981120aa2150c08905410a8e04482a2854b022415247a181123b42153c089054d11ce03184728163021405840af810a02ba05ac08501691876380861c8b071c0c2c143518e0a0d423cfc0871d8d065e0438196832b021c0ca479b8e0a3ba21ddc0611d7901ae03583bb02ca3a0a3cbc79f05151e1e38586ee8ef31a3c39047759f22019a1ddc06b0776059473e43bb80d60eec0b28e6e8ee317842448fbc8ecf181401a476589d2155a1ddc06b0eca1d9c1dd81651bcd0eee104808105a607041c9828f0f421fe43d981650776382a3b3c1651ca51d960b0806a8ea309bc6e447478d260b1220cc2d301f20f7c17e426d810207041c98fe902fd01ae035826d04f23a0a136c26d1bbe392c7358daf00fe07041c9811700b20b6c10483570e8d09b6169806f083237646d681c106ae39bc08b80590f3601641368fcf1c4d106616984191b420d5c104808100b23cd43cb87f50f460a2c1568dc904da379a20cc20901020b4c1c9828f0f461fd43cb805905a63cd413c8fe2829b070402c835702990a3608b80c980ae3d02037c2791ca501ae035828d1cba39fc6f68e751a8236cc08b81bf01ea082403f82d100b2106402481bf01ea082403f82d100b206740d88e1308ae3e7c033806f019238cc01d8475020a028c74f8ea508fe3a84201861b0899115e08b81bf0e9a1fdc3b88fac819303d4037847508ae0a2c3d087f90ece1e1c3d580c903da0bfc27d85290d8a156c752445781ea019c01d8e9f00de021415580b309d23a942448ea6883310647b4828b0c3e1e8c3d087f50ff21d443b387ab00ce01bc06482ff007611647f5441981ea016404282ab055a)) (q (ReplayFast.packedGroup 6 0x1d4c3c58f511c420d4c13a8e0b05c2021408184fb1a520124057819d03d60f7418f83db03ba1cd46914d2980be07640734d2380923cb4059819d0d161c8464b8c7f1a161dfe0f681170efd34767cf827504d638c222cc2e105ae0fac0e78ff11f3e09d471881b11ee10046008845900d5346e14582b11b92099c6f3445984ea379a008c0c90fea01ac0088103021a11646cd8e13033e0b5c6998e3304ce3a0a68cc0690a4f3e3c04c44599b7e0b5c104839304e60a3a1cac7d90a8505366bb819f1bf9004606487f500d6053400881611b7d004603587f50192053416b8209010201640088273051e0e4c6cd803700ce1d343a787530fda1d6c3c584fb02c2384c0cf809903da13342938ea50dba1562139c2d7010201643d18f6d1ee63ddc7ca80671f423dac27d803b006e11d422c861f1b3a3ef46cf401180d61fd4064814d00223a0c008814b072a09ca3cbc6850cf90e5616b82091f3e1d347a88f7b1c423dac147870b072a0d6a008c2d70412020402c839300220a3c0ce87a31eda3dc47b98f771f2a3e7c0338fa11ed613ec01d847508b2187c71a8fbd1c6d053616b82090f2e36cc1c98011051e06743d18f731f3e019c6d2803702991e5e16b8d411e7e0d5c74181170f2e09ce1338e32829b3dc46ad40c98fea01ac0a680c904e51e0635d872a8daf143c2808dfb0dae37da064c0c9019e0424081810d022234646918d4f033e346c0db82e105ae08240408059022e1e041c88d1d07b60d4c6f68eed1cca1daa68ec3e91a71032613b8d1b1a720b5c0648d1902d6348c0cf8d3304ce34a2064c3e9022e06fc17082d70412020402c8d1d1a4603243c083911f220a2c155831f1ebe0f6c0ee8d531d4e143c2808d550dae353a064c117037e0b5c1048db10556032268ecd1d033a073c0ff435f83b20b841f4835f07b5389e3408e018d5a19ea6d1c1b7037e368a68ec1cf07d60b8416b8209037e045c3c0839107b60d4c72f414d80d60534139cd1d04e6379a0a6c06b0fea0b5c10482770299377e02f8fda9a8307040df8db2829b35041c9828f0f463d840a68d1b9a36059469c4dbf838206dc7094db1833a01240574daf81d63baa136c7370e5905fe0ee83da802300443a68067000a001c136401187260b643bd8f7b02fe004414742bf87d60b84081804b057e02cc18f8d898d1634c639a872082ff0e4c0e0817e8feb394c3d2c27500d51e2619c83aa8ec31a34164474b8786039a24cc2e103ba3f4a22bc5ff0cf910262b18f2486ab178429e416d87fa116a035c16d1cfa05b40358e6e85df00dc0cf877485830bbc772406f8bf219f2035c16d1bce01bc10482d100d60abc1458f970ec21e943c580ef010201640b68409036e067c6df81ed0eda1fd404e803f09f613342938e891a723a4c08584990aa901ae0b6806b1bcd0a367d08fab0a7901ae0b68d93081201bc0b6806b051a34e40db835501f20b446d881d90582034422b42c183b23ed47188ce5009203e4104808105a201643a58e93058202bc059819d09d23a2401d877500ce0f743a687ed1f9e13ec1778e991b6a14342ad84911d190b06672820901020b4402c82ab05820a2c7b187f11eda3e5434f8f9c8e97012407c8fe7055602bc0ce8e9509d712242f08fa11eea07b21aac1b701f20b441aa80d1019e115e0828e931fe63a521aace95022e01240db80f91c020aac059845700ce3e8401d84891d1213a4749428d82da0d540b6806f08120a34155804301fe02cc168874b036e045c03580f90102016474a87891d2e3d0c0ee8ce501fe017404284fb01ce0bbc74c85031d2613ac763474b881201bc0b6819d0e960aac146835582c636c2146c1b705a20824146828a82db0d540b68d309a670ac47ac4d319bbe362413c8d3301d600dc0b28e271b5d1fd601b80eb1ea505b61aa806b00de0b440b680f90fea37646b48209055e0a2c3d18f7304f23bfa3facd311c7a360c01b819f036e03e43ba80670e9a1dec0b28dad022e1fd475f817e9c7b0b441048e3d006e36fa71ecfb504de35da698ce3d04f234c27d9c4d5013138f671e827902ca346a71ec20905a2016413c811700fe03e468c82af033e3e441454dbf81f2067c1578f5282db01bc16883551c7a37646b48dbf04120abc077828b0f463dcc0b68eff9a3a3bae01b80669c7b0d542048d8304f234c40778e3d02ca36b271ec0371c4f019c702c74d1eb63e62037cdd100de391a1aac27906aa377c699816b1c0a03cc0db8e2702ca36ba716c5e103d9389e08b8eff007209bc7164df18a2615526dac6db0db21c821aac27906aa376469880f502ca36b40df81171c4e1e5e7758f9e8ea30c941cb42c185821c821aac751020a3ecc10482cf04f201ac1d68fed01f21e5c68e804902ca36843fa81b906aa36d415580b309d237c401d80670e9a3dec1cc828e8f2f1d447f68fb30f2e059402481b7020a3ed46da82ab016613a47f48fb501f23fd41378e349b6b03e4082820900b20b3c040828b1ec61e8c7b686c51ee63d847ca80671f4213ec002803b08ea155c27487f71b691d4613c8e3d0ea13fd601d8f689fe71dc424483dd1f423fc67e7874c9fdf00cc2264e3d9fda38f43cb4fed881205ac6df47519a3a3ed43a84feb86560e6271ec1651c793fa61378da49c7b09bc7da80f91c76369422b8fa1091238f27f3c2cf0102) (ReplayFast.packedGroup 6 0x91c1108d729c131ab43704e078a6602546ca4dbd8e763b826b7c38902ca22a64548f01119122a6454887d01aa035c1ed808b010e35bc3fd8d8d8ad617442e14d6f833a347e06a80cb03fd1fee0428dbd1a3e0ebc3fd88b49a3f36340cf8e068ff736f40ba87fb0116021403d83b5116e079c6b78e0b0b4a38440b1858b1a3e383c70480eb0b3a10042828f4c9b7b021c6de8de503ce0ebc45b500585060e5a801c71b2003085c10c86fc8edb0204167876c9fff04442ac473f80b2080c39f428f88060a3a7fece1b09953fee04185070fd93fe610182229fef07541d081949feb04340e780e69fe704347f8c1d101cd3fb610582a09fb7017c7ed46138bde184a487cfb501ce021c1d548e79fda239c211890e9fdb109420f88f89fd30bdc1f04fe79a66116a7f1c67f0d0a130a3f0c5a10fc21d5a7edc0630b253f5e15682889fa700dc26880989fa318d412d4fcf85c20f6a7dbc5611da53ed604482e701cd3eae77c8ed71f3b1a1433c4f91824a0e7c2e88f289ee304947944f4380ae3d0a7b4c6010df93d9e05282c69ec718743478691016d3d7e1678205055a0a2a7acc6c706013a6628c8e989ea707541d082e707b53cfe1d087b29e7717b43084f2d861a0fe277fc23506a13bae3888b5c9dcb046c0ca4ec78aca160a753c6810e413a9608285589d33102c2394e978d221c8274ac7390e41114e2cb857e8893112401084529d1b0bdc741c5370d9d02ce08280b29cfb0c8c1a34e658df2187272fc38f1dc138fe375860e9c7b0ccc1d54e3b80fa020470a4e3782ba165271ac5990e1d38ce220861c9c4305741b34df985360eaa6f3c5f90ced367e25d85ba92e705742c7496f80fe020c6b8496d8e7a255618d83f892831c043bc49318e7a1c82480c57b117b1b94387489b8dc6183a435c4170c1d20462fe85fb00690c5e18b88110ba22502408c3170b8a01fc04185ac862f01fc041881112820c5c6b88930862f20444a0896f10d61ccc4b9895500fe020c18b859d0b062404096858f0b1a04e421c815b02ca3b5c0cb8de6862f20444a0896f10d61ccc4b9871b0e26226c6cf86fd1bf222f41e88731074a1a5c338831712d937e603f808107361b9c3874d9f80fe020419083391bf125be03f80830abe16ba48ac5990af52046408896d0ad621ac39a896f12aa020c03e85bb0976368c48a48df8aca16ea408c86b12aa1cdc46f807f010602046cf866710221bac1cd88bd1c3b063470dc56b0b790c5e04180810cc90c1e18383169c331ad4073486b90d6255270ac2f7056d384e11e83509bfb0a6c33c4df9873622f24b0c7010e4121ae4b08df9128237f446f886b117a1c843798d9f102206342e885bc9bfb25846fe88bd10d71c8403f80810e0a366c4354dfd9bf225041e28dfb8ba21cba6fcc96100fe020c6b889311bdb1c0c3904dbf85360e926cdc325073525864b08d9b12dd36e610582a292c336cc48a86850d1e25b46d889609b67020c03e8da29b63020c0408d769b4b0c341f94da38a6613626cfc07f00fa36760f381a49b37020c04086890d0225844b68d778bde199a6b8c5610b5d1f1e02c87c70f863cec3b4800d0499356e042810101cd355602680b09aa7043c0ff4d4f9a6611726a0c1d1021e3f4269cc5ff0ced34ce7e480688087010c0584d298b9e348e2b585ba9a3b074c09081949a371a4c27b4d0b8b6a1e7a63fc125066606523bac3df03761dd23fac11b039606ac0ca47a581e200fc26a809a80df1a0c037477f832a066409385ba8ecf1d3403446d7815a06ca24cc03900d10fae30387668583182437e40bb85c20c7a035c40f081a1bf2008c06b002209d4737401180220b04075806b017609d46c940bb80220b04079806b017612641f581cf03623eda05dc011058203cc3fa80bb00d612641048f5d05560a2c3d18f771c4205840b58fe31d05126613a8e0a88b30fbc39043e98a2611ca1afc5630b050b06035827704ea34e215fc6b30e5509ce2b085a8802300443d28e6e829b080c7cf8f3d04950326198835080231fd403580c9002205341398d69006e0b5c10480670e9a3dec68d4273829a379c08182e105ae0fa41338dc91f3e09cc3a681b51f9d09ce17082d7010201647b38f9f05561d3418f87ed1f9e1b5c0ee8df8829b05340e181b705ae0afc1398da31ae2386c01b80670e9a3d447b587291c3a18842c58e1484e70afc13a814d036a0b8416b83eb04e50afe13a814d037e070c0da82e105ae02141af82c107d63f3c3a68fa118fe017c15f84990efe116215fce3f1a160afa63fce3118fe0afa3bfc103010a0b8423f84891b7234a41358e3f0a3e38da22cce3b1a0e0afa160c103010a070c0db80c5036a0b8416b8da31c36017c69482c10932147c70e8e191c2a188423f87411ed50d7e0db81b505c20b5c7cf874d1f9e0fac705428f891a11ca0a6c459051e0532177c5010fd905360a683ad05e2364c70583e105dd0a3e22c814d05c20b5c1f581cf04e73f3c3a68fd6829b082416b8273051e0e4417083e906be3474133820905ae09cc1458d3301020164691874d0ea61fb47e7878b03ba37f40a68da50efe38fa699c0390562356c7b48d709a473e7c03380371aed34761af83e905c20b5c0e78fcf07b6099c3a683531f3e397c6d2445988b20b5c02c80811a3a1d343f682091ef60a2c155828f0722))) (q (q (ReplayFast.packedGroup 6 0x13d4345854b0ffd22d61d6872c913b022c043855f0ac217044a547ff9086035c045808900561b4c33d897905061ffc484893b01b200b400d80890c8219344ba847312d6113c2118e791cee18847224833811e3c2c1c480d9019620cc44e86570ab122761c4808f1e16210c419895f113a195c4bf489d923e24ec045802d00360224299889312f201bc4b58451084a3a2a449c2831ce120ce48f893b12be0364065802d003620cc484488f8e761c62445c5310d91221e2f686ee910b14dc364486b8da6156a427c5330bc51b6636c855a90671554225852f083e3a2a414c08f1e162292047c08f115e224a410c07902dd2056340884e9013109430747ff8c82096a22cc283094e39ba1dcc6890e41023e042808712b6023c45d4393810a021c4ad408f8ffe0e241ad8089010e35ac047888b1152223c0bc856307260ee46ee828311390ee638180850112021c6b68ddd012a0abc15888871bc6372c342845904d205ba1c9c59d110a3c944438095034d023e6b5819d0ffe0e241ad832b011e0e4c40a87131b1a23040bc83b9101120561ad83890ffe35ac1c9808f06561c240458089102a0e640bc88210ac6163c394867f0bd621ac2c148219152158c39b8820902b22a41ad83890ffe35ac1c9808f0e120eb440a81791bd6158c410c5910e5a115434b86b7128617b43114815875a22a41ad83890ffe35ac1c9808f0656035c042802b010e0e6c40a8deb0ac616443968fd10d6e35644a182b11e7520561ad83890ffe35ac1c9808f07730eb43ff832b07360d6c06b80850056021c39b872d0e5e1adc2e2825b0b56356437482b10c210e4e047832b0e1206741dc88a9105220541cc83930b3a2082414c32b050617bc802839b0cc60eb40bc86971bd61cb21dcc08b010e24d414185ef07361bbc0bc855f0b822482047c7090116021403d8089010e1c3c2ce808f104201bc49788fd1152158c49f8f2502f2244c04a8d64811f0cac14190051ba636ac6bf8e6f07720edc047819f1e8a13f428385e6904306740428087116a240c4548563102a3c9448c8d648fff20843ff8828906317142e148298e1220c471a88368fff20841c4835b105204e43ff4829915220cc0bc87090e1e20a403c816f03be068a6c3c70308721c8439e855a9aeb0214044831511a9359e19183489233025448c4d5f84423df2252c4a3094a3d2a6accd591abe0d5c6b34d6385620ab46c3485d9aea0abc7154803810a02240438179012a200c6b182ad1ac1205642e88149ad716644804d5d894e1982454c08b010e0e32402c5ef0506129c3334803810a02240438d5d1b860abc6e2438d8aca17021adc8030712200c40288a906b60e346c68dbd10362294400894a92ab1cdc39748478b8a16aa401c38d06b622a440280d501ae0f6c0b28f011036021c6c6894b02f237921c6c35b100a0e3440188078e66397a401c8a5075e23921c6c737100a0d6c6c6838d1152200c0bc83ad0116021478488a506561cb434b880712fe211c421839b050625e44aa868509ea1494364495592fe257c06c80cb010a021c48f855912a9211e4bf895f01b2032c04580871ad625e44238693123e156425385331bed35ae04580890d0e19f43788ef2900f2294195808501121ab44bc831b100e210c46ac68d058d201e141839a9007200c40d83af100e39cc784438d9296223c6f583af1dc20e3446a49558a6602546b54829906e167441449458dca1c4246dc2c904d60b1a469c5f70df9211e0448085108d22ee40188af8e121c42440c32b200921760bc8944909f022c0448e00908f0c3416348238bde1842405c23505910e4e1d6839290030cac411435b9b1a22a4402816502c20d6c1d6880b109e04fc4008803108e05e47c14801865625544118800909f213c457832b1012208c40648098b32208c404484f909e382c445484f8656208c7058808904705e41cc480b911e202c4aa885d027e230445d47fb8ab613d21adc8db115205840b2880507ea0d6c09f88230ff6255440047fb865636343fd8349109d208e7c4884686b736346e0816102ca22a4402835b100622040bc81a303ce224a1adc14b06561c244118807075e0d6a411cd8d0ff6234c2b088230af537060b081651152223c703880a91b736346e088da9c0f1fec46a48db82c205944548893101a1fec39b88da9b8305840b28d8d115220140438e07027e3844401888b111e05e42cc8dc103ce1cdc4404e119b1a38426f5c3af1bd5363604580871b193846708873710460e4a739c737100d38463fd88090b320e4a703c08b02c200a40b288a90036021c0a485630b82381c42388010ff61cdc4274e079f1220126f5c73711a935be01b80691f1e1fca4adc1f9036525561958348918324842cc893c916b24d42cc895a91631c1439048af91161664449482391a6166446d43938112021c6f58e7307263a12402c823100a22a60b08085010e06ca425c5990e25208e6b788a90e6e21f46b788a902c2212c7968822909722dc6de88c912aa0fe4460808505e222c44258e07115d212e384808b010a13d4347884b0e1d22c646080d9019614942ad855911621cac34b86cc9163161c2e88f25116a22c4707c5991c1715842bd4d978a4a1b3a45dc085010e37ac6cb819f1c1d212e45d82ab010a006c015859d0b3222ac45885631e4a22bc04a813f1096) (ReplayFast.packedGroup 6 0x21be3488db3106920e604180810cca020c03e8081056e1b1c26c482b8e3a020c03e808110721a0c34886890d1e245c48d882b0cca199c34b86eb0e5a0adc1d682f7119a4014437483990e21c7403e808112221a4c3458685107225944b182b705ee237403f80830102199433386970dd61cb41cd83c5117121c682088ad0d0e1a4c4385041810201f481fc221057122b64158685115940f619c8364915b36c441d48719b62245a437c3c51159219634b88618ba21caa428c86110de21c46d988510d1e1a14432486f8d021a24432c86f1b62219281dc3cb0e5940e6007845a9fc73f8c33c50378df60da281ac333074d117e1fe845e816b041405a5033855a10626a7c51d05d219cc36147419a9e1d02818c56b0ba21632817c5d11c3540b60278148a05710943095029980e10945f445b5824e16d23bbc77702a1409e10182db0495010e07f80428acb15942de502583ae3b92811c6fd080e40863018034a03f1cf437044ab87fe133c255501d8c5a372a2aec2110ab9406e80086fd0cea0aa280cc6850c0a12e433b501785360b1280ac1f90e6e0fd2809c7450f29045e03f8117037e3d2a808c7c308b5403e3838710a01b0c8c37747918eba1e44113500b8ac215e27dcc5b7032d3e5e37985949e9b06e47a64f6b8d5a1db639a872a85130a247cb876c9afb01f40418d7c9e9b03e47a143ed87da1c82798c2f707cd1b660e286d89d63078417e4ea3810208243a1490b88ea242a74dc2b301353a060318e7b80be16522a0c7490a8139e63b787e90b9139c6101824a9cc30a0c75f4e4180c6017c37b85949c7311fc74d4e1789123a3a6ddc221069936de16b8f6a9a430acc79849378d1a1c82492c18d1c0d242e473890b084224aa0a6ce73029a201c4ae89250b361c5236dc6e7069114a63e287c31dda1da4005814e829b05344038529126e11d406f80cd00ba355c62c86da90d71bdc2c8414d9b6e120438a814c8db30b6c7dc414d9b6e1204690852908ea037c06680610db23f6c2ad8e6704de390401c820304ea3a0407a82d100ce05343a68dbb1ea2093236ccdb7090211ec2948475100e009c00c864112e21b64435864d1cf121ae757886b1d611b66240847500c2188466086d91ccd36de40389371b6d37d66b388a09b6f14a423a80df019a018c7598d051ce134b6320855a9a4314a423a80df019a34846748e9b0db7156c36cc6d90db5348640389378b3a165c739893692f711ec745491d804e006469646db8db61c82294c06300ba3d342948d3709123a4229cc4bb0ced14a648e848509123d34294853908ea018c013801902d63ab470b8e7900be018c6db81b900c23984012860b0c3638e401c8f9f04061d343a78f5b0e8a1fdc0a882270016045c1ab82ab1cea37d475182d71e7e39ea48ecf4d00c6017448e85e102d6348248ecf4d0a5e25ec403900b0e2a2472805c05d00c6314c6c4497b900e14dc4bd50098d2602b427c4f4d8a6e3d3423e880712f71c544bd4f4d8e6a11dc23f847d00ba3d346a35007880212aa7e8c6fb0b293d36013801908ea3d34326844e9e9b11d47a68dec9f87088430a4f4d804e0064345861908993d167438d369a9f00540038d4e9e5b0c8c45d4f25885a1e3c3a74f09862a0fe2743c47f090a3a1a754c74d0f7e116a742c6911de539e6739844e9cef3e9417f4dbb80c6017c6dd8eb306ae188475487291d6d39ce031805f0ac616420a9c15304a11b6606f80cd0db139c66da855a9cdf0f141fb4e6580c2017c1e8833906d9397e34882411c8b39941a84e3f80c2017c718c33106d121ae06f80cd10d538ae3a987c508fe116c00480688e831d041264e238dee1bec10d4e118552381e19c83a69c030ff423c845a9bef080c16e824c9bd71174063824c9bcb14f46f1cfc30fa5377677384729b9714842394dc78bfe19fa15fc735057d37162728dc3880a130a6e0c2d501de1da22dac5b51e5136ae2b684130df9361e2db8ed69a5312cc6944d7f8cde1bf26b9c1df07c535b6056869309e919be28e866f082613126b2c6b10e5535662b186fc92ff0df47704943884624fe2f7860e926b0f2c4aa492f8842183a490c61112331b8c38849038dce1c42460c1cf1f6922762f6860e9127025426e487d9c7e0d22419c699105317cc33047ff8d2602b416344578116022422b47fd85e21b2a279ce431ca6197c72d44a5843a184222cc145011d0a0604280890d2209041644145810a02241868093846a0b0a047c08f1e162324457887c812317142f3408f90520cac047838901160224785884309e622a44a587ff123e024422c89788123023c785838910520cac27987ff123e22a44a588430ffa022c042807b00360224015808700de25ac419881b028a21e412382211b8e35cc7188e2302f605f4049809104fe0a042524833923e0214043809502f235923ffc0d90196022c04287ff12f21a1427b8d8709e91ffe42182831152252c381900507360eb439b817910361c841f981450d1e0bc443c896b0a97088415a44f3811e3c2c421882906560e2449d8833113a152c3ff8979050640141d68737117625d439686970cc617bc4b5868f12fe257c06c80cb09e618ec2ad44f38116021404484f3112610ec29b890891771c2c2f986ee8fff022c04486850cfa17ac2ff86ef0e1625d22a5c08f1e1620cc04580850d16)) (q (ReplayFast.packedGroup 6 0x3c6c2f582bd09ca02ac7b15075964a299a5bbc6670be62c1631e8aba938325545828bf913822ddc708cb811df241d2582ce1120fa41e41e88b051ace2c3a582ce0f160941f6708907d20f341e4398507d87a241ea83cc63d1a9d384677c8aa9157e2a4c2cc8e1120eb1cc428e904b899610442c64e1187a21c4c5284955878a25524e4d071031e0a5c1498ef904fa128483a87372096255c4e44b81875a3c324e4c9c918121c44384859302ba2bea4e4cb8113ae35ac4e44b81970230bc36dc6db0e212e065c090790ac238442bd859920f7359c58f5079960a38461e88e1120e705c48304b059842212c5824b81971a383c5c0504b8e361284825880f20e635dc3338ab50dc638d2839c4a120e60f4419c87310a3a41de6d584caa0eb1cac28e84cb006200840a45073957e412c407884b14a141c60c7905aa0df05c41d3506783ce06a282dc6ff0e661cac28e84cb0822104c8335053a0b6414a834c035068241762b786fca0b714742a383110e6a1b82829c311031e132c2028411004e3be4045905b057a414c82e854f09f1419e37e839d0e5d4176149905d01cd414e15e84cb004e0a4c04590530a9e09c4089505d839a165282dc18f0996009c165808b05260294829c0e7209f0f5480d504783ce17926a8c0fd1aa13a5637f8e94a0371cd4397418fa036063a5aacd770cca2d5c34c8b54a08b11ac818501b811612dc25980ad1c3a41140d985bd0ae6411c165820b009e406a823d047021a07cc7e050459c3a12cc25b818b030e02b4822904f059541160459044a09f411c1878fc0a08f009406e82a8a08b082c11b901a831f063c70d4db384fa12846d9501b8552037401a49ab8ea226aa78dc5e90a4a3c6c2bc50038a9a399621e84f89a1f359c58d4891888a217e121861c902709d416546df862a407a0c7c17104fa12840c786df1a1e204c448895710bd2246250827d14b62aa433386eb0735217e6cd8b4e902712cc25b808b1026400c42f8e651ace2242801c2970326414c01a8c27888a13e2409c4b3102521b610e834c902709f404584a10e66204c822904b10da255e333894d8dd60d22436cc27185e248410e904c9027255c6bb894c8dbf063c2598d0f10da400c68e905b10261b7c2ad84910b252cfe11c861c9027400c04584b320b6406c43684a102e209f459f905f1a3a14940b8827d208e204c0b8827d1aee1ccc6cd8b59164b1664833857a902705c4409905d209e16647158d9b0e6e2c9282ec17110261cec830905ca08f410c530839b06420cac1b68a508dbf1b7c8235053852e064c82280350222090c1655003852e064c43684b3096e022c82990690ab60334801506d8b2e16645e5506b8b2e16645e9506990da12cc045854d208a006482c50538b7212cc045854f1d024112801d053006939062118612967f203c7208d771b362cfa436c86d0966400a833c6e90ccd411e11c82caa00716e482d808b2036400c823504f9b362d7a436c71b074616e437e8297032613e425984b70116413c833844510d9419e045844f0032014c8269044a0cb079c831c5370bd141860f381a2a09f1c6c1d185b90dfa0a5c0c984f9096e022c21e886c9a1f413c82d8d0ea0bf084417282a8a0bb366c592505b81a2033c154802f0329416608d8148a0af079c5c74d0f8966343a82ac1cb03fd413e0c785b9096612dc0458193052e3a048228035209e414e0889051846e0b2a827c4f900a6413618782ca831f12cc25b84e5015602940c7504b954a35dc5545045852606440734d0f8116406c3974c9b9a1e176c2f08c9aa0370b9c7fb81d50046039a720cd9b1681203e5478d771525063e15e880f031e1872436ce410069063e10c86f90e0216e40458e41006a064c0c7901b1f6a4112407c08d101e21b2824c57b13531bb41a448139b3626aa407c17104fa128440781a71b3626ac6bb89a8901f05c413e808b09420a4c0c880e71026069c6bb880e9027069c409486d8b7221b401780230326063c7da9047855241161748730a087199c37585ef07362972436cff710da1cc2687cc990bbe343a436cff70e5e1a5c13e808b0942400c01a866510d940ee2cb859914f938ae0f385e89bcb03dc6f244eb81ee13aa3b8c0f70ee1358e07b8e2a90bb358c42e50178ad625ca6e0c07d1b813fe6210889c9eb303f47ac4ff581e607b27d9c1dd1f213c2634390169d3700f474d4ea380b23a8a6acc7031ab1397601c8ff881e303c47d94e4b85c23fd26f3c0fb1cb9359607c8e4a895713f42554d5383ae3ee2685c73d1e1125960e88d528fe703ac3f949178e6e40ea466c333074921be3418de68b6b075c2da48518e6a359241ec1d71a151ed633887b490731ccc39647a185ca1e82415c82b0d0220e4341896510a21a1c41e822110dd21c6025824690df01f404082b9107920ae428883910de20ac2668871119a214441c89168e8318843a04917922e21ba81fc6e90b5d25de0c685be92c716f437d83aa90e321c4437c07d010225dc4378689207e258a820c07f0102366a6d9c6970cc9246e17480e6922f020c0408641062e24462f98666919b1a5404180810cce17cc45cc63d062d21c6348868d1b622592437c9770d1a20ea41cc851107221c443748ad8e3a1caa438cdb3105521be03e808112b21a1c3418835207e253a41cc82b107236c44378db3129d) (q (ReplayFast.packedGroup 6 0x43ae28d851d216143a62f986990cc5439e06e82a2a1cb0e9c1d4808921b9438e2e28954a1c3021c04483a8a1bf437401a81892141435686a8c14a1bb0cfc1a080349e070ea40448f02a1b70f141fa4b5196a213da781c737078a3c0c1d490d985d21cb2698c71d0e591ed61d287b50df91a2638086891a61435e380833f0bfa1bf286acc3117c62f0c2538ee8a1a709ac30e50d18a661b22867c1fb07ed433610e8efb06420d1a865c17104fa26624b0c961068d43260b890c786720f441d350c586720f441d250c38b3a1c4a860c533012a136285fd0430e6142f617b90bb8a661b3a85cc6970d9542de17b86caa16b00d419f9022a1670acc1a644c9880a1322858c7330e5542be0d58196a15b403c55b50aba10a2c22854c5f31869429e5849085145d429630186fca147012408180aea13f1bdc84f50a187560e9c17382a292631c0c3458930968f1a2c5a3509f84b218da84ec6f90749426e028844ca13302546ce509786f628d284ac68d168d41e657b908713e11b7e34686dea0970bc4370418f831e3be415f904a973710942118b9a9d8710942bc4e9580a6113a5ffc27d075528d612b903c94470884761496186420e92480c171075120a601782a28edb1664585418f831e1c7438f868b0e5e0afc39584c50cde10442de839f0df9063e39a89610e6a28d44808eeb031e288c3b6869710a2128479c882917fd28868078a20946b24043b6869710a2128454988291521240639a8961031e41e42508901212a3a546dd8a35147d425639a8eeb1ace2c5a480c76d0d2e1cd47758e951201424e191878692033ce44808d0ea0f3214483c8ab70caa403c55f50798e6a2144250872b0d2e3ce483c50918e0e293a847c599154d3c561d68f14a11b0c6c1f945b98b721bf2845cb13210a28da51acd6b1469240648085991ace2c2a844c655157d300612b8fc69447288c57d9085180141e655785f320f1421e1108822a10b088473e5083884a35dc26d82b1205542060b885bc8573025415c507f812a136a83ec323203541e633090758d2e1caa838c5ef1011416e0f383ab074a05c41d68d9d07ca023417882c6a0a70d24376857ca09f04140585043875a0f8280dc21d068d3f76288851d0dc13d9e2b981930b79063e0c78e810ad61632775c3d10e5d3a062058519098936ce11c82c49807101459f418f8966063c045904f0e6a406c1e987210de63a041838f6701cd2d5e03f807d034d2d56288855a96a3132c28884f8968f1c0c6984b438232163a545c08b0b0610147ee499386ea0daa483c7330e5d232e0a689068ccb0534465418f831e3be44c980ad0cca27244e98f29036605842c949d3805e00c415480e50995272607080e31391255e0178f288ccb264c0c789d30cca09f4250895693a72a2c5a187110e12274c54d8afa96872a2c4e98a9b1ad622bc5874b418a9a039a48ac3a30df9009e013891495172a2c3324b058ada00d2545d05b13a62a6c83d49d3852602b4045851d0996009c2088413080a40244e983a307421bf438d872e93a706cc08789cf83e6039a4dfc417127d245606f84ca901f104c2654665901e1c04390827d0942416c39a89bf139e41d454d87010e421cd454589d30ac22c143328699122a2c9631e8aa6960b2aac4258a5295370f443984a8b9582199434c8b0493a72a8c5928a98939f2a4c55f8aa90b3218f478c8ab6937f1c043908735015a14746a784cb0bee18ec20884050dfa40241d1855b021e06ca407c27d0942203c250827d139e35dc4df856120b62ad448a8aa4939f128413e89bf0ac2416c55f8915155127363648abc937f2a7c6bb8a9a93571cdc3954993831e26fc4c98a8b13562d0452e905f1df209f42509053139a273c6d989d30cca199c34c86e30e2227524e9c9d9201e274a4e7c9cf1332199433381790d3217ac37186371dd5273e5a78b61168635ac5a849cd9aee273c4cc86650cce1a642f5863716aa05e44e649cf9806273c8388b569683297482f8ef904fa12848298b41168e410c83e8bf2a0870c9433385eb0dd241e25a3d07d16912d066bb8c190cca199c34c85eb0c6e305a4d5c18f137e264c5a38a5d168209f44d5903f875a1cc25a0d05304fa2d045a7c1791b352d065a08b5f0ac22d3c2bd4db38bee18da5a7c599169d2d1e0c789bf13263e245a34a8b8eda297628e82e91391264e4df818f04fa12844c98a591516263c5498179133340fc3334993831e26fc4c990530c9a417c77c827d094241fc52e9043133219943338db30d3217ac31b8994a08709f482186670dc635c438781790b32296a821d07114c5297613e84a1154219943338db30d3217ac31b8a9c932709f4250880f20fe35dc8218a5d153605e44c9507f94c22a7c4cb907182f235c2829c7330e5e1cac173851d13930aa401984ca937f414c0c79071137e272283ec9190ccd38460ae859296f316642cd8bbe96ef16642cd8bc093870d9c4e0c1d30242065a4dfc9c112aa09f42508b771386199434c863d17ee26fc7088b74938725545fd89c31c222de25bbc4a104fa27045bb86670bd61ba43759079869615f478dc21d082e18725bbc9c104fa12845bb8f1b20eb2a5433286990c7a2a4278dc27d09423c6c59289909e37128413e895520ea36cc39883d11e363d8e4578a4a9e3709f4250859903ce1c4c52485610cce) (ReplayFast.packedGroup 6 0x4e4013500d8b8a41d258fc5c50bc9197e116823b006915761c4896c81bf0874411402781be009c58f865f115e15745854b1f8cbe009c06f8d6b115e157457b465f81be009c4038137156a157468740df8cbe037c09b8b1f0db6279258fc0df026e41e432f8689201a2c7c55490850aba2c3a58fc5ef1b762a642b08b1f1ec5403606f865f026e0f446dd8f629c2b403c5fb465f8d12037c4038c1521ee197c4038c2f0bde385455685ef21162c7e8638b1f2189385681a88cd163f05c413e85ab226e198a32fc0df100e0f4432f908b1559197e06f880717fa1a2440383c5170a1c141d68a3722623fa46c48c3081bf41e46b59079026e1a2440380df13d628fc51785ef0ac215744fc900d0e1628f44a186471435037e06f880720f204dc70a910d214e2c7c841865f210e2b0454487351b121cbc37a85c5227a0e9a58fcabf210a157458f465f85ee0f9c2b0865ea21b41e470a85611da225540b88846a14f201c09b8a6b044215747f0ce7d15a538564038689026e157485340df900e1a2483c813707a2037c4f58a3f145e27e42f78561201a1c2c51e8647221a286a06fc3d1100e1a2483c8137214e45041e88689075a0f141ea83d31c2a44fc84191431b121a2c37a8fe1210e250c49f887514fa105c5a080df1e3a175c487513f9582421459050a7a14e2a8a70ad13f1c2a450655f9085163d38562b0914105ee0f9432fc57b03be15842ee85e11e1e16a488081710cbe38540d95143951242145795141a10e29aa89fcfe9170544f60b88f0ea277175c395513590461b2c1569118a0f3009c89a813720f144e645789f0a0f3157483c88af15f541e64579079148d44de2e286970e610a261678288a26b201c5128c09026e421c54b513384fa1a5c3315131985e305451b908317c544be7f48c0aa25b10942118b9ca25710942118b948c87190c5534d49809e3522841c4a7210544a610e83509c2b023470a5127884615fa892c73307161c62891c3470dd618426d4cda90bc94486888893ea23f0bdc7f483ad217220e288ec73322370e1c77051198bde198a88bc73310724456291872ea227175c2348592968315145a05111882e0d7a1c6c18d071936a62e28da90e5d443e25384d6a21b165c211900a8d2b1a543904027826e009a885c6970b8a42c2884c2f722020f8434b83ad1071441e34b91009e57128479551058ada119c20a51038ada1bf2880c2f70d9943fe299852f175543f629986cca1f30c8480d50e38d3242da86ac5c5120d3cb62af85c0804f193c34480269e071c741fc4ed1878a3c0a578c56b0df92b9e28d84c494930dec78f40278ca2009a4f7c5c50e5d009e01389ef027240ec5248a8914fa2a5c7688aa2949327bc01381390aba40ec5738af10e262922578caf11da21c4c5214af18e262912573c9ef0272157481d8713148d27be2ae802713dd1e662b085970f3127be09c8ae71e5a27bc5788bb917be430e2cb841f0afd2bc62b08af11c1643ec835859706463b4c50d88bb0b8a17745e8895510a22dbc7988bd495e3158450e8beb173e2bcc2cb832311762fa431c8bed1d72178c2e289551d822dc24f7c59913de383c389859915b22bb620f88bd917a15e24f7c5990e2627bc56a8f1915da18e457885371d82178c8718ac69e5b430c5f18bc321ee30546178f2d083e3b4c86a90cd8b8a2142861d0cd1ace43ca573c13921ce2b9c6b38afe95cf2b9c861859d21df22bc56b50c38e262b5c4f8852f1e32178c57c85c50c72255457e8ec115912b9e57390c31721439e5fe90df915e2bd2866c71315d22b6c7688b00a197431c86590c4a07b15847644e7b803e00cc225455da18a0f4419c855d1f8d266625389989c3b1b942bc48d38e02234a481c903068d1a262e88e1c804f19444a087370d12009c73d8a6b158229f45568e8d13d539ee09c8027128f40ec38a40279cf6009c8178b51218e43e434786890ff6251c87c868f219a18724a3c435128d39ee344813912821cdc882863d0272009c86390de90b310d430e40278d1e1a243fd894102721c040c68b51004e105c21a8e7b207a439c4a3903b0af2157c2b086fd10b243724a3c63d082e04e438090ef1e5a43f42af85610dfa251c86e50ef8c7a440a873c689027240f44a087370c7a441486fd0ff0e2140f634786890ff606345a88027086a0dec81e4e7b8dee1be42fe85f71cf6439c39383a4804f06345a881710d1e1a243fd89410e6e04e4380802721de437c2fd856d0c3a1bf41908339220e128410e863d220244148848abb15462afc52a8561117544266b88e7d1611441e2b684f709de1054051846d0ab544165bd8bad18162ff47468a24a203087488091038e2a16642cd900f1779440687f834720761c3a87fc7090e0e2be2613c68f0152309a5a8c68f004202a42228b50a1fb15e487d859720d60c8c45d8bd09e5b2c4c61690f71e5a30ba87dcb130b2e2b9287cc6f90bfa428287ad0f516e543de60a856117f940ee81d8a7d155a165c54b503ba1ee40ec2ce8a6ea1ef29cc2cd8a8ca1eb16745b250f395ea166c56d4e7b8312021c86b8ddd1cf6437a3fdc0850116032c06c87faa07b0f4481e80610aba43c686e83a4a1cf439c86f4fe1810e00ac850418f821e3c72013c0cd004d037e0c78fe0804f037c013855b09dd43be2fe822f0c3943b6299853714d9))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc07a8cda9f933f248e1525389c204142888556a4a303f417e4cfd890e122467e524f84060936168824ca49b09bc62647b98f7e1ee2925c4e508a1492612d827a8fef03dc3fb524789221632922c4d11bc9490e37a80d71b020f6a920d24119f23384240827918a1490623c848719c609e4629523f8bae0afa91ec71b0e5548ee38286ff0e0640ec3809163044248e6602906d1855465e2cd9196a46f2eec8368ba4a32f16745fa5117808e3dba86dc7010e063dba0e6c6f303a207342c74907878a445c48388390e6e436a3dac3a3107a1ed286dd19721b548d62ff86b70cf148ce05082caa4630bc48d0522f8e6e0f2c6d2522d878a0fca915c697116948a61108920a44f0a5c1d54fef803e3fba912c0f51f3d488e02480b6a4431adc48b521f8882160a8c3d187006946562919194a43b1adc8584977897625da90dc5d90e5d48662b5916ea42f177c0f7521580aa03d4167876aa42700cc0158025003e43c2908d1d507961cb41f881fd0d65483e2b1815d0b2148362b18972a41701442c145b98b720eaa6c5c68705360ea41d286f9024a354c33e45f18bfe362a00ac2b3002a00243ca875b0e8a3a6c11385f10836183a059c0490165258e08d896281930dc406446ab8d5634e2904c08905d2466a3a0c50d0e813c9601d83ff09a63c94903c0eb00d11dbe0dd80fb0edd445688a86c2a40b0ba415452038e6e464c3974791807a0acc3c88e9a8f5f1e2c3d75201805a11328ffc037012d47f680082a0a3f7146c2db8dc28eff07541d0877ea3f3146c6e151f78b46065a8fad0010f6547ce3948636a3e30b4c7a351ef8f1607c28f6c7530f76167a22ec4010a0a11728f5c5eb0cf9479e00e91e6a3d3075c0ca51e7806211328a5c03300620d0c2034e9fa2960e92716c0fb1c59003e00780151d3d0d5623e835495cf101457351b98d0646e28f2c71d0589478e25d85c0a3c305740b74e7781ea39dc03451df80a6091a8eec12b0069476e28d84c2a3b31bec2c751d79d8a160a7eec27d0ea11abe7ee86af0ced3de62a78f78a3ab07d41e483f0a3a715bc2c851d186de03228d0c5ef234218428e7c73d07ed47360298d849d4b13847524d238ba2348a75ac21d0595141e28385010a1e3ad28e5c29d0526009a7e5c0fd1f9547262c29000a38f06bc0cb4faf80aa3eba700c62f051d142e2858e00a38b13fc70051c38a0a100422d4d19890e134c68c51c1854a0a8410c8676a37f17740de8ff4a37b04846a951bb820a144427080b10042130a8dcc5f90cf146de29985e6a36b1ab433c49ef875a27ba8d9c0f500d146c62ff8dfca35f128433b51ad8ce613128d5c2211e75257649b802692a70e240b748f3900e2574479900f12a546a6031805f0ad617442ca48f3829a191c47951a78df20da2718c06100be0dc471847679a56188469b473f80721cfc3b351a58e6a1cb28d1c32b075e0d628d0d119043a44de13e82c49bfb1a1c6fe4d6389fe358a7acc2d51eb1436e39b90da9b171a046c550b38e6a44da68dc0ad1a352246349889094bb19cc52e4e338d1e38ca74dc0ef1d353f9e08281fe877b06f41de452980ae14a23fbc485007601a23dbcd6308fe3bb43fb8013000a3f9a189d0b307cd0c16189830501cd1aa63db86a8a33f1b04396519d80a2112a8cdc10f1efd466639682e921b20ea409281969c330bdc1f246b38d6638628cbc3f3232b0b8c7f95193879e0f34073519196f22ea42ce8bf8a31f1e8431b518d810a022c27b518b9d320fa427751898b2245cc2c75187a2c241720aac15506d146160ae897323071bec1b35179825200d28acc5fd045e094c19d821aa1e70dec8ad4e6d82b605ba734d0f322b138be19e8f289c5300d40c490e49c4b0a0c6cd4d8b8d5619e26c0c08701120eaa4abc9570541217642e8e691b020acc7124d85811645e26bccd791cda362c1588e2e9af335e415682b31b0935e66bc82af1c51062e0c58962a3030b7c1718678a2ff0b7c15040f1807e03c28bec20b054d45ee0ea8f28a2f3101401a5169a2d22cbc2cd8b3ca2d316648b44315862a0b2a8bbc2e7055145d68b389eaa2df104426150f3a1e616748b7514b8df61be48a551738a3e11ca8b8c3310df9061e0c385bca2df2b5c56d859915c945b68b086fca2d7100c19b51698b3a2caa8b3ca6305062afa097c12f006945965098599141d0cde19a83370069458619d9160a2c7286c51b85971449458619e80348aab14542aa515f8a5e1372098c131006945760ae89730b2615b4239515b82ba0daa8acd0fb15fd43d687a8b6f16f6165c5c250f5a1ea166c2cc8b689807047482e49cf83ee273a4b1c5730b791d2e2fc8687053619e43a5818d12c61ca41d4474b8e961a1c14d80ad04720b223a5c29b0bf21a1c33e86790a3a300c26143c187821d2a8abc26b06a145562f7892ea29f09f48a75153831a17028a8c1610b21453e2508666a29b28f41108abaa297105486e5149899e37924b6c37f12d9451e1e88f26a28b197c1a8513d884a44f28a1ca4104422b028a0c25f06d144fe1ea8185074d44f62118b9ea21b1094886513787a61ad439651319e762e2a886c423172543de34c9134a1b30f4c86c83a4a14f22bc585508d8e7a0c2c1fc455d83f21572810c6fd0c031804810508ba01e2a9a841c7d90f1941e609c8a92a0eb0dd439e908c804f) (ReplayFast.packedGroup 6 0x282431389f906ee0bc48ea815d108620fc1e38f212226039a314c26d0cf20eb460846279442201c1ac8a090b32458c17886510c8e0e2451c8a3d0bda1c2c20693051401103639b922c86b3473c51088070b32458c3238a3d0ca228e42f6835913f20dec8b1807902ba05bc421883f05e21b1420686c90a4a4b5c3138591093e10f4975462786f601e422a84670c4e092478f827b009e4582294c5d1202d10367ae81df02ba458c421883f0d2e1a643638a3f0bce444c04885c507b20f5c39589731c223b8c073871d0ad6103497586772006130a1acc59905f60bd41788359070a359c4f5435d882e2272048c6970d8e02421acd30714021c2c2f6916300f2210498489eb06463cec10e827b04920d74312862906b2071434f8528a613210c41f87050f360ccc10e823b045a47748818605104628fa983c70b0bda4c16195889d0aee1bba981c5d10ad6367a510d1cf141e19645128647144102460488730a39f11d42ce880722c544b618591ce97b344b45d5842117b14c0618c83f88f6f13fc3db46d5837207b2368c6d50da21c8297fd193252e1aca97ec6bf0e550fd639b83f507e64654396516b80c645aa97dc2eb02fd4be635689169f5b3eb439752f783b20bac1ed52f5892237c2979c4cf0bc54bc62438f75a37e3dd49534d3388f634ca977c049036534ce69991c2a5db073c0ff80d107b54bae2b7856d006a1bec0b592e984a63c7a973c28321d12c16212857c823f047c5824f2183fa3c821e3c37b04aa0f1c8ad52e5870e3bfa971c68d1bd94b7608d8196a09f012482752db82024b6602480b0a3431ab48d24dc58cfa0b2428e8dc48a731a1429c502380660a8415382e920313886343829b0591303e19883731c412fbe2b1920f0b0604f4096846f22c2408a038c0710e0e303c3848b0104ae43ca513d1290c2101c651387091602245c5be83ad07c6077c38a870916021c1c6078647175e095c49e88f30b362fbc0ae837b241e05bc78f846f00e24582608c27d072d2f7619883731e3d289e34b92d925b61b0435f86b11826304496e8baf144e2f7438e873723422df2513c93d0e122c0447983d90796289c07352df846a03225eed2db0d824b643588c13127a23cc35f921b01ce4b745d78c110d2e4b7c513cb7d0d921b2c29882f105ee2f7451380a50c7a303406f92e18d260b2a96fc70925be2c027c2c33123a20dbc7c283f2a5bf1b9c36582f107e60dbc1a48a98a3431b2c17882f7144e468431e8c0ca5bb191c96dc707181d4b6638386b7181d4b5e5208a370a66287296ac51109c2131a7f8c08b0a363fc2969c71d07e54b460eb8f289c5f0ce47174fe39fc6132a6a6cd47090a3532967c5ff0bf2196a90fc563243d4b3634c86c8a5971a4430e52c98e7a22c2963c6970ff94b16343829b0cf94b0e25d8796a58303340c7810f239a13d295fc71d09de13dc08280aea15f072c08d90aea57b14040e487ec8993139426451c78236471a177c0fb05dd4aee04280a91c514ae625a86851a7117362ef85cca56f11fc3f34f3d80723cf27d3c4ff08ee3e9a95ac5f90c390a3e316828f203a1b0c32d840f0d061872959c61b04f5355e2018d56a5631a1c16544638802118a7fdc1bd1ff53dfe0888f7e8f8f19cc902400f8f8e003c231424b86ae092a957c5bd099518ce31986fca55b19c437e4f93837a3e4a84fc33b213e4292955c53d099a3b5c954c5a30b913dfe1718f7ea54f03cc034416d88ee05b2813c357204d4a9680082a8a54703dc7d74ddf821a377a950c4fd07fe12b20a9c2ed0a421b0a005c00b001a054a6a8c6c71aa13cf679e80689f2714047c9529f83760b4c3f6529d81020b643b44eaf84963cf47d047e781ee01a2230c50d08c11f5e3f387d69aaf123480e42bf8e6a039c35982bf0a2a1b826a3cd571a8e11fc7574d5788ee11ec6ab529b8ac6163a931c68d0622498a94ccc4b07be313a504ca051412166450552978e6a486a94ad02918694a4e27f85e108fa150a948c1b1251d35be0758d6ea51f01240a450db809a1c0438190daa49701440a450db880a492a6f1c0f70912378c2a14f43809a436a294cf430a52004c22d528d875607541d2528ba2de130c93586fca5131bf41ce867ca50f04940ca52858be63572941c1e71e2d4a0612b83311e3d49fe12b915aa4fb1a3c93e48bf850622fa405c0850112202a45fc08b010a022404380951b0635842538179117d49f6220918c8ec302140448760a4f3006c0159278a4f702140448f8ca4f30c441234dc7887e0d7a693c2832231115e343845688b3349422c4d17811602246e348d5810a022446a4d159e1a206a0bbc1e707cd05ce0b981771e9510ee34787fb08764632689cd151a4e344c1568d169a4f0abc1588d2690bb0214044885c9a5f0e246975277878a49d6186808ea4e7035c06a808f07b51e2604480870f1149c60cf81eca4df100471ec50508c534be042808921c2023c1868da50e3a0b1a692c089010e38f268acd151a4a0acc697526d9d320fa427a526b806600c41a151e9806215c4872c5c123d216ea0c9c193052e43c20c9c03503264392934c089011601ba42fc691088e217a933c29b1e12499616481030161498e11a82c4a4c30ca41a4525f8e021c0c66b8f8b19b149767c787f2a4af495c54b525b8c6e196a92ccd75011d495e2128a88a4ab)) (q (ReplayFast.packedGroup 6 0x3b3473988e091cf087479d48e191ce242c47548cf8d1a22c2332c6650cb223844798e731ad6233a9b6c5ff0d6e18da9b5c71d0ced282637e83a323f917561e290e1141115962ea8564a6d3464c5024c11871230429b3c25f24b54d965e3900514290ba633b867d05d247f29b1c2e723694d861d68a04a67b4cf4364535f8e02435c83452ffa5fe464c8d2535d804e4d6e1e891a0a6b313443f952b185864ac482f53578e360fe29aad33922c54d4e4d583da9ad301f40418d688b6716cc28d916e9ff70e9479447d78bbe3fea353c5430fae140c16a86c70d4d4d462c8886b0df6461a6c1c08100fa020c6c1534f884a13728c3d103230d4d3637e85738ae615c401a534b96422e3c1d78b608a87140c3638542a69340b4925861ca68f1c741e890c522661cb29a2d2c50a3a37f216bc5f9265d082610482d705154d0e3438607053219e28d6c29b1f191dde28e91ac849707141ab877704953cde03f8f369ff713f407d8ffb1d794a1e0ea839f250d3cbe07a805505aa14347975341819e038c2ad533f8c0a181c8d1533d899e198299dc3c507494a4e9498ee2a673166c2cc8a12a66f0d8c85c53358ad6163a6a8c5031aa1465639691950e5d3bbe7778f98a667020416787689cdf04442ad47c19e8a1f048e143f58e6e39ba1b7c93507960dbc1fa5331853646e2997c23925954cb6039827aa6573e244d6532982f2490a993c42311394c962b081791e1e15ec2ee8f16a643158c2c1920f264248328f0c07923c14c8e0ae837b06cd3d9674d8f650f254c862019172a63f158c90791a30806160a98ed20f263712341af531989424c5e35b8d38a62b073c90d4a4f8c7a293a989d161006a181c6ac53118d6e196a900c01b24014c2e2f5930aa61b17dc965530b882e4b2a97bc417043a4b2a979c51d09854bc60ae8ecaa5d7021416152db8032008c0a452a180e21c42949d17310d549de76b916f0b213e2e029861b1f1549c6248901ca4c308ac11b80348f5f03e417e87af03e1490e1d78fea9c3715ac2e88e1a85b709ec1dd82c285b30b6c16c8e42a45f355416150579862415c4ec52158ad6386e70d92079a3a163a8ffc04304f547a68358c2e90c31ab443051b58dea1bec95251a3825a04f401a4abf836e2afa8ccc5ff25d5422673190889e430e24790517180764bc2125c2db049542b607d92929a5f49dc6975007896e47a2801c08124293f2e2818fca8d5f1a043574f458a0a401a795c4cf25413c4639e92e282db13fc0b64ead8d2622c231ac36325ed054e31a815281ab03549214eab86ea48ba752c037240d35362888ea49a971a048da43158d1a0c526a3c1b125b51aae34086aa83a7158c905419b83a6066a6a2c3d32331045e02b81169a871c148b8409f813e400a48dc6770cfa148448d4d21809e3c4255fc0ed24e12af60fa83f095530abc8ff4a9f81de3482542c2e90ce636e253cca791a8e120423e84791a8929e653c8a85090e120c6a54a859d5612246a14a799a9a3ab2530cf451d1d29462cc856120164bcc2d44653900e2afc554865314f2265e2ce87148ca7201c55f8aa9150a194c1d68807157e10242b188df153e04e44cb88af14a225cc1e885c514c205e498386ed0731194e3298abd100e2afc79390ac9c3b387471a4a938bc63cac2d44653900e2afc5548653150b35ac5494a6985ea1a843654653900e2afc554865314d2158c09c899703ce468c54285330bce17144b988af14a1237e2e890311d02237a8d1c807157e2aa42048a7920c716748314d9785e2365a38cc83f0e3142267668026a01b05c48174ab18a6e1b2480685e2939b0dd450246539552194c55e8ab1261a29e48448a9308122a1429991a30d2e27328d1d1a3122e29428d1d089152604e44cb873710c209b49308a9ea1132ac4554859926152ac65588715157d2ade18c81fb07f1281639b8a049563196439d86ff156e29e48928a930afe4c443bc8ab0a0f33a042c64ab78e6e2aa43298abd150a14cc2f185c50e561ac634b90d08ca72adc9868a790ca62afc83c86b1215941e683c89970e7a469448b8861075a0f1452891a3153d2ade32a8ab7157d0ee638083b8a0f341e48445311882e108c1af8a92a0f341e455bc70f1e321c2455b8a510d62245a83ccaa9261a29e43298abf0b3241e2987c3cb07e54c36554859d26173c2c55f407580ea028408942598f923e9a10dc25904354c2612a82570d85270e863833907a2270a983c1790b554c163498dec9d2f1c0474b5261875a0f148d1c80114c11fc61d78fe923461fc475f4d4d9a9a3aca3a1c691061a36ca111c68f096e10d427b401584060164159803d00fa1e5400a87450e86498411141878ba6061a980c09505754bae35b8d390cfe1a1c3d052b58bfe180c154522da4d601aa8eac29f0435473e1be8f00a02f1cec80b513984f642e6175825aa02f0e0c7704f858bda2022708c3cb1f0928161fa872e907f158c2c18051089a100c0b2859086b3201c41f859906b2384450290172172245a80bc83f0b3244e2504c3c507ea255241fc83f141238461ac8a218d9e17841f3483fa2c6191c1ac90b9147a20fc4f58a2522c61cdc48b886113f228bc191870b0ac219444438a38907f28841c08843107e1cdc13689ab0bae464c608c1fd260128861ac90b88c4f1a0c95a435994421664403916306b2) (ReplayFast.packedGroup 6 0x2e7c5ce8b630fe22b523c0c92b0022196c40e87b30c3e19743c08bab175a2d9456b87f18e121fc2495cb2b0f022ca240ec6b70bfe095c31b8ed70cee284c511868703aa0f5c4ab47818022196c3c0881d17722024371884b9c6a2eba40ec1710cd91ece35b85ff0e6e26ac39681dd0b6a45ec7b880310dfa476c38f86768f0305c45d8866d8d6e17fc78785c51ae22074250936a89b70c84192835114dd017e48c880880230044379866d0e6619a426d921d0d6e4c5c5098a2300be1a1c8e487b289b70044336855f09b60e1e399838689b719b400887330abe136c5d08bab174a2e9c6fa8a0f0cfe3c2c5b2467f913a4424267838289b719b426d80110cda1ccc33480610cfe00945b5467f9e1619b2012cbc91c6200943438a1480c32cc40308b2a8cdb004437b865b0d6e19b498b91990e3a18dc2c2881c8cdb1bdc8b78ed70b66039407186370e62095c9a94669a2de16cc3c045a783b23eb21c3cb97173217b488d8a6d212625fc56a4061884a35ca012cbc91c622854012869721a22eea012c8390cf619dc1d6827d0df21d449728a748023004425080610dfe1ccc322802517262e442b087210cd242c42e285a8870742dc88585a8804b006487584c308261ccc37f808b070e2eac6fa8a0f0e4219a441c90b1075a17142d38b65122e464c945838306322e8c1fc85330049169e7f48baa870f0e1c26dc4250e6637d450b4387a1d6130c20987330dfe2f246fa8a151c622dac3908669202e245c945406180223b5c0308b9f17220aec383870917322b542ff86b704ae18da15dce35172901860088ed70cb60aec35b85ff0c6e095c336861f0cba01845958bab175a2b5c19587090fe218a45b242bb803217fc76b86b70c6e095c04581410cf2146c38e872d25f630448c940618bfe1adc31b826104ae4d9c25087a100c2109426d808d256101865e58add10962eea008c061144634e43998df500222e745068b9905763c2c5b142bb972e42dc79d8697043a088433f838714d9004651187331bea24ac511865d1ce63c4c5958bab141e0aec5b28019174e23bc79d821d04420e2c537835106de0c8419a8a0515ae0eb485c870b073200442d388868577288c5d382f72212227426a82bb216e0874110869714de19fc1c3c3870df20d42789c425142f447444e8a171f8629da739ca15179238c471fcb6b202e29d46b38f1315b938c68848533177537d637f842a9ae722745994d3980c2196c511c5ff0d6e19fa030c06114461bfc39988390cd61c82511c0610cb6284e35b8d31262d24ae5d88ba11766443444e406184fa0eb4030892b0dfe1ccc8fa868711624c5c5098b9316522d3c5364a1394262ec45118ba09427284c5118b2b169e29ba511c425113a2ccc3a88a7694272cc45a78a7492570b9c49582a1042e196c852871f262d24ae343892b0d0e1c8439292cf0ced018617380610e3e1a1c8fe406185ce018415091c1042e1adc95686ff0cb5018603089778dfe1ccc390406180c224ae37893110ced018614c83ad04fa1c8439286771a7218144958061136626dc4d88f85137124ae495875112e32cac4b4cb2f1ad62ce2495ca7d20763c6453b40618112018248ec29b213a4b12485d18102060c7a47cc8f90742478a47cc68509761ca433d477f9b3e25dc37b84bb25861dfc2df48f3975a44f45e548618e6a2182475c3d1212d23865118a1291971bf41f5c01907d522b609588829133133c5cb48958d6e46c2441c0192289197e00c822d0cbe18149a648698c0a476a40ec6b70e5519961e5901488571a1c390435d8e5e1cac1d68697072e1bac33141418bfe1adc4568678825f2e9c56b909716550336219858280c70e840cc406180320504097405f8bfe1a1c8c7867e8033033400c838b019a36f400c405d87fa10aa00cc0cd071239cc00c826b11060334031805f11c23bda00cc0190a4a23cc066805f00ba3f6c2e28953004b077c2f3402384820b2a00cc01906ba008c066806300c2017424f841706fe09ec10e80251ce619444798e350c2a24aa012ce3f0e121c1c323889880330d7401180190c8e199200cc35d0046232c00c80cd1d56191c4344019819a00641ba881d0ca248a444a401980c2017400c802504f6194412348cb915e0d76011806300ba232c24f89690c8e0d744b848cb8ca2008e7398022829b1a2c6f64023919623cc01188f911d638c42cc814c91f323e4011806300be017453c891d11c20d42011c8f9019a008c00c814903f223fe39b83f891f30e24066484f909e43442e286971355220e066888303f24b6a462cea7004d228634592c891133d443a691b290eb13fc22d40db8b46130a066c0cd06f6036a42bc6990ca5036e06d80cd070a0e3c4578d6710e9037605692e081b723cc7398889100e35ac45040cd918a037406d80cd00c6018402f888303fe04dc42b8591206e359c44448c581b6033402f805d02de04e40ff4869a01e2262332d00f10d1037606e866500be017447c88ff10ea23146b9816e918b036c030805f075a0dac45083af118a40d409b91a925b923fe47988ff0b32018c02f8b1f0b2523fe0ef888291f30374031806100be23e42c890371be923e66b588f291c31bec2c8488380be01740b7414d8e26220a06ec6450c9e195439986590dfe0374066806100ba053447f88f90bda239c13d831f0c1e))) (q (q (ReplayFast.packedGroup 6 0x5f45079229116229ba0bec01106e601c45958b65084e26cc5d19283174101c6038801106e61a2c39a88b112d205f4173903b26aa357c14242e785ce1a2c39a88b10a6a207453e45358ac2402c20b8f190a6a35ac47045358d161cd44588a7314ee433454942e78e2a2f2a0bec96906e60044252842700e2382c34587350e420b9c0be8bc3264a26ea173c019102a1ab434587350de20c448d0872b1a961abc37081dd05ce3ec2213c735062203743ff820b084e10a6154920505ce1cb2213c0190e6a3b3418888d50ffe1bc434586ad23421abc14a86e11ef21caa0bed23f0ac216645bc89b50bde4c1c0be85c51cd221448ae43878e6a1c1434586ad062236d437043839ad62eea1b9c3731e020dcc1c583730e661bfc008838317562e941c38a6f1d9a283c1108f3b084d0e1e00887331d5a283c88f8b6487070dcc0088387223a1e1c1c18bb1176e2d9c5388a11044242dc8438697176a1a1429a438387062f2450c8dbb14f50e0e2b084290706280c6dd8a648707447c4ef8d670ac21ccc4bf87330dfe290c33f83830442421c2508f3b15c22b7c342931688532dac50a8a75070642dc19284a10d2e20e41d6936508521d423c3c7330dfe3b32214c27d0d0a19ea1c3c7330dfe2cc488e8a571d9a27ec322822108510dce1b98387174a2eb43c38a6f21de3aac9148a0e8f0f2eb4477836f21dd1bae00c8786870f0dcc008838712e21bac3d98a7d0fe220766af8a1a8fe329f439b8bb90fe23c3c4f78f828fe305c40bc89bb015a256a3d9c73717aa2424382836f15ca0cac7668a1b0f662f4c34288b08f6744d43c0d22b20091bae00c83730f0224143758ae30f0f0f2c4e647818e6e136c1e589170d2e1b2c1788f868dd71c2471a8bc08d571cdc766467f9d9a27b2214cf3b16650dce008837317562d945d28bad115e2b5c2148ba91046087433f8a0f210e0324537467f975a2ea4411821d115e2b5c3498715201e2e9c12b8ba314420dec78f82f122b64d8c1624429974a2eb44578ad70d0a10a450790b70d2e14d410e80c9044229ba29acebb0c2209f42f5867888532eb44578ad725be1b6c537437380e200442148971094a0dcc5e98823043a2dbc33f8ae50a6a03241a48a7c8cff0cac1d78ebf2486401413e8179143626ec336c693015a0b22334d2310d950dce21484a509b61b6c4a383310e2a16645df882306e644a22fac89b0e21136e45784da8b5b171498344db9cd21c52252cbcb050a1c52214c42900e32ee44258d6b00e110a62b08011070e25c4342842909b616b45e885ff262e1adc33c84a104fa16a42e28731075a0e5c37584a50a6917c687a87148b5b16b438a85c78db640ea2d6c7150b322ef409b866d02f226d226dc68512e210a430f889d1e76105c10e900f17aa2dbc26d901917864c944dd813702ba462c53e85910b260dec11086f32306286c3938ecc8a6b0c940648a7c89b71a5c85b86cb14360bc406e92e1137602340bc81a688531584342842909b614d45b7870921ea1c3a29acebf04fa22bc91a8bd089b72b7c57285ff262e1adc33c84a104fa16a42e287311cd20eb438786e7072d10a62b085ed08520cac3c3442995ca1c1c71a8ada804b0b9c8e0866923e90046012865500210aee71388691a9500960088025172219045cf8b990e0e0aea0bec32b0e121bba030d00f174d00960128bb117422ee48868baf0b323872012c01102fa01840128ba9175a129c8078ba710a217144a285a8804b009483888510b8a2f4c5288bbe80c301840088429175a403c5d388510d563c9c2f885c509420eb413e85a90dda0e5a214c0110c8205f42128809113a1b8c5e88e35177905f60308011174a2f2c2b0817d178e129c7648ed30b8a21445e287070be63ea4488417d979615840be8bc510a21aac2e284a10b5105f6383817c850b41b45dd417d9c6a2eea030cb3116722cb4595842522d2402a008c42900222e4c5c8864500c10046008817d050a2e84886867e850b05f4214828520e22eac2538f390d32109e3228ba6850f43fc5d1428582fa00442148ba9173622743228bcc82fb004421484db174a2f1c5d884a70ac22f2447d88f70e663b24769817b02fa1714858869706ba19841438285177617d43f785c71b4642ec21380ef1e95136e59a8b3120e22caa214c429173e2e446b58b9486df00641b744298022136c5d08b2b11da2ea45d588e9174a129c2148b651aee3ce41418697141e26ac2e285ad02f226cc00c873711de26ac13685d90bae154c182919303f602841fc8279022510a6253893f1aee3ce420d8429050e0a1434b869b0a6a1e0476485ad0dda171481f83988f0305ec0be8f4a8a6b14d417d86ce8cff24fc5da44db80220e1c212893f00be2f4a1c3cbcb1762383c5dd4025884a227449f8bcc802300443c0802517221ecc5c980618ac20e1a012c78100221ecc03080250cfe2d945d28ba702e2021c1c580191e76087426d9361073119fe0128ba500221e043d98ba717562e84030873302e237d4507867f216e1bb434b87f10e5900963c08f0b004a109403080110f021ecc3998171103a22745b6481d884a2274921897f15bd009603080110f0205c45d88e3f1ae2128401247f1875a0e62030c0110f021ecc0308b288f671bfc90e85ff0b6a075c7b886fc8f03004432e865b0c3e1ecc40e892b0f02) (ReplayFast.packedGroup 6 0x245c96383f295bb4454396497f98222b5a1c5cbcb14ca0e2a47ec80700d7299447e80110e0625fc19c83d10ac63f1c906920f00d618cc8b9497f92fe29f44578a4294cb04fc00848fd900e23f40088b6f027e1b6c53249b78ac6280a47ec80715b2004447e890916ca2d8a47ec8fd15b200444db86db0e221b8c30784171d8e04fc5398a57250629c24dbc6db027e262a47ecad9166226dc47e8add248605c40bc902f176123f647e801116cb1c0c507932096c72dbc5e189bb166e3c325a0c303061e039a59bcb3916de0ebc5724b3381a23b72596c6b70e612cae2eb80e696530c341fa4b2396462ca426884cf1b1d2ca674484d51b252c8e6ca8e9309a63a2a58fc3cb24e624aa56fc5d725f92b6e8bd921b1e512b6609c8010939f365c804497f8db6241e6b38ae48f0f1c0c76687188a6b452c22644b3870e3df21c5c6db14e90e1e53e822114350dce1c5890686170f1487082850e6e4a5c91f830b03fa0fda142d23f139d01861e290e107022812008c01100c204be1c485d4816f0c644bf4061825e195405b812f175a190403040b78a6a02dc5b48d6b16dd02de0978655025e004405b828520760dcc5e184b3070e26ec83083490f0e3c3200cc01926a12b5e00c93688ae700642b945d580321752549c019230d2a2e00c933e94df00649af4a5180324c7a511c0192625288600c8d20943300648ca4a1780324982509c0192345246e00c891a920f00644834a0580322812507c01917dd283600c8ff0823f006408f460180321802501c019204127be00c912c939f006497f49cd80324aea4dcc019239926ce00c8f7e857f006415f41938032064a4d8c01922d9204600c8810933b0064834497f80323f324b8c019242125a600c920292b700648eb4957803248224a3c01921e1251600c8e9e860b0064182492b8032464a487c019233523ee00c91dc8d67006435948f7803238a2477c01922f123b600c89ce91d300646c243c180320f02098c01902610cde00c833691c300648b048d580322d02467c0192119230600c90dc917b006485a489b80322a2a434c0191181219600c8fc090a300647f9484b80323ed2418c019121d207600c8e4a860f006418348158032356a376c0191a810c2e00c830a8467006411940e78032039a01ac019006917c600c8ec489670dcc479905286e700442cc900f115e0dca142c0b7025e1cd40088285178629f42f883871376079c71590610a4a05c46b384b28be323cc2bf4285802204bc1428815070f006434590b3247e1cd484486f51b0244fc073854f01463c7427a840507070144227428580220e0c40a8689070e1c4c78c881d0b8a0a141e890c71e4e05c47878bb2850b2b541428ad8870f44ac37642858e263c6452885c5103902de09780b710621cd438280110be239a44578bc3211226ec0f38285066648fc1c3884b070a1e6c8398efa9097006434590b30e6a1ab48d083ad07aa243c1f2854f20950e1e345801106660e1c82d906b04fa44647868697075a4692418c0b7025e1cd43828011211220c45e189bb03ce36a2418c011025e1c1439a80b7211220563898f19103a17141b99047133a451c4dc437395b6451c5de40b7825e00442248373050a04dc40a9355016e2f0c5cf89bb094b079c04a81a8816f4d542cc89b5172a44ac04a83850f3608ec05b8d8e86e704bc008813706e620542528a1b17862e7c47989bb20fe4264761900b208e12840b8855f10622ee2252c7050e6a3c64389881d0b8a1744252900b0af21c847538bb515b21ba49a3481d8e6a21447758ade902b1cd4467437380222f2c5dd89b703ce2c7c39a83728a6b195409743739dd60dca097c0110a6a201c5d68391115e2b5c80783d1025d1e1e1d6832120dd179684081a2896706a404685e50afe15ec70585c5082e157c77584f115b212ec25984b7255d14d640385348ddb402c5d745c78c0a440a29ac5c70a6a00443c389bb178620543768bd503ce3cc43f88a1a902b26ec0f381a31c1605c48178bb88f0f1e1c00847f186660e1477f47878e2a1b6c457903b1cd217c61e88c0e8b8f17c45b74535802214d42e381370ddb40ec6b38ae50cff0ce41e893228b8f00443448e0b177114d638a81370b8d0b9e1f58dfc80230044173856b0ba2348c4288e990b191296212912b208e26c2213c56b0ba241e4691439985ee05da173c80705ce0044213867f0a6a0e642e884a50d561bb2252c6f31b3e16ec4d5878717a50e665b785d10fe212941cc46ed943615ac98185bb17a612841418d7687332eb42b59303205e16ec5e98171094217bc33086970e620eb41cc86ed0af51fc680692428f0f1a5c3c345358a6a00423d9c697207d1e1e2508f388cff004433f8535175919fe213867f17aa2f645bb88bc8cff004429a8b9f11e62f0c3f784a11a4514d64578715094b14a47344427894a2e921b9c71315b90b9e173865512e10b9e4b88f0b16622cdc4b8873300220b9c4bf86ff0e662b0c213837314ad109e8428ecd13f50dce59187331d5a27ec43290b685cf2cc44b88b2b165210943228d7282fb109444d8e3480e3174449a4011802219541b94011803200441b9868b02fa0b9c0388b2b11de2e94507923f25fe153c18e901f0d2e1ab46938ba885cf05f41b980191aea1cd491f8c1125fd05f600883730d161cd40388ba5175a)) (q (ReplayFast.packedGroup 6 0x2c5c5668aef161e05f409f8afa959b01ac36d8652958f35ac57d41878d12061a529c2ed0e59090610e892081270a041208e5f06a204ec5da406b80d6294c45780930e29294e03588af159901ae035921f00d622bc38a8a5322422c2a529c59d08120042035c06b115e294c563871481271c443838092958f1c3473487110e0e18ec5324a53827e22bc0358a4f8e221b6c3838a4e80d701ac45787110e2a1c1c049813f00d5024e0498a648edb1db457b49898e221c543838e690c8e2992035c8af158e2f1438a8ae900d61b6c4c48a4b148a294c0f38f0d21a20f9c5e3c3ad012101ae386865700d52ba62ce90a722aa2ba25e2c8af02722b3638887150dce0d245234ac7915e2b345638acf02fa44845644bc181120214164476185e236ca03ac54900e90c1e3b083072466039a5dfd205174e1cb25ddc1391b022eec5094bbd8196035c18f4bbb867e0a5c5dbc3ab251a4b725dac435066d2ec62fb8d5882e705cc1cd4bafa01223a46b649cf939e03725ccd0311d32348a49bc735126d2cae2ec8b2a92e30ddc4b84afd81d62e62456c333115924162fb890489671a2c25943879a4a0e1a2a1c0fd0a852aa60758aa8801702fc00545cd8a0217321aac0fb06a91ede07d8afc83ab03cc3db406383aa018a5d5c7371c212ea603f8d68974f0e749b1417380fe05ca3dac3a10f69283e3818a0e974b371433c4ba181464b02147c521051d2e7616a8d5092e31cf44b84945a1c225125cdc0e11a892e6601f8d18972f00ec699400b817a002a5bbc0f9253d0bbe0de82ee8b9b06f42e647418d0e499a16ec2dd0e810d5627f835495fb06f490b4145828a458a0c9d0e10325251e8708946934b404c113499f8cda453c68d47b38b8a1eca0a2d1652672167450f4093934a18f496f8137027e1904049899f070a3bfc3f88235061a1d1c82f936304f605a41f84093934a0e1477f87f115fa05141868737140a0fe49b18d4701252bf64d286410c7a04fc09b92df133f191c0088b77133e2bf25c9c693014a4132568c6f915a20cda5c8c2cb05922de618182a888a3014422849a58c7a19044d24b778e1a22bc7344a9f80fa2a7a4d2c38525022692588c5d712fd269609f89a50e2a22bc5884b6d8c8e004257ec70f0dca1c242bd8afc95a311bc31b49a5934a0dc61b89280934b0e144d284590e6e2b7c4bf43c19a4a0f024d2c647027e00445688137133f1c3c3848b6d134a250c57a8ac920ca267a568c70d21ea46442cd859d143e2fd449f84831d81269658789a520ca2b425b6cb0b13464194567483187aa0f4c4184b6b870a0cdc5b5456986fe1bec2b4856711052c7e13685d712551afe39b89ab140a0fe435f8319163d2dae47d802f110525fe39b897e915b0e144564b119622166457e4b6785ee4c02523ca4b0b32291a5b1c5c50bc52cd628a851726a52cc6555859915292c5608c816e961b17643954a8f954a16645474af98e122bb63838b1495c74b7477d4187830e17447d64ad9a62a39b256ac70921212b0e8478a9094cb2c342cc8af894af07547724a4383ba07642c946a781fa1a9a50ac04f006927ee2cd8aec93db105c83f49b782ae24120a3c335028d233e38189b687871cdc5b48c1115be24aa1e0c3850e0a0ccc3cd822d04760c2a143c601050d0e061c083c3078207f446749df88de0cda4c5ce2f06d9260e8dc806f09871aec26146b587ae1ad48d2423f847a0322117c23f045e00d2011c691004524c606880e50ab124967ff8f050ab10f261bb83c902b305641b549058bf64a4a2a3c54f0a8e039a1f4c3e909e123f606980e303fd226e2188130877f0efc83a41878ad6061a2a8d20b006915262a4855101cd01d647680e7060e01d2377d20b1135051e0a386ee915722ac2c18433142522ae2b38a12900b24d429189168ccb0ddc332401982be0062377c1330069055619e81548da30f4449245658d821afc073455d877e0dd451a438b88d6483a1c3c3331dee08b411d87050617047c0958a02850f047c37e41a7850e2e420a6c27501b902564e0836c804b1cd43568681004a4682008c3870caa0e1c39a801100d6053418583c512622e7c1c58a1b0aca26ec04a91a11da205c40d344b3863a3c1a185c4b3029b0e1c035830b00d61b440a686ef00d615740ce880514ca22ac47e90851c3629c2455ca431b7627b2402c3871e2200422aec38700d61bbc39a801114ca4b8c455855d100923f66b389de91571cd49718ac31486357c4f6414d829a01ac368c387122e0f2c39a80110e061b447c34805930642144c5414d80220e1c39a86ef11560e2c457870313da3a9c0a68ae1100a2b52455c6ef00d60e1c45588fd25f22cd41b78a57210e3aac4fd48fd915e2b0a377cb3114ca29d41c58a15064a0e1c39a80110e061c84753868b178e2e5c1418d9b26ca05c41d68f27178a1c1c48885f30942129c3778f2d176112ce5e583870022299453e8b39212a12ca462d2e30acb1c0c462438b870e1cd49718010804b009415d4387802223f4892838717aa2b8c47e8387120a1baa1c3c01111fa04fc1c58ad916c626ec5b38ae514fa0c8c1a389090e6e0e1c1c48da518220eb41e2892b16723fac0b881790aca2ee25b3c9090dd52d8e00888fd027e1c443848b6706ee2d8a5b4c3891b492b8e4578ae296cf1b6c52142c3902a0b0a5b1c7370796) (q (ReplayFast.packedGroup 6 0xe141748e1b1a8a34e46988d730bda04ac09d83eb00f2184444e821d082e0c2c699869711fa05bc0ad85cf0e3a2bdc5b5803315dd173e395872d0b16173c1ed48fd9c3623f497681610e5a49dc9b54d85827e0e14174857f9e02196a174c705047a19441748ae2844b105c2bf8c09180e08948748c0a82ff1cd4356817f23412bbe1dd8aee9ae72d744ea8c1f26522c72185c30b17d91b7e5aa86df1e764a525aacc37187230d45aa90e89ad32f9c61b8b5913a2306c5aa81791331356e6ad8b8896ab2d5461b4d5b963630dc5ac8e61147135465e88a1b21c62f4a6a2c93b12ea247c7c2896a917f25e440d88c91086247c45f894a9307260c202806e9a832bfc6048a251cc22d12529c25b2172294a4ebc98713ae275487b89d09a7334e45c44229913a08a269ecacd125e3fe42f78c3a971b2e3c5c48b8d171534e660d89d116b24ca458d4d3597062dec9928b849a671b2485b92d68b6b45ec2da87309a6334c45c44415a6961052698cb8b16e23e145bd4d218e160cac4434b43806a047c5a144bd897a346635d8676981f1d040248e2089871a1c34a867d0cf20084261417f82fe1caa011c23523fe008a5f7c039256d0ba602885f924d239ec77e811f05d12fae6d584f6881f103c2c64ad187d62b4401a4af9a65a039a26dc5d309b52bb657c871089b72bb43868647027e136a0a0c5ff0d6e1e840a0867925f634c2576c13f14cb1c54430c7110e0e1c2453247138e262bb438740258e6a1ab443080250e552f863828bd98e6a3a9a10ccbb704320a8e85092dd01c20a8c9464bd797a62e7c2538bb8971b2e3487b8a0a979330245128b4515fe39845bd4b7982222de25d5ce991f7e19da5bcd181063d2d565ac82831471250e4a191e9224d2cd65aa84f6959b2b3459d4aefa2fe09ea566cb7115e628747308bea845324fc61d422598122b345a24007844a001c1144ae3847a189a568d023070125b691b919724710a7614e83808ad304ec11a80930d221a5477f83350df62de42b44695a4ca0b12258c4b10d2a301247fd24311f72fcc0bc89c4900311bc5b5476d915e1db236fcf3b0c2630ea34ac41f08462f9a258c42108462f6a232ceb917910ba6313868311d20ba222cc705176a1a1417440af81c2033c057437f84ca2b421a7c333066e408c36f428f81c2033c18f40af863e4922030c7371c2204dc030834f027611645b581330ca21cdc608807910020dfc1478235015e11942178a0515ae0f341e78b35096213c2232c13300f21cdc608865102762dac147823507d31c1434a428f8e6e04cc1bf87051dee0fa437d86f9061a2b5c232828f0d29200622c837f1001228635d913a900328141e783cd0baa2c444bf86bb26a51b7e37c8381066d174e064825f17b9173e498849e882b2c844ec8c2310022d821f4c0c902660dfc3238aee870f3ce48548660870312e43cb434f8cae04ca185c42518150a3e21784b1082904ce1bf813302d209dc47f428181ea2e5a119cbf5083e2f820e7c42108462f5a099c13706fe36f4099833123a20dfc0e7896d02c245020e7c1cf026608fc32d41cf86e204ce09988a1039d04ce2e781cf026608cc441828106160a3a140c01b010a022c692808f09e20a047b7428f9d320c2418690a3051e08f411d8f6f09e24d043fc428f9d320dfc1a8828f07020fa2185c23308e239bc119847106fe0c2418c830d01ce428c8ab8387039e08cc38286fb0df20e048fe84f10c5a174c7d5423388b208cc185873d06fe25b418d8aef045a08ec0b0811f0b210c2e22c8233039e04ec5b58ae3051f0dfc4bd865a846708cc116823b0e0a0d3c185423386fe0d4437d8bd88267073c1bf84590265073e5d590170dbe073c135845906fe0d4419a813b11f611b44bf41cf851e11640e7837f0cb608cc5eccb110b190a3e36f81cf06fe2f6422c830904d60984147835102762b422e9c5d324292f660e7813f0aa60dfc31e8449028d1b7e0e785cf8b9e1b7c571c23d0cb51b7e22c837f06a209ec37d83350cb642e496983f102762dac72286af880645422e7c4590e0a173c027834f045a0c2a2e7c37f06a209ec37d862f22a223fa0e7c31b039d0e06028916a839f0dfc0e791d1066205748a041cf8e7a0dfc1fc81fd039e496414241cf8e7a0fe40fe83f3039e349419983810f3604ec0b08bd90b9e11b45b545cf8e7a164c43585230b9e1abc36f8ae297b337c42aa8592972b133c5ca4287a0ba0a1a5e6ce991b9621ba5e5c031089d148629089aa97932f545cf853317852bee5748afa828f051c0084bc594f200425dac08b09722daa58bd2a31f5e03ac6ca4b0f8df219e257dce911c7234f257bc6790cf6022c1f54aef86a20cd42194a6181da3d1a180ce1f1af60ac4721406781ea0c047d280668ad31a442b4497b8d1e10d472248838a2639ba2b4c13b0f361c140498023058a02c406892a488ef03cc0f84433a2720fca0a3ca6108ee25ec69d41338ad2160c2198133028e220a574cae91a7611f469b4ae98902385a570c4410aa50056101801504992b361418a248a5f14bc5f644779d0e11dc69a4ac7821e1562527c2e30d8518067b486011361274e06e87ff201235b4105808900a610144dc88f70316274a035ca4f115e01ac5878d6b15f61c542ce840915c1293e457806b161e293c09f8ac6949f22bc527806b115e) (ReplayFast.packedGroup 6 0x8c44e841706be05ca0bec8a10f5d05ce79d821f113a106c02085990b2a05f4523885521a242ec195869f0d420ab417c81728867297c4058a5887f30fe4914900f14650fe6011908a87d31c541bf831b0712195c20680110b3a166c1f48971106e203448688b7100624f4454892887d31c541bf83e90b3a08921f4c3f924520fa21fcc0230fe10b0e1c48c1116d20fe41e78adf05850b6e18683890cb601e4219801f05b505f64c7817d13190b6e186838904f60b6c1dd80b1058a1c74608480ba222227218ac3151a8e342a400c64715850b0e43482c28fe32b54388473d86320c2469780e68467182c119460386f647822b3c60723a9086e301821a897b181425e429d8c0a0a72259c73d09650e063028380819b159c06646bf92aa1afa3d7c38912fd1dfe1c48b108e8303ec7c946df8bee26da32fc8f90efd18260fe83f08ba711ec67f45cf984a30cc8688be48b2b165454345a78e221c1c5574595955605f454a457fa07a194a2b9ca83084a2a42119c4210021073e0e7823286ff18f41bf45398a7238da2b4c5d7168114e659584f187ae09548ad44db91163ba434b91ae86ff1c5432880230db61c44383837e8583012416044c380461c5438887070db62b0a22cc3392645115e0fc83f888a7066c4c543778ac648349079173086e160a0b3c37702cd086e19d821a850f0a1c01a86fb08de16520b3c27b06ee0fc40b3899288531c0474244158e6e37b2209c49b162a492a207c3c523410fa645789f2879b14c48768a7287832aac2ce8a7a870b2a042ce8a6c86ff29dc2ce8aa686e3056c4a943518ba225521a7c29b17490cde92e8dae866b0b4c1ef87ae86671d040268e2085d3128434b886e85831a5496c80d10551025604a83a6854f0a645d242a391aa13e211fc62b10d508f6015802d0c1108ee2c5849e846b1e7c116c9c10b1d08a65f38c1b094e30da10cc20f058105fe35e86bb01cd051e58c8b0b109e2baa0a0d001085104ee39b83cd233d04de13e84a100dd04ae25d91e30b7e1bdc3918538815f23542784093985627440f38b8880c32ff42128be28047008c1e080230c8a008c1b880230e0a01842b58d8d0ba204ec095858d13be280a030c13709b6008c030813f012618f469c81410c8e05fc0574141870a3bfc011863d0c8204ec35b868708ae4c5c5b58bb5080a11bc323837f0aa6051a049c4db00c2008c0a0813f012634e45e4864702fd050609d802300c217fc35b81411a2e200431b417f92860042057c2e91689024e31e8023a23a04dc01187f100460ccc6928705115a171c8818dab1a460862011c1370046024c39a8ead0ba6024c0308be1015e136c32686571ab62f240088423045102be0498b470045024e1c2802309b6018405792df046a3bfc34983210df20cd4405813f012604ec5b590071a721a4c0bf823d1ae6227420b822d0846004403c8467220a127c25c91bb172108b647f8afe82ff2d745628b45169217b43858f80815f0e1401184db0e0a04fc05783310a522f7409d8253025608fc0bf8a9315a217ac5138b5482ff206c49d88c912964c944af40af804604ec151813b004604fc26d8061070a05fc11d821d082a0a9c37d86f9066a11645c68d5b1a8235cc44e84170846004403c80af0e3a4afc8c6822d094220cc51f42a780c2136c011838502fe44a411d423d9a6a26ba0bfc4db027e018411e86510d1e384c37c861d12f6105c0bf82a70196035c93988a51086239418f83af10b90ba657f88ff16f50a9e5a28b5308a62ce2151d0071b1a2daa11dc23b22622e2211dcd7304763cec4e8423b9ae63cec5ac8b1b2652306a116c4db004642dc6b9869906a20d3c4eb8b5f18424a0c617417f8d1e1be419b84450c39008e09b838500461e6c11d8d25045a05fc2b9823d06661c1437e85d10546103c30442a38ba208ec1998d250e0a3d9c32f429586b228da0bfc38500461e6c1168d2504760ccc77f82a30e0a171c5b540c9896223ca011ce1b070a032477f8335004605fc39a8bbf24c505fe1c28f0100460e14064813f0ad24b7c77f83350df608d426d8d450cb601e409d8b6b08ce16342eb85d9168209ec1dd8a530e3a1a52011c38501923bfc37c86fb046a4b7c03086870986202c1dd829502fe008c174865b00f204ec5b5827b08ce0a9a174c7331161008e343880b070a3bfc37c86fb0ca22b8c0118bab054f0c3c595858c8193018438280c90e6a48fc01282a70ba215ac3978a570b7e3a047fe84130b2a350c2d342a78192195c06484db0e0a009432a88bf054e0e14198864d00c235a400883e91e3e04ec1298a930bd60ba21f4cb8b1ff22dc2174c92f17c626f459d928317bd0a9e03084db0192195438280250c9a35a469e82258cae0042064c0c90e66193c17483e881930ba426d813f044a1b7c10e80c909b60ba41128061027e2d545c68d41159a109470d889d1ae50896328865b047e386c911823d00c2136c174813f0afe0e1445f813b025620445b58033054e089430e871d015e09dc20a8d511d72173c76081448b9f35e44c39065146d08962b685530afe100c112859102c610545748d508aff2dc45c28b7b21862dba057ca53015e09ec7d685d7149e3f3c39642e9870a018438282e90662171c2bf813b02563c7c8f082531a3e00d22bfc38505d208fc2bf42e980c2136c09f8d850cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d745c5886d1ace0eb422c8b1c80eb1cd403a83b9186901d60118abb13262d7403a91a107a2262a03ac99316ba257489f8735118a301c4ba8c3b004e1a3418890d9057e034c03a830717a20874720495d93262d7439a86f512ba267e37c91a1073a352a436c3e105e221b406e4995875a1cbc39685c50d2e179c1ef86cc9327008c7c48aba931f08e433646258d2623543128bae931b23546b6498980462aec4c4898b9ace2c724c4c9750dd526064a686628c931924008497f8b6e476a4bdca6715560bdc4f2497187261dfa351c6a3095902de05b8af88be30ce46c086ea83f727bc0fd80e68287050c2f849678e1a259a3bcc7010e6e1de24b3c1392075256e44d8bd5002218f48078bce90b30f4486390c50da20624447885912870a7c14b8026927b08e4013488f888a189c5a848598d1e204442c88f6869f182c00843338d2217e43a5829b0c4e0d3c961833286f30de4447491d86fa28d2121c243046200d248dc6fd041e04944dc490d80b6020c282876891ff0b4473848fd8232101c51048f9810a022c27a48f38b0a39fa427c20b0046091a3cfc93f1046105c10e899e8cd337e437c92c48c27109482944bb8d3219a21e4c701079217e414d8891070223046fc928d0f3e1bf21a5c22100462952115c563019a487c2c1920b1856105c0118aad025a12ec4e5822b043a0d2a25dc12d0ac6160c20b921f1856482c066895f006a008c556884f12be285c3368299097508ae0ce822a8697184c1a58323162508ae2b18023155a160c20b921f185608ac427cfc3146d08ae2b1812d12be160c20b921f185608ac25dc93f185d08ae34985632416160c1f5822b109e12ea309c95f1446184c61748bf8b0a083a45ac4d51db63e9a458c0d1019e0f6a456c0ef266522a627e84cf1cd5229631e9172873f0e7c7b8489b8c9e0042445c03b00d21fdc0798e0290d700745e54867861a08e406e48618ff218da10dc2970435217e37b885f0be1217610787f090ab483c2338a1290a709f4874484f87920d3a25dc4bb21c920b62f98662901b146448d480b880608ba402c435088a23821f2c2f107c9200e59a85528cbf18140c483eb142e029c710452f8286197a25cc4b91a3511962328c310a5e2f523f8d0010d291ee619c83d11b7d1ebe386903b1fb22b0a3d0c04f048d151e4558146823f05740948135006a047c23385908a730cec974405d8f7201721ecc089010a0b1a1b4c29724250a1e1ec854682b3095c0ae836906761bd48d3815522b63b2c0ac83d7050e2e4c29c847101cd0a1e11b8a17050e11bc8f9470f84ee09c406e444f803600b4227918c82e71cd4356817323421cac0ee854682b30f640ac469f81124baa32fc89b12b518960548e648ba70a6433645cf897200d22b9c24102720fa2095c68502563b542b9412b831a04aa10fc023043d169e39b8b1f0e55165680c8f9d053e00d22b9c4bb22a5159e2e98d04843f087c12084578e6e0c34219421f88ae090438a922902721cdc38681450866087c43044578e2a09044578139148d10ce1c4845687f30fe447b422b8d0a0d7c4558a8b04560a9a052c6850536388405580a5070202144608947251a20c40bf84b50cf50be6190821d05f1106e2f6909287f30a7c4a3424180461b6c1f482410c161c4438484091496265c00843e98e1a1c44384898887971f2c75e43c989764b1448e86f70cbd0f1e018819682fb1cdc0be42418482051a18ac38b00210b0639a817282cf0cfc2b3414780461b6c160814700d60c540b3837f154a169c38a859d071629d2160c6db05810e165e386c885830c541c2816706fe2a9443387150b3a0b0453a438582ce0dfc4578a4c862b059c1bf86db151e1c52160d20f027a119c0968a2284930b045c841738d0238220b3c023049205cc36d8a810e221c54383816715050be66df8f151e11092601185f5082e0d7c36d85f50e2208cc38386470ae505ce12480230db605ca124c37f0bea108400886db0046191c3f84173915e29120b3c3850b320e2c53f4147849204ec1bf81730c82051c12b83cb122e20141e481670d2e0bc418c86cb12ce039a0a3c14704920dfc0b9864700220b0e2ce90a6828f09241bf81730c821c3c384814684930dfc0b982c30e2a0be41bf8eab122e1a5c1c485d5100a24d41e585cf0e0e0924178831906121b2c4b38b2a84931a5c1c4816707e24b4c12482550f424c240fe8625141a47aa17cc31b0cae25c4008859d12a10b0e1bf8aed02e705cc16182db86ea095c1e5915a858705cc09d873705b60c3416142db82e60e242ea808f0e6e2b7c3d7421f80f20e2439b8adf15b21cf20b9c70d02e6087c1bf87371d560b6a10fc389062905ce1f483f902e60be410f8dbb126a20b41e3421f922e1a5c1c485d50796106c11090d1043e28ea20dd0d11efa3cec5ad42f987f205cc38a8599245222bc4f8880b13ed05ce1fc838907d2008c0b983cb126a245c34b82f910a60f1e1e3815d1e422caa17cd0d11572087e38385ed0c4a09248ad417380460dfc38a83f90b3a004403c859907120fa439b817313c22a0c4298a8714fe43dc381812d15b2158c32985d5027a2284465873d0686084c13d417387121754011873702e6276c4c089dd13d2386c29989e30d9205e434b88b51fd505ce0118599086605cc5618995157214cc888889282e7) (ReplayFast.packedGroup 6 0x3a403e80771b4e015c0e3854a80ef025c72a8e590a02143c07480d301a2032c03b8dff020e377c6958e49006e01a46f2875709aa1f6472785430ba7355c72d45899a5600dc04b8e550a02143c92240779cb206f403e80971caa140428780e900ee152e3f68e790f9e168c29e84cd09a2152a03bc50f00aa34ac03b88f08a1f025c72a80d3196a11d472b8489090611f46958e4f1ca2042407f81070806355c7248d7b1bfe396c36385e105aa197c72c850f037a39fc2e9858900ae369a32fc0971caa395c2448d2b0212392423e8e510906393c6ab8e5b05aa140c0838dff0bc203fc6bd807d0d8e03a4067858b1b4e015c0dc85411e921344315c4d31ca5143e04b8e551cae120c72784891a56011c23e8e510806355c28787308ba7025c72a850100fa03a42a08e79099a13442d1854b9dae394a28cc7e30b99143e06780d1019623044709352869f10143bb84c5089a390c32e861b1ebe387a0f0ce9b04e2387a04bc105021635ec6958daf03c2396c0858d2b012e0d3c72b44459fee373a1a7c4870902393c11acd571ca1088e3948e4c812f395c3a7875b0e9a1efc0f08e5b021634ac0828d7b006e043c6ff81111c9203a40678235069e394411184971c9e142c72c84d3012e3f7c55482ab0889134e0ce819f1b9e046c7dc422383c2396c29286d30445111670f8a851c850d3e0f08e5b081649c211ace531f9239442488e531f92394472981e11cb6042c69581051af6355c727834f1e49078672b82351c9e044472482d5021634ac02a81051af600dc03e810f1bfe03a424392a70e9a078472c850f037a1fb20f0c0e90222042c0828d7b021e37fc11a8e4f1a5600dc24392a703c21d4c3c5874f0eb63dcc02a8e4901a6034465a84451b9e067c0db8afd1552026404b81eb1b82394c72184cd05560f7c28685b31fda3934728839d0816124473f44458e9e1d6c3a682351c9e044472482d5021634ac02a81051af600dc03e810f1bfe03a42228b770fda39340dc8da7024212e42698e530b6e46f40cd819d15520e8472144b981360264157819d1fee390a222c0e90222042c0828d7b021e37fc11a8e4f03c2032c65a850d0a123944729840b1b0e153474c85850c56300c51041e18eaa1ec43a7875b1ee6392416a8d2b00aa387c74d8fdf0566134c0ce819f05fa394c6e781e1023637046a9850f1cb108d60888e4905aa042c6958055020a35ec01b807d021e37fc0748cb5046a39442868e5709024a9c3a6874f0eaa1efc3f6875b0f6206f40db81b91cb2373c6d384451c3e3f7c1598eb0888b0484065858708b60fec51042358916100c24981111c920b540858d2b020a35ec01b807d021e37fc11a858b1b4e11142848e5309be154c31c909a888b06e40748f9a846b042c695810f1bfe395c0888e4905aa01540828d7b00fa03a40678e590bba143c0de8f491cf206740cf85a3046a373a183c64517ed0b7e50686ed1ad90afe0ae87ae852302a422284f684471b244ad41a9891237920a6c98f029a1b5c08d81a9010e02b43808291048610d41118d1b1b560e8c4e48f708523053436b811b0352021c06e82bf16a22044965843504ee00d414b8290857f037416f814d0dae046c0d48701031a15ac9524291833609d40b7414d8e0205342fc8c03035306a42fc889124d2090c2e98034835310d425c414d82c207dc0568691029a13d4804843511f204a4121866d184e2ebc1488a0d03e6037443285190b250536327814d0e1e06a20a6c239029906a6326843b057e07dc0568691060e06a406e82610ca2200c4028f1e871b08e45c841a990ce01ac326843b057e07cc05684cd05560c1c33680dd05be1fe4130863d00ea255c0d48d3f066e36620d4c767066e06a2183c12904850afe21a85fb265d06a66c886211af501d60118abb00ea26245c589d5185a079c4c98b5d1e1a359c0d183ad163a05c4703412b862606a203ac99316ba0afc4c48b8b00ea30f451e82f7025630d40118abb229a152c1f0827d075a258215fc12b186a0afc18389bf18750c1e18380ad057e26244c98b5d17160a6c1c08f8d1c420bc402983e1075a251a183c30718762fa415f84170cbd0c1e6168075187a2fa415f841700460c1c55d42bf80462aec03a8c3d185a0afc5f4838d0cce30ec183c7ef060e414c6034667857e0e345f4865f80ea30f4616899316ba25d433392c50cbe19a2333c4a10fdd0afe01182bf15750ee62f7879e871b04ac61a835f205104ae6168075187a1d845f485330772264c5ae812b004e0e3413e8c3b0cce1a2460f4667894e443c98586668ec30ee44c98b5d12ea008c55d885913150ee64c98b5d025624f21c6c99316ba04ac013802315760e34336821d218a39f458e438d93120ee45c5904307190ee64c98b5d0256009c3488760871b2fa403a899316ba04ac0138c3d187630b446683a507522aec37c8339031a2c7460f8e7d094e4bdc3f7412b80ea30f44c48c2d13262d745c5874b147a0bdc09591b90d2e0e3487e8be8871b04ac8dc869713262d743a58a3d00ea30f44c48b8b12820e043929101128e1494613412b84fa264c5ae829f13122e2c03a8c3d0e9628f417b85f90e0225d41c68be9025642dc15a8697043a4064447899c871b01d461e899316ba1d2c51e8989171642f4616430793262d7425084a7071a307a15fc9891326)) (q (ReplayFast.packedGroup 6 0x39240238d2b0a1e014c6b741ef8196034c02680d1030237fc4288e49008e34ac28780971caa133426884d51ca6393c573865d03de396c28182d50d8e3a943a687eb0d4907be266804d012e39542688e530b6632d46bf4181808e34ac01b8e57009a143c04b8e550bc24a9c3a787530eae1d6c3c587d9157e373c0c08e4f03de1334268846083df143c04b8e5501d2033c04c853d09fa18aa0c0c0471a56395c01b850f254e1d5c3ec874f0eb6025c72a85e1009a033c07888a90c55011e72b804d0a1e025c72a80e9019e03fc0838d7b1bfe17840238e4f09aa06040ce819f1b9e134c96e8e530b4613f41e584aa830303fc6bd80971caa011c72784d51cae041c6ff85e10a1e03a4078875f0ec61e2c3ec853d018a38b2023c0471ca201340698cb50806123c479404781fe35ec03e81071bfe04247248e57009a025c72a80e9019632d42e58e4f008e0d3c26684d11ca610142d98ae723f225fc2d18dcf033e06dc0f78181022a232a0f7c4ff00b617843c18f570ef61f643b58785215a0bd40f7434f812e395427f81071bfe395c026850f06aa1f4c3e887c30f9a1d6c7f280ff1af6041c6ff80e9019e02641a7819d033e168c318d2dd1b9d172e0838dff01fe35ec04b8e5509aa0d543e987c32389078604b8e5509aa0424724850f0b96396c7e587d10eb607822e5c05b012e395427f84d50446041c6ff81091c9201f45bb875903c114667248e1f0cce3e3c74d44c59b9e11868fd8e52869f03a406780991e8a18aa145c0ff1a56394428780e9007601a43a680971caa1efc0b6404d812e395472c804d00c7176c72b405385560acc1578e1f1c86014c3b0404d9cb2018c728804d1af60d3c6ff8107024216247294121820e34ac01b8461012e3954280850f1bca043472481071a56025c72a85010a1e034c26684d50ba6393c7218405098a1974090870f0f45048615782cf00b60a2c7af82011c3e26e438788ad0386071c6e781211b4d0d3e230807d00b6025c72a85010a1e03a406981bd0a320bbc3b48f950f9e12e47b6853d1a56133426884d50212394c7278e49008e126c1a7451988c2025c72a85010a1e146469581091c920b4c1678e4d1c86172c3e987d10f861d6c31891c31ca518c604b8e5501d2034433985d31d36387c1058db90f8e0aac1d086310139174e26684d50eee101472745cb8a1e025c72a80e9196a14f426684d10cde394a28cc1bd012e3954280850f01d2034c25c87d30fca14f426684d109aa394c72792a91b8512e601b850f1ee64a9a230c05b012e3954280850f01d2396c25c8e49021a37fc28c8e530802134429e87d70fa61f4423087cd0d45146672d84b91c9204240868dff00b6143c04b8e550ba6172c6f385190f9d172e25c8e49021a37fc0de80971caa140428780e901a61a8445a8e4f08c21f4c3f2853d0b9613342d18dc288c3143c3e184608ba734ac01b8dff00fa025c72a850f05de1d3495344b980fa016c04b8e550a02143c07480d3196a0b5436385430e821f4c3e887cf1bfe3dcc3ad87ed257a3cdc0838667038e39346e78d2b0b12369c01b8e53024212e426684d51c9e486410789b8809b018c7288e590ba6394c07f8d2b012e395472c850f0cbe0134727465f8a0200ec8a4404d9ca610040808dff037a040c724805b012e3954280850f01d201347219011266501360268e5301fe025c72a865f0cce0af43b0c61b109d199e6958bef1c3d197e20080971caa14042878ea88ba704046ff81bd0206392402d80971caa140428780e90ba61d343ab8f730f7e1f64999865f0a7a150c72183fb099a1ddc72d45d3820237fc0de81031c92016c04b8e550a02143c0748cb50ba614f42a184cd1cb619bc72193330cce1f0c32f466f9b561dda333c1011bfe03fc695850f00130024953465f8a1e025c72a850108b5174e0808dff00b6025c72a85010a1e1f4c3e787c30ba640e417745d3820639240698cb505aa0b3c72d8e430ce6174c6d584c48ba703fc69580970cce3952031c0971caa3964280865f00c6394c20585d31af603fc0818d2b1c920b54167854b1cb6390c3e987771ee6199e27286668ba7396432f80631ca6025c72a85010cde1d743b18f730fb2152c724810d0212174c695466f9cb2197c0318e530816032c3378d2b0212392416a82cf1cb6390c3bb8673099a3be474d8e1f12c6082c50a466f80c6394c04b8e550a021d84724810d0cdd1d86287854b0fa61c3e7b98ea48cdf018c72980c3012e3954280850f01d2174c3a687570fc61f649554631833e373a2e9cdff006e143c9534063812e3954280850f0ba61f4c3e88f730f9a1d6c0318e49020604340848d7b1bfe34ac01b92a680c7143c04b8e55196a0b4c16a82cf1c9a396c721866f1af6134474d8e1f0416018c72780531d4a18c46954063895603c42d185a5033a018c6e7463181a6032c201848f006a11cc3188c028cdf03fc6958e5b012e39546ab86678fee393a2e9c50f012e3954074853d09a2133c6bd8e4f0206392416a85d28cbf025c72a8e590a02143c03b8d7b01fe040c0808d2b1c92197c2a1854b1cb6394c6ab88a91c9d197e6958dff012e395428780e90cbd152e28780971caa03a429e84cd0a95197e02a87d30f9e3dcc177800300d1152e76b850f012e395465a85431cb619bc5784077812e395472c85010a1e) (ReplayFast.packedGroup 6 0x11f42ba859f02c61eec6b18d2a80bb04e4026931b1ca2102423a8e571caa15d400092d91af601747278431093634ac6b180631dda1eec729859f0bc2176c6ff8e5912fe025e6e781611f32369a02ec16d007e135402e404d86be125c02640779a8e35ea026c077196a013203bc00100ee3944289835f087234b4249407786be395c27484df1af6394c04b816300ed025e26f8e530a0a13a46be8d7b012e016c2668dff1b4e06e4076812d027205bc13882771c3e392401e8e9b05661d743ac8ea11ec22ddc1678f991c9a1114721409d9f32373a04bce5706be13a426f8d7b1ca605a403bcd2b00c71204029c4010a0a3aa4752404d9b6a154a023c4d10a7900060008d7b01fe34ac02a81031c92013472c80631bfe06f404b8e550bbe014c28080470a1e03a4067809d1c8601dc1558fa3066a1d343a987571c9a1e2c3ec839f03e2379c6e782f51e6d027602a81bd0a024ccc7b98fa280ef00046bd80ff1a5601540818e49009a39640318dff037a025c72a85df0a02011c37c86fb01d2034465a8217054228241ce8dcf1c9a01fc1ef91f08003013472c80631bfe025c72a85df0a02143c074807d00ee14f43e887cf0faa1d6c3c580c30f6e0264000803d006e0bbc70f8d2b04d23924179809c8187018c6ff8053019e06740cf863080ef025c72a84d51c9e014c04b8e5501a613342688dc31ca5018e029804d1cb242bc6e781c3008e018c10680cf01a2034c40a8d7b00fa041c6958037021a392404b8e55009a3964280850f1d4a2c5c3a782d305aa0b3c3ad8e4d1cb6390c5d3839d054219cc15593591ca5018e06780d101a620546bd807d020e34ac01b810d1c92025c72a804d1cb2140428780e91c3e3a9458b82b30e9e0b54167875b1cb6390c9ac809b0ba6394a029c04d008e1bec2d185bd00a6067404b8e55009a39642808047019e049494381951c9a0e8c0e48e4300c635ec07f8103020234ac7248dff2006177c1ef878b08ed018e0238053033a4a1c7268125019e06541d18e43009a39640e480971caa140407480631c9204340848dff1a56015425c929c80c7011c029819d024a033c0ca83a31c8602049438e4d05b2013472c81c9012e395407480631a56041c6ff85df018a0f7c0f84063812e39540268e590a02143c01b92a280a7025c72a804d1cb2018c0298dff020e05446bd804d1cb2070406180770b1239440908e528383025c72a850f009a396428081511af6014c6ff81071a56172438787e480a7025c72a804d1cb214040748052818b013472c81bd012e39542ef85010189054604b8e55009a396428080e9020237fc029c5df00a503163c287e30b91014e0de85c90fd21e340f6404d808e025c72a804d1c9e014c69587f70e9a1d4c3ab87bf1eb61f2c3c587d902da39442c58e571b4e05447cc8e4d1b9e071409280c51bfe03c685785a30b6e12ac72940c58bc23fd4454819d1aa6394a029c04d1c9e011c28780971caa03a4067810901fe041c0298e491af637fc728807d09aa162c72b8da70bc2015c0dc8b9d1cb60114062875d0ebe3d843ee878b1f32167c36a8dcf0aea067463f9058818b025c72a8cb501e21e940ce819f05560abc6e78e430f6a4092029c04d1c9e03fc0f08d7a809b025c72a804d0a0613fc11a8e5a809b395c0268053008e1bec28780971caa04240838e491bfe17840b185910806123c8b9861f0e521a9c72d4053809a011c28780971caa033c69580531bfe17840e08da70246162c72880511ac61e2c3dd859f0aea07dc0db80c483ef38b40ce81ef804605220e0c0531bfe143c0a88eed03031d4c7d14151808e3e647d98dce80a7011c28780d3019e034440a8d7b1d4a1d343df8f5b00a6369c7cc80c59f22373a029c0470df2143c04b8e5501a60d842c58e5103fa07dc43a91c325da1ca41fd8e53073a40c47f1404d808e1be437d850f012e395406980d1019632d472680531af601346ff810710a234ac72482d3018a07040e28dcf1b4e162c7288ea50e9a1efc43a91c307f6394c4bf891b099a1462062cd2b006e01f428780e91f5d013672681df009a34ac08483f11cae013469581091c920f7c16981bb00a635ec04b8e550bc201f446b8a60809b06ec0298d7b00fa011c28780971caa03a402a80371cae178402692a70e9a1d4c7ad87ed0f160b641da8abf1fea05446e7819d1b4e0e8c68e4053812e395407f8103020234ac7248dff07be06ec3b88e56809b17847dd92a6808f143c04b8e5501d2013472b80471a56014c6bd8103020239246ff85e1018a393c111818103de4a9c726875307be06ec8f74223996a140c27f84fd1cb63944729858509ca35fa0f7c0531af6395c0238d2b020237fc04b8e550bc2040c724804d0302378c36387291cb506060628e4f00a635ec0808dff008e34ac02680971caa032c65a80050072387c0c08e5103aa369c2c388fc8303014c6bd81011bfe011c695804d0a1e03a42c58da703723f52062ce57008e34ac0298d7b020237fc04b8e550bc2040c724804d0a1e0a2c44587530eae1e2c3ec85431152396c729854b018a11dc1ef822280a7014c72781ef0196034c02680d1030237fc4288e49008e34ac72b850f012e39547528d6f0e9a1d5c15582b3055e1f2c3ec8e1f1c863cd46dc8e5b0cba19cc7958e5280a707bc06580d3009a03440c08dff10a2))) (q (q (ReplayFast.packedGroup 6 0x125c004401380a635ea002ce551cae004c2f08dff02c2369c72a8e57002617846ff80051cb2015c727800908ea0174728849b1a5603fc6b185a31dda3e646e785b71ca61f0402984cd00ed011e29180e68027015c7278e550012011c0b08da7002613fc2468e508027011c0028e5900ae393c0288e55001211d40268001196a01747288013038a06fc7268dcf023606ac85787f520aa354c82c85a30f360fb472984ed0f8213446bd405d80ae393c24680088027395c72a800908ea3bc4009874d00ba1f9c695405d80ae393c24d8008808f002403c804680271efc7ad845b0026053a023ce551bfe03ec0028e5900ae393c00484751a56017404b8d7b1d4a018c0b7875703b61f642698e5309fa011a04bc0fb00024b6426684e51ca613f4146405d9a5639546ff80051cb2015c727800908ea0674031805d1af5018e07d80371d4a1d3c3a9875b0f1602647e98abf099a131202ec19d1a56395c72a81af1b9e06dc27540059cae395402e819d000a369c0b18d2b012e018c6ff4097800a0472031c1bd09d5001602e819d1caa140472b85db001211d40e3809d1a56018c7ad8097029e37fc0028f74813b052c2e280571c9e0274004405d9caa140472b85db0b8a015c727800900ba37fc0b08da7012e018c695809d891e164a031c47500c5025e0e38f5b0fc63e642e48dcf0b4642ba031c0f70e9a3e8202ec00900ba077c410405d80ae393c02681190201015e72b8e55001211d404b8e590bb6140402e8dff00c6369c0b18d2b0fee45c43ab819d0fb2015c73540638a02176c2e680fb0fbe1fa43ea878d0a7a018c36a405d9caa025c72c85011cae176c0b08da700ba071c6e790af0b4617240b487e51a563dcc3fb405d9caa05846d380091f3201747768e510ea61fdc24a8d2a812f025c6ff81690012105c04b8dff018a369c72a8d2b0fee1d347ad87cb01e2027204bc4170012025c6d380c582c608ea04bc009012e030e03c8d2a812f052c0ef806502dd018e0ce805680bb3bbc0b640578002133426a92d91af5002602680091cae008c81d83491ace0c8478f8e6880133b8439c8e570012393c02b80011dbe3954241889a80af1c3472b80091c9e013472c8ee10e3a1ce439d80571a5605a40b182711bfe164c2c78ee30c3a177432282450ada3a648c58e551ca6073c0d3912b1131015e72c8e570012393c000803b090e015c6ff805d0bb63954401934103623f9a02ece571cb20024727803b090e015c6ff85a102c21f6c6d393351eb6031202bc5dd0fc24a9a004c0c300ae394402680011cae041c6958481021213340768eed00c6395427f800901ee37fc02e87c30f921f4c3ab853d1d4a176c6bd8e5903624a440e8813303fd017606180571ca2014402680012386116c72983fb09c623a41c185fd00ba025a08ec1611b4d002627f848106aa1f4c3e18f730012116a031c4e909be35ec0318e528213015c7288481009a00048ce84051ca6018c8e18d7b0f8a351c6aa81af0f1637fc0ce8dcf237e06dc72c8e2d0aaa3952083ce570186015c7288051009a00040b481631bfe008c6d38593037205240ce8107233a15542028e551ca611f47168f552385041e028804d0186008c0a4819d0372395c02b8e51099a041c72a8355210638b2083c001196a362476f40ed8ea612046b18ea51caa13a46bd40c3809a03b4435405780a2013465a8f6f0806112c26680c31b9e015c080802f022a047408c8da7020e17dc82e4107837e100c74c847322e63efc5e68e5301ca13ec72c8f990b4a1dcc3be87cd030612bc1c882a909e50406011924a80af0134028840308963dbc02b802b005210ec31c8ddc80af015c02680511ede03b630b8cb51805015e02680511ede100c225814d0186373c03f84cd006a395c6ab8e5b01da05a40b182771bfe193c32688a51b4e39240a282451cb2015c16a83bd1ca903b64058d571cb6387c72b8201080613343058d2b007203b4326863d114a220c74c8e591caa141c2ed81a881db34ac70f84cd1c9248943c887571af61f642748f351ca9030e02680511ede021c08d88110806112c34780c3035e18f493640c380a23dbc201844b0d1e008c9a4405d823606ac82a8133269101362ba804d1caa395c02e80c31ca204046d38107021234ac076813902de26d40ef859f0fb61eec7ad87531f323a940d040ed8186394407684030b02013472a81091a5603dc72b805d0202369c0838cb50bc2176c6ff8e5922e604846e78f991dda1d4c75284991af6387c04288bf1425048602880870356046c45e902481db0424695804d1caa395c0618e510202369c08385751c9e3b1c3fb874d1eb604842f080ec824347b43fb4109809a395472b805d018639440808da7020e015c0b48dff01f617840dc88f50242393c084840b019a2e547294121809a395472b805d018639440808da7020e05a46ff85e111ea06e407d80570806042613b901d1c92396c2a1850305aa1d22083c0570002120c2448e4f1a5609c413b8d5702d2387c7248e5b027237fc07e850305aa1b1c2f081b9153e35ec6aa84cd09ca15040418e528203058c6958e57009a395424480c31ca215d42c58e590bb6167c0b087bb030237fa061ce57009a395408080c30bc205846ff41018ac611542c840ff9ac6075477680ed9bfe03167cc90af1b9d030e72b804d1caa) (ReplayFast.packedGroup 6 0xe0473183eb0d0a251c3928678823b1a1c08e41c58c9a004200cc01d0031070e1bd84f08013121c00441bd821e15520d8c37b0a71025e04b8ac083571ae495c41a9a31a0a8a0d3c687054d049e09385b483430acc8334195a37203b613e8eba81bf00e444488fe80bf073c02f8aad01be087c552842901d9037e55680df0ca6068402f411d925e10842f584da81bf037c0d4805e81bf037c552811d155a18f4845411d8362037e02f821f155a17bc06f8a73023a24bc540411d80be1bfc35580ec81bf017c10f81aa80bf073c0ca8aa700be194c0e28aab023a2ab403580df0395017e08e805f039e2ab40a3821d06fe2484552405f83862ab40de81a700ba04745408195154e18ec02f8aa4838706f40ca8642837b0654553864514e6069c02e811d150227ec55641a7832a2a9c0e580ed0d0e069c0de811d150229cc21081c515560f3407686cf05e23ad430a41bd811a047454081a714e610840e28aab079a13720d3c0ed10c6065455386b7268614ba08ec195154e069c48c870d03aa06f4552811d0386046c0e28aab03aa06f45528195154e03b430787110c22105c3728529043a05742358a99139e164c2d68990838707540de8aa5032a2a9c0768895218e4314329817104fa070c204805d0cc6183c38a86970a5215dc54d88471531070e0de8aa503aa1c3408ec1c314e640ec08e41d5837a2a940e785731559073e0ca8645154d072e31e8aa4838b06543208aa6838706545538863141d06f60ca8b24836f214c1d24195832a03b40db8aa50e663a5a0dbc1b714e6227420b84230379070647380a4837f05341e441bd86be01720dbc659032903b60768807155906c63278aa48357196455641a78c8a2ab2076d08b1ec603b4320870d034e25ec533904304ae4db4596858b06f60daa076c8eb0c7a06ac32380ec835726444f2865302360a0c5528d770e221284373839b02f2348c54c41a990c61baa0d3caad034348848454195a01e2ab206fca810bde037c0c1cf390d92133c30740df8d322a9c3228a81155a060c06f814683071a6455386970bde218c0c1819520e201720cac46b0e06427c2974183925e29ca0c0d26b0b8d056641e891482a31e04693414fa0ae0f9c5c7411b829e2d4c32c811a829f008c36d8a5a8237053c5a9864f0235053e1bf811b916e2d2c08d8b530ae6053c5b29168829f046c38a8b528243273c20b887c823b449c02e411b965e2d2c3228b4d02364c9c02e411b969a008c52d91ab13fe3c0432c860b0e2e1e1a084c8571581041e6b38b12820305fc17340ff954603ce6b38b08818b03144fc40f18a3e1482076c9670e2903ae0118a7c812b0ce404a40cd8bf61872062c34b1635030e066855081570b2c8f280ab052e00d204ec2390665025e04e80970272051c10e80c312422aca061cdc707821c5204ecb310e29025e38a8409078101e635a87350d161b84143872c800b4864002407781ea3d7c01c8f4080cb1a1c68c405d80ee0c1c03b802300ba2a32031cbfd0e221c1c5fb863d17fa01945fc87110e0e2fdc0318a1f12522fd449f86471746073c1bd815880cb2ff40318a1f0d0e019413e92351c2901965fe8065167a008c54687110e0e2fdc3a88257075a43ca032c0630f72287a031c06316e6019403c809717fa1c44383922117ed025e0318b7300f217c40618b3c80f32bd40118a8d012e01e40628b3c80f3018c5b9892906e501960328bfd21be2fe40328bfd013a2fec0318b7312521c4437186e706de245c5468697068e198c15686ca80cb01945fc406380c601e48734097915e2ff2031c07915ea008c546908500c501e603c8b3d012e02745fd82f700462a341f083ad123a2fdc02ec05d00c5025e5fe8023151a48a45fa87110e0e025a03cc0791246249c04e8bfb05ee030c5fe871107c242dc36787071e620ec428186a90edd030e06180c59efa0884031409d8caa2ff404e80c380462a3204ed2290c9a2fd204bc63d17ed01e6032807797fa1c4401186e706922a32032c023151a421c031c64f17e90176891889d201e2ff437f8221143e182c399865917463b340e74019805200bc00c40579aca2ddc3d440538b46132a026c65108c900fe3208e988027020c27e84cf1db1002601d92a6800b3b5c2c64001801211d400280571c9e004c026819d000213342708d7b007e014c24e8d2a80a73a940758526800300140098511000215640028cb51b69013600980050002013427092d8809b002406180571c9e002400284911ca211d46bd8ea50e9a1efc72b850b1cb21d543d8874f0eb6019400985110002013470f80530ab213346b78e9b05560c047248865051e07440ed895280a71b1436e86d31c92396c16a8792809b002400280130a220134000804f08ea008c32886570292156401784cd048e0aac6b740139cae014c0b18d2b1ca600140048475092239440098e53001200142488e510a0a015c727800100a6058c695803b00aa020c23a808500ba06740d881af1bfe373c07992a722e206dc3a68e590fda14540ed82cd01cd0176024804d00a604640f740539ca6015c7278005001211d40008da70922127472b8e511a5600ec02e8053238635ec3e287c925b23bb43ab84cd1f324a9c3e08dcf1bfe168c0e591c680bb015c727803b001211d40ce8afd1af606c40d78dff1b9e38149534057800a)) (q (ReplayFast.packedGroup 6 0x166446841d3915e06020d3c181115e21fa0c0c023105625dc0c08b57103106060e981a712920604420807f010635c40398938834f074c11e88a3034e1b4446341a783a6069a0c0c1d303da074c0c088e31c7625f415581d3047a228c820935d118d08f60e98d6703d908d66fc829b06820ea41ea8100843301fc04088a71b360856011884c83a71ccc37f82150e41069e82081ec8303074c0c08949004620ac4b781a6842b008c41541ed804621da0e9c023030221dc1a89041118d069e20a893883031bfc011873710561c820a0c6470302050453241818c8e048c011900f13ce359c4fb40a98d0a13bc27c80a904cd048e91485f5082e0d7c011870d0e221c5438388012075041e083805e822726f45b881e717c501ce09c811300e649ec38180c303a606042b18e1b06be069c50940738186074c089870317b201cc01181410ac60d7c0f68e1b034e4b3c6ac83430052044c34381411ab22eac09180b11fa1069e1078607034d07b60f687030186044c0e981810d6e345c2ff9343180600d20f6c1410186074c089870317b201cc2b18023003e00741a181ec8303008c0c041d382261a1c0a085630e06074c0528bd9041e1fec45541d38226074c0a0909500e622543a5865a83db4b3c37e41d38e06158c0898c0f041e074c81786ef1a45074e089829b0282158c2c18bb71306426c37c84052589044e01980738e664c140a08e970e3100ce061803300d604e41158218806704e410a822b006643841d682688067085401988ab11be01cc18780330ac6074c905811283a7158c2c780b18bb215a2039c215006622ac46f856303a601cc089858f0bb202c4595411382b6055c01a80b11656039c236858c81630f4c149819280e702c410a803303da22ac0a0823d06be08d46f6873500e6154c089423582821a3411a8163022508f610a803303a622ac0a085630e0616441af84031182267422688d3252507b610a803303a607b401a85630d5e160a115c73712aa0f142e885d90bae43845cd8305165607f41fa40b1810a0854019822b02821c0c058823d00621b7c4ce423d8d220214019822b006a204421b8b3e816308540428033045607b4058422b810a008450941ed8062284a058c085042a00cc45580b1020a07b401a81410022158c2c1883f08062bea019c141003e00bc019833f1776233c5cc42158282030c2b1870304320854143823d003e083c42e8747243e362411582f100223a0c0a7423d81860a1c11e8085042a008c0a085630e0607b4455825d1426413c1248239245a2f1212ec08500461c0c12e42878046158c38180892002160c12ed14b142508f646d82158d26085210cc7030e6e4c1477982158046050406185630e061a4490585350b05064e4a383c7075105060a0835e82bf00cc343860702bd05060968703028210ac3438431027a04e420482151516284c14c934304ba1c940c98e1a842b1a1c06180870112022c3348af706b61c8c94d415f853209720a0c56305160504015815f0ac61c0c0ad821502ca058c13d848d050d05060a08431087e030c2b18703142604fc09690e106b60d0c7ec823c82bf030c0a0815f086210fc2b1802b005243841ad8fd90ac61c0c10c802306850506218843f0ac6030c3818023028208741078659054200a4323821906860f14035896b104625e2150c14102bf158c381820f0862284a0a0c48d027210240a388df086210fc20b8563027a16440ab89c10282055432c864700ea22744b54155806a230491341418ac6163439385d70b22290c09e81390812030c381814106b61a540b2816102aa22c47e7922e82ab0c1478140c381860554990920f0ac61c0c3198a4882ab483c0ae81550542030c0af85630e063f64233821882ab0a84061815f0ac61c0c0ae835f02aa3f6411e81b110a905560aa82a11fde4804528415582ba1024349835f0886055211ec23d0df90a2e246859082ab2f0406185630b22163c20191730ac61c0c0aa860084930a2c12442a18ca2030c2b188d306ed0a36102805e8517007c3f840c386be074c19d833d0186021414540c383a60cec19e80c3051700d4201920e850f15a42c640c38516057c198833906760cf40619201050e180a145c33b0672057c348838c8187158c2048693018649f45c887fb24f20f62143c1d30676294404482870e860a2c98280d9050e35d45638379005a057c146844d0116021418683750d3e2c8c10e891f1242244a146c0d901ae158c48b86c302c23f62145c71d051623841ec83ef050d0a2e19d802d14a10a1e09c8d1e82bf057c19d833d03a60a1c04580350816483a143c15f0df20cec19e81d30d0e158c381867d011200d41af84030856163434386f90e4619da133c08b0b9d097633c92f30cf9057e6ac86070c0a057c143868703a600d45e0826704ba3c7a143d27b1425057e2b1858302ab0dec0af815500620074017802923a62d0c28f8e0084d3239468a895e848f2a5c7be8b44848b0da401340cb819e0344065831d0a920b020eac7370632433a0e8c1d512d2169c35e8b2a8287160c7118142808f0744023423ba5a2164a11ac4e70aa507be0f791e684473acc75b86211ccd08360118096840b3e2408d41f790620e920f7c02f005222ac43541ed810a22ac02141e183ea0dc20eac0d301b21aec2d341cf859e08147eb41cb8312) (q (ReplayFast.packedGroup 6 0x18e381820f0f4100960318023152e0aac01280271f122d12012c02500ba2dec0118a9701060eb48d08c0b019e2bfc84280ca819f020c1d68459075a4684605805d004a2dec0118a97048e0884065cc050ca23a345d64083804a2dec8978023152e1904326807523563012031c02500ba2dec4e281e700c630241f1802516f601744e283ad23420e646054063804a2dec02e81e707320f8c60583ad07ce4694793869700ea20b41568218804b0aac49d8083050a034418e8063081e05cc0658bdb004a19045d6870100ea3fe4602406381060aac6048063168a008c54b832512760a1406780d1247e1cdc8028e25075a37ec0fd88fa81070aac605808302a2018e39b89551da20f141a88027173617640cb882900c50546604873700462a5c5a2832502a24b9c0058c048107008c6058a9701062d141238221180a008c54b83250bf21a0c3288629175a1a5c10a40838046302c02e8a9712aa0f142f885c504da2bfc34b90850106301429b8651175908663268f3b18090856442805c80af1bc4380925a8007000c02b420b80063d220f6c0031e5d074e00182ee834f000c951419b80063d2a0ccc0031f5d0656001873e8327000c7a6418180063e520afc0030fd9050e0018768802f000c00b4127800639d2092c0031e6503b62999101005e1a5c10e8194817b41f4017407f80fe02f40768c230cb2256a076c07f017a03b411240f3982a05dc5c140ed8c9619245dc40c18c9a089205ec0bd0022195c011808100e62fc438a8599182502f605e895b0c76403c60e40bd8c9618e48078bb281032a845169229183101fe03f86db0101027629980838bce077c36682f107e901fe03f8bb90106020404e80bd043a03047c48b488183194460d829b112a3c2486280a50606057c12d889500ea02945ef829b129622747c2841717e6050c60740bd9efa02f414d8b48813b020c040809d069902f67be8e7d16924314584409d80fe3084040809d183602f413e90e900ea03045ef907101c301cc5f940c1984217bc3cf8f891ace2d2458483d104ae025205ec07f01022ee404e8c1b043a30842f7864700ea227434c86cb267a0bc43a38bde813b308431e807521d209f47c48b49218a03ca041c07f013a020c5dc865100fe28bc5c180bd0102306c8558a2f044203b48624083817a020404181250cfe48a432880be8107020c50840bd80fe020407080c10ca228bc05e8c1a818302040708651024e48a406041279f1227f2070c07f01c10496008900f0c7a2eca04ec08100fe0274070cbb906fe004204ec651013a306c060c647201e305a05fc8af1605027604e821f145e02f61108f3b0173191c03a409d86ea175404e8a2f1abe2d2204ed2290107191c8078a2a810301fc0118a7115460204383864715390206011807f0e222a8a03fc659113501f603e82b10566331a03ecc9f055e328203dc62d0cb501c60388abd0d6609b2038c31d0c11018e0cc8197003a064a025c325203600be2998627082e1fbc17486c880330d347b29066801f20cc005400d86920be41a6400b8c7a01d2001c1810e221c1c18b863d0016060400187110e0e0c5c38a8123129e16642ce83151259002e0c080030e221c1c18b87150016003441a85990b3a20bc1c58826801b06043888707062e2db40c080030e2a16742cd870d0186018a005c18104321c42001c181115e0034005800300e2003c44b809d1c76207a007c573030100360c081d3034e227a005c181001607b443d400b830222bc03f80810046366c4224003800636c44ac818100e20f7403580030046194c914883b1ad6030c4994003830201c41ee806b0e221c1c18b852911d6060403883dd00d61c4438383170006095c0c0807107ba01ac388870706a6020c040800d0336049438d80191df236b40058e46801b060403883dd00d60d4c00680bf00fe020c03e80811ac237646e684c91df24b541288dd51bae376c12c879c8007060403883dd00d6417c001800f01c20f5c229400f8336417c15491b5005e45ec1b64003a0be012c0c0807107ba01ac3888707062e0d4c00782a5256a000c77c8a5d0c6d000e155800d000602fc03f80831b9237444d28250801f060403883dd00d61c44383831706a602e406080bd017e01fc04180e507ae1b04398807b1ba2002c6d0800f0b1637ca025c18100e20f7403587110e0e0c5c025820b20be45f47a7920522ee0af407080e508a62ea403dcef9101e18da025c18100e20f7403587110e0e0c5c03d823d0e3608540cd801908de3be46c1823f0c5a012c09389b08033066c00c823a842b01fc0408214847b01fc0408125042b09bc6e9412583021c44383831715be020c040819b15b604948e980310ade3be42358ccf1cfd069e320821480e30604388818100e2069c03f80830dca1c2411e825d0046092442d425d8046211211ec1810e121b9403881a700fe020c820825d111a21ec11e895484bb41040c08707062e069c2ae81a70dca01c403f80831166092649a823d8b8a16c210cc707117101c60388351034d01c6038802300fe020410c884510920cac1cd421980e2060410c81ed8e1207b210cc07f0102366c43d4215a01e0c5a038c071034d07b63888180834f08540f68825030248a446e81a704320ce40c0870d0e2a1c4438383171762194487a41ed8302069c38a80c311b2) (ReplayFast.packedGroup 6 0x1bb449884cd059a043c07580bb0e3603dc0818d4d0222043462c8cff05023422088c6ed015a2da4599410d8e06043c0ef85c50a4a087c37f870100ea04342f38c2a821b1c0c37a86ff0e0a450c14a82f7044229ac0e881f88207133437f87010cb611d405d80050e061c7c38282cb09ee31b461f8c7307fa03d4034874f0f1e10b40819143052a0bdc156822118ca29ac6a785a6820705041bd8c6881ef1c0c37f87010cb611d4002871f011a0acc74d8f6505961d747b98ea518b20a54626837b14c903ae38086ff092e196a05dc26f01750356380870309163dba05dc0bb19c2313438184971f16003c671848119d102ee62680bb04be000406a8491001e121c67440d5800a334c07a8ced0e021bc437f936719c611d416e40bb800a097c03d87030e0a334c626800119c603d401d847b07fa003c8d986470e9a1d3c67487bf0a1633ac3948cdf0176353c6648fc51d460d5c08a8c79205a05840ce8775191d02ee626800519a603d45cb8ce480f71c0437f849100f502de67084e918d1013601d8039194d001605b826104ee02ec18480050c8e003c06a80d901c611c402682750305035605d873d000a191c0078277047a02ec1c4934101ee339a05dc0050c82001438d80d5177a0a3c13080eb0222013405d919e81ef09ac30f8c4d0002328c07b847f1f3e338c3a6862d1ea237dc67640eb800a191c007827704ea339c0e68c4c81ab03ac38d8005016e035408181dd04ea191c13b800f0e021c0c9a0815b1f2e339c2378c4d090a0e0c670410395be2d02075c303061e1c6c3978b2b04d603aa05bc0050dea095c524404d8de226cc43040058dea09d41308f1f0dfe08f405b870103c20434381804d04d603ac32d847505e21c6c0c3807f000a486c016872d0e5e286407386970b8a040c0d981711e1e1b2c6054005847a1bfc380810d0cb61bcc0d48729000a1b0c234858c800b02dc3798701047a1bfc0d487290b1e07647e7871b04c20434026818704d603ac378871f114205fc0b3881d020606cc7a98189026a19f41188004835308f405b810d009a09ac07586f10e361c7c586872b1f9e175c59588511682040c0d980271ea619e2086c71b05c20b8c396404d8dea1bfc380823d04c209d405b81e1149209dc32d82f1009a06a408681fe8353013438187050e3e2c54209928f03521bfc3828c8f020e044c85d905683c31c0c10f40b784c21bd452480b71b0249d205bc701047a1bfc32d826b04ea098413b830903c21bcc05b84690efe163211ec27704ea313436e865719ce003c0e6c48919d107160288f6e8343311c629862118b9060e626815999ce11fc67140eb8e3e2f045de404d839a39b2008c5ef0305003e44d801106fe03ac00881a1173e07144ad804d001e2ce47be821d17861194025842717a62e7c0e2895b17722f5c8878833082e4c3403a400f838a256c0ac89bb009a06843a58bd3001e056434489ba801f2f5c007404d943606841248b6f038a01344ad41a182b226ec48481a1167200446b3834d15ca087442c41a1802218f40ac89bb0022053450d81c512b609245b78075047a2f4c7be821d03423cc211ec159137600440a68a1b038a4b9c4ad41a184920e4411e8b3702b226ec008814d14361a3c38081c512b62dbc48485f90c4e38cc4028bad0dfa3b045e1855f0bc2068211ec249038a256c0ac89bb0022053450d8fe916dd05667c481c512b6067459c8011047a2b941288a1b218e0f4486287b917a6056413e898082b31c0434b86990e6201d42fb815884a309245b781c504a2256a11ec1c50492256c5b7823d143609461cc8bc2847b00441918bc30d2209245b781c512b6079c1a3821d07ce0ccc1788bd30c7a08f41624249826629f41248f89167109260998a7d0be2241a005d2e70015091e31e8743047b214c03a423b81de0acc17e4237843e201c60242358112022c3cb418f8146063c0d9423181461a1413384f50a9a196a0e5c6850312021c0e5829f074600ac01a410185361a1c11282c9235a0c3c11b81010cd2022c11a410185361a1c11282c9046e46b418780870201089604280a1014e08d4080c189030a040210fc06307d1086e09a83f8843300b45a040cf8b36033a0fcc02313d6194c08485f30cc609f499d916683433df478d8578808f0f140d081fd03f20f14870873712aa1cb45cd8046842b4cac4cd420f96b20884531401b86fe006a0eacb15029101c634190d28037018c10f801b00e20754013808f041e07e44b883890d7e1db4389420f8272006a0eac06303aa01c4047817c83ab006c1e290e103aa0742038c457003500b639785230e59006e031801b0c8e087c576402b880e2faa00dc01b043e00a600882c30e29006e16d870d0cb60c6c1c4840d00e21dfc011802b003600a401692591bba483c0a440718e1a196c4d5838906361cdc206893524b201c41e78c110d6507ee39b872d096624aa0d0c7371bf5013617b86c5009a1b3a0b9c1a1069901e636e86d300f105462ce859717e50346068815100c62dea0a8d1cf01a303444038b7a81a322bc56440cb8c822dd432a900f16f5020e42f82310435018e1bf80230196030c2b1871500c60344008859d010604e40d8854681a3032c06180230ac6018c2048139028d033e2ce805c8197130c01186db25e21c4438382bf0e29020e41b812312a1))))) (q (q (q (ReplayFast.packedGroup 6 0x31040dc8c42809b00b4001800518ae32fc66d8cab24aa3cf4927402d800600b41318ce6805b098c12f8005000603dc92a804d0e021c6c37f865b08ea00b41dd80b519a6328c664806d093201dc1678ced0e9a1d5432e82ed1ef61ec43619115039e49440718764816b001412f804d01ee000c92a802d0776328c66982ad199100b603187010dfe00b432d40b38e021bfc38280b4805b1bfc03a8ca3000a334c129825508ea1c0438280b3017600b417b80b5816a2e2205dc0050e364c3a016c00519a61b1c67686ff00ea11d465184990eaa1ec43a7875b00721c0438180bb24a203ac51c80c7144a00b46348f851d35031e39480c719d614040cc402d800a334c37a871b06ce337c016872f07be076c06b40eb994600e40028cd30e361c7c16582c51a9e339427e81a7036a031c66f802d07be035e40a8c8e818f4cdc3948c79038e33aa05dc00519a61bfc38282d305ea337c53583d11f122c9a059c4990eae1f6401c87010dfe1c0c3828097181630e41108e77018e3e1429f407d8dfe1c0461c87030e3e1c148ef887119c213e4185404d81ee000c317804c80db00e437f87050d8e025c16a87010e0639dc110821f1871016e79c8226809b191c1318159001d007e86d845d18a900266588ca50e5232ba001c6f30006144c06b400380fa002423a80030176007c0758497009a03bc07c810300da00143df8f51021a016c059410d993a36dc64f40f988ea04343a687bf1ea203e423a8005021e02ce66c8cb319ae0ff4059410f88ea016e927805b08be32e2077c0bb0012000c03e801f01d6125c026847501de098c081810d0e9a1efc671845f19c1043600292a723663232081c10f10d103be077806d8e9a01b2077c49708ea1efc07c80ef1996117c66640f988ea32a422f8ca681df1efc7bd8475000a03bc66c845f19ad03be23a86f301ea0b3c0e782ad00d20e443aa87b105fa0f7431a859081d71244004401f8012124405d80030c3e03ac378871f0de6290c2c880ef04c64cdc1b1801f042219e200fc01f000602ec002871b0e061c7c38280f912622b1c2ac8105059624941ed802703a903be00280ee81f3002424b80030176001438f918d11aa0bac077c16504f503ae37980ea80fb002400186f3092201f4075c7290b1901f6004849100fa03dc0d040d78a2a163203ec0090dfe1c0c323821f00e9002605d87010dfe003c32d861f01ae3164622800918a211e403e8c528013311462c80050e021c0c38f844909d20b2c00440d78e021bfc05d865b0c3e003c06b80eb195a121c653805101a903ae38086ff0176196c30f80d700fb18bc289807c81af003c00287010e06035c07580ee81ef098c626405b800a33649278cba8007000c323805a80db11d403640b3840637aa02dc0b30006187c05d80050e021c0c00780d700b63164077ccdd1a0a11ec67f844909d231cc674801504c6330202dc00f000a1c0438180eb1896313c62982d300b611e4628844909be13a42668c55187e141401e80ef05663a840dd81c918861e9c62d40eb801e00143808703090e120467c8cd9089213a42668c6f05660cda06bcc451952120465640b3800618b438d872c80fb00142ad8553172604140048cdd198200546394009801e1c0c067923a8007000c38086ff0de6491c32d40038de21c6c38f80030112022c06b867d15b9000e05d80eb009a149438086ff0cb611d4248807d0012040c059800301ea01a43a787530eaa1d6c3c587b1021a03d426680050e360fdc74d80f901ee324c64a8c5f09c22e5c64b40f999de33c463584e1172e33ca07bc0f50e021bfc381870503760f7c20c877503e203440ce8599012602d61108a6a80071bfc00287010cb613342488475017601346288c43189e314c62280f925320b4c0dd80f700b60ff461f84e118aa14144868003030204943e187bd0f9a117421690f7095902ce05d804d0e021bfc32d8475092200240818005016a310c6278c45253231341318c4701661eb47bb902702ca3102059c2d3083208ec15580b3187d02d637f87010cb6124423a852501ea01a43aa87b1016a04366548ca5191206ec6b281ed0d9102d638086ff0cb611d407a80690e9a3d44002871b07ee02d46488c8f04c6322c813816518e902d638086ff0cb611d407a80690eaa1ec43a9878b0e9a3d6c24886f5016a33bc67883fd19be098c65b82dd05a2065467b811502ca31ec0938f990a0a321467985b703ae353c7fd40b581ea1c0437f870305a606ec1ef877503e2034411d819d0b3202d404981130c1a2022081ccad18b233d46828c9901ea0b4c0dd806903321d5428685050f62344468490331a9e334205accef18da1dd420c819d055602d2004c0050176335c6258cdd191a335465080090e9a3d4466982631966409c0b28c7680fb1bfc380865b08ea02ec002871b0dda24c42668103189605846338ea51f1e01f2081c7010dfe196c24880bb01d6013408681031951043605d80eb009a1c0437f865b08ea059c07a80690e9e1d6c3768931099a124438d8e9b022234140868c6e822302ec075804d02050436088810c82cf1c0437f865b092202ec075804d0206314a026c04d18a2010462241038dda24c426686ff0e02196c23a80bb0e36040c62280f500d21d3c3ad807d18c205860888f5c80fb1bb400287f300fa0b940b5827a8207) (ReplayFast.packedGroup 6 0x11f40604003800e195c00140078026003c0048481000e000c002871b0e3e1bcc0168591006e1b846ab8cfc806f004c38186ff0de6001c0078009090200b42c8870112da1c1481d8037037a4bd40b781051b7600ec0a240378026003c0048007090200b424380030da61c0c37f86f30b221c044b68705207600146dd81450072497c06a8c7d1a02338416a816b0076324c27080ad007e33ea016c58b02ca338a004c009002600146258003005a003c0a5803718a21b4c62e82d5189a1c0437f87030e0a40ec4b680cf02d612c46218dbb028a00e401d84e1015a315401fc1490a1204540c9403b800a1c7c77a4039800a1c7c0249050806f1c0438186f3038a1642016c013001e000c002871b0e3e1b8462b847d0906314c6ab8c50802731643808703002600b40e28cfe805b001466e8013000600fc00784851a1a000c3698d1105aa00ec362802d07ba019a016c0070026003c2428d0d000600b43698d111a1214241ff84170e3e13dc07a858b19020b5401d8ce904de098c6568cc1024e080c64c811712ca06b4643402d801e1c0437f87030e2a12c2009c00f0e021c0c0168449002500b668287010e061c7c227800f08fe343400186d31a22153c00385150dea1c6c37f8703043e07ec03c872d10624bec3208cc10c4201d2009d2410acd001e00180070da648f2003c013000e3162009c0071a1a000c060800500061c6c38f86e1000e1bcc242801319fd007e10f80c8800f1bcc003814b0b1d001e003800318ae1c6c002871f0dc21bcc32b800f19fa004e6ab858c800f001c004cc4102ca3132003c00309120302001c03702d602ec0098005000649547d087550f6200dc1c4837b003e02d4016800700b6002436386ff0e061c1401c82fd05a20b4c6628cb707d2041c3948c9a80731c0c10f80b2801300b405d803706f60e24001800700b60014034801324aa3e843aa87b1016a32fc02682d101be0bf438587110165001e05d8005005a01a4001801324aa3e843a787450e9a007c02a80b505ee00240038cbf01be359c72e4007816a007c00180bb001e00dc1bd8013000a49547d0874f0e8a1bfc02a874d00d2002401c800702820bd43828059020e14b40f1815e80b31bfc05d800f000a00b40348647000600dc1bd80b5003e004c92a8fa10e9e1d1402a874d001200e4003814100ea322c02c80de800f0bdc0038227040e0d22004c2f5191232ac1ef86c703a60022034c26f006d016e37f870503c23f845354059800602ec00f80b50e161b1c009800524aa3e843a687bf0bda22740b68622806f007c0028003002602ec00780b5005a09ec323800524aa0154380871b0e0a1bcc7d0874d0eaa1ec401b83dd07e64d5c608843303ea339c00086c705a233b417e872900b60aac67585bb1a9214040cb8f37190500de3aa87b1043a001492a80370dfe1c1400082d105fa0164034900f14d501a638086ff120636ec5c440598e021bfc03a8921170d00de3a68f51043a015437f82f5006e077c000805900ea22bc1274059a01e1c0437a86ff0e0a0f8c79d83ad156a0d9473e8b1a806f0bd417b87550f621d346738c8f0d8e074c20c8ced19d61ca466f401f800a000c0099255016a00b405d801f006e0b447d087550f62016417f4037800a495465f8c8b00d200ec01b8cb918c6436c7d08cc1197a1d5c2f084fd072901a603487550eae1ec43ec8d651bce32dc6618729198a0b5428185431eb2078c0cc401f82d6007a02cc1e10dfe1c1404b87011b7630e200fc6ff0e0a025c00280030026495405d80b5005a1c04381827b00020b447d087550f620bfc155821f187201f410090851d5d004e009800318ae02ec00787010dfe31340b5837b18b2310c2f08c29028230c2009c003003e01b462a80b518ae31440168c4705a2016407e80bb189a05ac0b28c59188631042f081b9002501de10f925680db0014016924d04f60dec05d800f016a000c62b86470d8e31746a78c49188a0ab438f82c50e021bfc3818c5906b20a540a08a3080b714740458ad6803f493401680bb001e0014246801f0342311c62986210006315c27f8c5904f6191c62280b505a203f438087030e3e01b425090db1a9e101468982cb187e312401e805b0f561f443c9835900ee14f202dc2031eda1d1402d820880db000c62b84ff016a00b462382d100b203f405d8c55080221d43e1816b02ca01b40a1401f8176003c016848d18a6311c6228203016a093400a879d187e1f2400f40bb816a00b400187010dfe11d405d8c57188e031c62880d7188a196c101861f049a00543ce8c3f0f923d0c86d8c5318aa13fc23140d781764932063c0030176315c2418c588177000c05d80c719fa3432063c003017611d4063826f19cd031e38086ff0006196c30f80c71a0600b465f80b51956493c00a879d18e21f2486d926f1a0d031e38087030892000c0168cbf016a1c7c2018f431d2a49b46388cab0c3e005205dc475016a00b43808703090a11fc05d8cb9197611247a18f8b1aae13346318c9d198a0b543638f64817711fc24280bb04de33843818f8b19c502ee05a848908ea1c0437f865b195a187c23f8489090a11d492787950eb633fc38087030892133474d8d051e8631ca05ac003000a312c0168cb3000a336c92a8cd302ca05ac66e8c77191a1b640dc83e10ee101de266845080db)) (q (ReplayFast.packedGroup 6 0x24c06a89d0810303840118ab5171225ac00180df01d601f4040886d1ace0eb458d8245218a033c86380c32396382c0c281890c4a25b2075c023156a038401fcb891856274404980eb01de28e401f80b5187100fe0118ab5180a038401f8c37209201a44b640ef8626419a075c0e1012627440118ab5171201cc0958a38808f011c59440e180462ad40708d0e8173008c55a8689017103864b586ea81bf2d6406bc0231f122ad2059d325013b40bc0014081804e01f6040873712aa0f14615840f0e5a01f42e28c390d2e02745f340818d12000c0118ab5010230e439a899f1ed64d6c01c86810d5a231405991db16361904602867700ea15842f590928103008c55a8081218e343a040cb89004630ac55a896b01022f9c2998f8916b2035c1d083a30166086a06bc023156a431458d8e7d043a035c51c8fe922020eb44ca8697074a1c7458740d7844a3882040c03f1712008c55a808101733e245ac408192d6062405c8a391fd20eb409a83f907d60a742b68081070102e60118ab51ace1ee458d403f971230ac4e88093073228e405c803f01ab17442b585e4807f000c01f829b1b1636fc1d486fb045902e64e88b89170230aa034cc2b01722e240118ab5099a01a44e8809306920d341f383270f22419a034c023156a035458d815d222614a432e896b06920c84192806916b244fc01390c50526263206ac0231ace2ad205ccbe70a664b3405c40cf818608da065c21f1815032614b915881071e2419c808311a500ae53c849f001d0006000802a818f00040e540c18002217205fc001085502ee00088ca816f00046d540b5800224da059c0010b8d025600086aa81030004504407f80022a4a03ec0011cc501ee000908880f30004944406d800216e2035c001180501a6000907680cf0004881405b800236d202cc001080d015e0008ef280ab0004390404d80021bf201fc9d101263c5c5ac402986fe00a201dc64d0053087c01481390481004e4578ace8007201c00180130c9a00fc02680631605004e00180630006004c01d85731831004e009804d8006012e0318572809301cc10f4013800600ec0098b7f00fe087c0398a2905ee3a0c606403b86fe000a003c75b0301000e003804900762f7c0018c1b00961094070404b8096003c0018c1b113a02e2025c04b0006306c611803b17be1084024893f023a3082025c21d00921a3418882cb011a00ec5ef8003183610848af8c14800f001c58480231cfa2a8a003c02315463df45a48049000e000c60d804900762f7c81580e08093008c55180030092306a003c7b91841000e003869100762f7c0018c210bf2194416b864d001e105c26d8c228007000c003863d00ea08e43488699001720b413e87fd0589001e0118aa3145e001c5a4864d184600ec5ef8c150016012c6104007825e001c0138a2f0c9a308c5c1803b17be03b460a403b807600e4611403b807601340398a2e809b01540268c1a80ab305403f8007029a1de45178e8d170500ee03f8c150072308c29b815117e6001c8938c1b029a1de45178b831fd244043d985e2807300046c440378a62003a00cd127001d0056211800e800f001c32a8036800f00dc00a801916fa2e0c6b580cb0c9a2dfc00381230186281a00cc03b006e193401c80231546271c00a80370d8a306c0798f0d05a601545f98613003101560118039138e005460d80f3154600dc02a8173145d01564e38f0d075a1cd4793807f260a01d47fc8bde809b008c6dd8aa2809336ec517403986fe018c0034037804600e401b8807184635ac5f8837f010230640618240806f00e4024801500fe265c01b40498072012403f8807132e271a024c07f0a6e079c367838507c500ee9508c148073008c02f8205100e00ec01c8049160e22bc6114049802a01245c188af1595012603f803f16022c240f39062807f359c01188af154500ee01c89a1100e22bc4e3403980c600e44038c228073018c01c8807182900e6031803900fe14dc1e8803b007e079c4e38985220e20e201fc07f0a6e3cc42f390d5145d00ee03f853707a2431c3dc80951386270401d81e70bce171454d81530b2500ee1be89c68073005401bc807170500b60008ecc802b3c2c009c01b002a3aac00940158026005461183bf002a308c5a4802d0c9a306a016ca2f0046357c551401580fe004c48b8697110a3052009c0231e16006c07f40098ca2003a003c241017d00167fc80c08007193461140018006058c00180150026003c016800700060014380870319da334c16a803919ce0004671847919c200dc13884490d8a328c2668f65016d0006001803919ce042c00780090a263384138800519a6328c00182650002080c00387010de21bd437f87030e3e1bcc78f816318f2163c0b4824b26ae337c0ee884b0cf20b14664806b055a28e42118a248073003c016847d0906338c0048ce0806f001c00186ff04ca015a016c00304f233a200ac6f3092a1642003c007002709e4001400980061c043819116800f004c007800919ce001c38086ff0cb618b4671847d19d1004e001849500061bcc0b185908013000c24e85170006042c003800519a61c0437f855704e201ec32d8ca319c6099430f8001002a493c63480b70f3a494c1fe87c91c7a3392003c6d319ce33a4004800719c500260018d57092a3384241800e800f) (q (ReplayFast.packedGroup 6 0x1220fccd67019900de04b8037029506b628d81ac83bb3a742d28de883b7004c0e380c51ace018c449804a834b135c0e3414f85e20c44186814e82eb10fc57041518a22036a084c14b1b76054205fc03d00c6012c02f81e7000a3cc404b403d817e04240fd80ab007a05c4001403d817e04940fc804b002200f4084805f03f602ac6ce808d1e1a05dc0d283ad05e205d439887771f190426002809703f2052c02580bf024a17140f8805e807b012c05f812503f2052c3298109007a035c0ed403d8022048c0bc9243207a00f20edc011000a025c0fc814b00be18f400980ab034a12840ee87ee834b481c0d24109800a025c0fc814b00ea04240ed40bf83f202fc0a58005012e017c06b81ff8d6226aa05fc0110246012c0bc873703f2052c039811d017e15fa0fcc09503f202740fdc12500be00440919283009507e604a805f009605c48308124801f14ac00741f788fa003a0fac481001d078629b800e8383122400741bf8b2e003a0d6c5a3098d000e2de80028353170400141a58b86000a0c6c4bf000505d626080028283063400140af8ae2000a055c56b000501de32781ac80e349a40df403f8bf201c2019c68f052100b611a85948023062c0088033005a17446918d29205e3d9c25b80aa806700440e08005012e062c0f08033207601dc01f8d1b1ada10bc21e85450a9a23bc460894303ed01de02f800303c20474019903b0ac2001404b81c100520e441558187009608ac09281e700ee16ac2d485e702e205d4254853b218e047c0a090e911760f9c196828880ef004402f8003000a025c0e081e1023a00cc115804b024a079c81d8029031617142ed803f00ee16940d2808d015e11ac0abd2cd00e902be2c9858d02ae056c4e086fb0ada0eac0aa8293087a02ba03bcd71106605c403a863b08d6163400986fb17fe35da01fc029094220cc0a04033800607840d440118382001401f801300be0044019814b0052000c04b853300ee443a008c01100be052c039811d2186411400741f183ce46da008c005012e052c0e08029007e0044009403f837a1a440a58005012e070401481e1023a08e402f853321d209f4164808d007d00263cc800883c300cc0e0c1e103821a5c0f6c14b000a076c04b41e18316225403a81bf014a239c00941c1912a01d49988dfd00261bdc0e0889d03bb105c2c1807683b7434402f41418c8e01d201ec11d0186047a003c141000e00f49818002807b025c02f803d00ea044c204811d0ac2048c02f818b264a012c03e8d21023d06a6705811c8283191c04b805f007b003c01e8e8d024900f6007809700be00f439b903b156100f600386850829001e091802902821a5c0038737122e1cb408f83ad1101001e0a0809700521a7434d82ab0352048c02f84cd030e049417b82b5056e00f47f483991e620ecc0f4800682830aac0d48029012e048c0a090b70249050602f87372232004c0a0882d00ea0d7431d85c5001e40ec791414188122214007401180ea1a64008403fa1864d3c01f41138ca2004a01cc039029102d66b381528073050c0a090731c0e0eb408940058caa00e405a864d0026008c3208075000a052c8d58150800b19340098641000a01d20ecd08501f907561d6819083a7008c0e7c013020a03ac6af818a839b0c9419180f28397018c0e4cd6701bd071e0a5822102a1064602e80d11e1a00ea089c11307c60522055c1910d26285c5a080aa838b36ec00941bd8c7a01d201fc0090027004c01f41b98026083a0dac013042900960098024835b004c12341138026044a083c013020d031600980c48213004c084414f8026053a03ac01300e906a60099174834f004c8a14061802601820d0c01308c90666009830a832f004c96b4195802643ea0c9c013123d062e0098878830f004c43941838026205a0c0c013103505ce009895e82db004c49d416b80262c9a0b3c013170905860098b8e82b3004c5ed415380262bca0a8c0131439052e0098a888293004c5b8414780262fb20a1c01317c5050600989bc8257004c4ec41278026261a092c01314d5048e0098a62823f004c52a411d80262a5a08bc01315a504560098afe8223004c512410f80262902086c013146d042e0098a0a820b004c42140ff802630c207ec013162503e60098b3a81ef004c50040f580262d82079c013158903be0098b4481d7004c46440e18026230a06fc01313f103360098b208133004c4d64063802627aa025c0131335012600989a68077004c4e240298026008c329907b0cfe008c32980131f122d7a00dc68f086a0332009c06300760dfc10f801300c600a2009c0630132051c10e80490036012c457801313462c644fa8b6715d5035e2e8800281ab062c00140cf8672013204cc139043d001e00380988077195c01d40a980a202a2036c04d268a4b148b792c5053601b2014c409005102e62df8002812716ec00140818cd61cb2009c241002501f60d8811e80d3107c007403f807e04e4075403f81c2008c55a803f012630e4602808117ce30ac07080b90006035c5ac807d186e1e64034800e8127301404989d10172000c2b08735185602045f380cf186e08a43cc8ed3001e171431f872b0d2e0e1a067c09313a202e40408023156a01f48d08f6b16b20eb47ee82ba812702d40408be7185603845c484a51471020604080e10172) (ReplayFast.packedGroup 6 0xb479d90bd038d00b66dd80968057000c013839302f900866dd8097024a191c01b8ec0803f000c3428026803b000c013800b0e3a007486283d10101007600180230395006e03d871d0017028400181390016007433f80270036128400f86fb0df20cfc33b867d00f21a5c13e808900ae00ac016802111ee273402884f68057000c0028139004e006c250801f0df219f402b86770d2e019c33f801d074600ac04486bb0df601e4328806f0066230421a803080df00fc00580050aa606842f485e30b4a37846f783df0af6034201fc1bf004a0512015c0050cfa09f433b869700160bc45bc890b09ea00b401f8651082e06842be86cd0195007e02b8003004e006c25081390016007433f801f074e0eb40158075000a008c4378677002617ac035804501523cec062841b0116018a022c10b2356049200fc1390006009c00f829f227e360400d84a1001605c479f85ab0b8a1cc40bf80450146031c27b8001013e00cc1c14045803e000c0138139053e3cfc005800502e216ac2e287310d2e0114033c0ff021a42dc0b34045800619fc09c801d0016001400f827d004e0a7c79f81710b5617143988697005a19c46c08189008a05840a4802f00ce08ba022c003000a009c33f802300de011485b8d67012d01be06f80cd014e03f200fc01b0942000c09c800b003a01d4011867f004e0014037867d0cf64cec1d283ab002617ac34b8725075a05c4035807b03da007c2d5401b8036000c09c800b004e16bc0b883a907561be433c802b8e4a015200fc41b0152045a00dc0030272002c01380050b5217144aa85af02e2007c0158605097a19dc34b80210ca2006c30d826f010a00c6277818f0ab5006e00d861d0342105c36484d7028d008634b80210062000c013829f011209f409c800b003a01d433f8005002600b4118817f227e0c84443870b018a3cea015c1390006002c2d485c50b5e05c400f91cb0112009c05786f9118219dc35d802a815f008c09c8003001616a42e285af02e2007c4aa801d00ea19fc0138005074e0eb402a872510de19dc00985eb00d602a408b9093024902a60098075015e3cec05480c52126018a057c0cd012e069c73e40a99c32177c760406b821a46ac02f4045821e065c364402d80ea0014011801303da106c06f80c5019a3aec08b402b91da4bba00fc01d0006009c14f91cb011200146a786750e620f541ce80b7003e12d407380a311da06ca00fc0db02a2036400f804500a200aa00fc06b1dcd007600181390142002c0118027000a18f498b84a1246a007c14f86b70bfe0074035802c80171584005401d803a06ac2d485af0b8a05c459692ef020602a200fc0130942191c0d0801f034a1852053c11701da054a045c0750e160014011809705ee061c0098887113a3cec2d483e7216e0cbc19683ff008214240f481e30d42066a041c075009f2274009400b804a0442001c0830006431c0b88141218a09f4005808b0d2e2a6c2e28073009d000e001800b8106002c1dc8012800701cc00183c5075a002c04180230022001402980a182820272029c01300a6054c0a181590646158445d80750c8e007c030c1bf2015014e253805302c2059c0688059884a1fba029c05300c224fa029c4a71e72014c05c819901960f8c2ee900a80a71a643f780750c8e08ca001c0470005013e787899902b1000e00190e10162029c398400380b20a5c14990e1010619740508693015a0374001804f015e175c0298b2a809f02b4349829721c21b5c02783a3000223da029c6ed174213d40188052815f274c14990e10e6207cc48740038d260a5c14990e102820e9c36b804f06822e8416f800281430164149827d21c2020c01180110016004c05387310e5a2cac06b871d01420b2c10e8e7d1aee129c0a940a78016004c04185ef22660162045c00b0026446404140598016004c04185ef075205c40a0808b0ffe016438e81af058d0166397872d0b8a1a5c6ae805881170ea40c290e101161c7410c408b800a0bc41d48141030a4384005801301060c0c5a0830f16561cc42b2851d136601d46b682030976051a041c1010051000e06a8003015e055202cc0731e1e0562005c69100ae05343a5808b001608e40538339218a2a6c13e80e300ea4c3431d808300b24672071c697105a00a2053c74b004619340148011011608e4005814d014e129c05a40a78c7a01d40a680a71066051a053c63d00ea1a44488827d250a0b141788200810b154c0d081dd1d25002e3a580290c9a05342e28085082e002c09c80e30325002e04280a7001606f2071c4a701723edc3f7805c801719342e2874b0052002c253883301733edc065400b8e9600a4326814d028e1a6400540a78d221d2c6f68447086e1c9c1228130810b1d2c0148205094e05340d6864d0172023404280a70142038c0d084d881c72cac8e583d3128a119c4a340b9840a1d2c0a681ad0c9a038c05c4205829a1d2c014864d028e002c34c81bc81c71a4411c881281732c8c32885528117008c008874b029a050474b808b0e4e0e9c37d83210df206a4573901b2595022e0a080b901aa000c04586f70822038a101cb2b250a080634b8699217e0582005c14d0c9a1a440a3863d0472002c03a40e38d22055412180510c3902e60a080b881b3038c06980d9101907ee2538028822b359c08a40499ace)))) (q (q (ReplayFast.packedGroup 6 0x1a4c3478029003e004c0e98d5f022201f400a40018046000c0028f89024a007c056818b0032087406e866d05e209f4094813507c20f9c1d681df0dae05c41cd832100023f1c1088034803305340098f3b00ea191c08e903b0031007e0118056803b0014004801b001703d400280231f12025a001c01d0006002a00ac015127d000e7c480028017000c6b380f2800700bc00180230245000e017800b003e000a017c023024a047c1d78feb02e23afc13e802f00121b5c3ff81df07c900be092811f000a025c1d78fe900c500b67c4802502d500860108023001200b40b98107051a057419c802501922414026402d800a00b487a81e1037e00ec0c881e7075a0f9c04886c88043008c81d8009002600bc6dd912303860dec33f8145043a00841468b93165606fc0ea9184805f008c81d8d671cd100b607f81bf019500ae06b80ab240e0272010c087030205cc0b680b301d500260048021004600f422b802a8013008c004802b000a008404b814b00c607fc01580230316001404b814b000e04740018009005a00a40e880e9030e0f742e280d71e1e46dc139817b02f207ac251804b0cca1e1408f815f065609fc1db8396805b000c015873705060d742e28fb701ad00ae00380031f12008c0a580510046011409240219f12000a004c00300463e2402f4003800600940018005004603d407c812301ee002408d8021013200b40e24021805603ac39b80f900120e2480a8971156e0f3c010872a805b00bc0fd90c08057000c00280f501ee05ac08d90bd01f1009e1908c00801303e400180f70046048c00280f5023614cc00481cd01e60d1c0dc80bd005206f434c90e9055a1b32004c00501ea046c29980eb0dd605ac7f49101075a0022001c027000603e40028029023603d42998157005218f4009893f084a016a001c0470005004600281f88007001c00140098d2e035c3984003800600247408058801302ac03040038046004400180290012129c01c80b48013000c01180110056004c74b90cb016a002434b87250cc23b3c374827d12023b22004c003009e00b42e28731075a00240c8404f8046041a016c005004602e4139810701a207c401d402b800a182c79c8d770d2e09f48628053075a0e941d487310682075c8fb4027804e1a1c0058023002200b40274027800e046c0778005004e03e407a86870056044c2128f850fde4c6403a402780aa17e4328863d05ae009c7de80598156035c2c640558026015407c805900ea3e1402dc00701dd0166343801300aa03e408d800501ea4c5c250800700b203ba02ac6870016013e01187b90022004c891821d1e120bc40a78d6702a642ec07e4027831a019200ec01d0006009a026c89100fd0096035867f0086072400380251ace0d3482481950ca20312021c023025e00da003c8070086004c027804d000e0014011807300b60154033908503c2033202dc10f03c2043202ac05f03c2025a003c023000e015402d835f09be139c034405b80b6001a034c04f0ff622ac403835f082e010c009893f00522a2c33e82171ab1018606b809280ab001c0278553100e010c0398013009e01841198108800f01540118807008601cc002804f06be07bc20b85632416004c49f80290d0a23e445580bb067e01a4003406d8d921a5c5b189aa80cf017c0ec810c80ab01541af40618c82020a02ac023082e201c09c80430026013403981db0c29010e1af861b0c9a487c0338321008604e402a813f027a0d7c8ec84370692201c02f818b0096049446081e702463c5c06b404387120d7c09c805500ce476403681690086013c09988070baa4094030406d80aa019c8ec8563009e0d7c21b9189009a05bc0fe80730baa04ec0478b2a80cf013c02a89051ab10156403805500ce01cc035c01d004d019e02a813d06be10dc03392690bf223046ac4067827a487c08c8807005201ac2fe8811010e019a035c05506be10dc09e856300d6021c537406b900e00a402a813d243e04642b190d700cf0d7c21b88070ac6284c4748089032606040d484a713da0414348869480c305d40d08061036a37a40cf8e0c80ab01541af8447009a0d6c08c88111ab10156326856306be1104223804d06b6046421b80350272015434880c080ab0d7c026835b088e10dc08c815b02c6059401a82130ac6015407280d300ce0f6c2eb80f10b19019e9598a05063d0156403835f088205d4026835b088e10dc08c804f0342058c0b280350426158c30c863d00aa01d47de858d0e46019c111404f8c8e19442b18583100e01d420b8807009d019e0338e8f038234da033c1f703ea34ea026c0670c9e4c74033815d120a158c026832100462d941a4818a80cf008c8e7806680d336ec034406780ce04b41af920f080604f40618417039e288c014893f002501a67c480f680cf4c742b180cf02ba08fc99040618342154c6ca4007800e018a02bc0630722001a022c0d7017e011408f80ab12e5014608e8561023a2c142bd80130ca240ea022c09d02e205049218122803b0074341800a806f02fc092402f805e08748608137057100ce79880f72192068a016c5f900da43e4199402b80d20182010c6970aca05fc03a92850051007601580230006009c0058681005a006c00e8021002500c610e80131e7601d2016c005000600ac011807500360074009804500d6) (ReplayFast.packedGroup 4 0x1ee46b38116800700040018183003200340938fe91e6206ec1a68221001e004a006c009002a0034052889500e200c2006c003000200641a281b48007005400484cd0032007c1a290531f12105c1a68349043a010419483270006189c0098dbb083a008400680e1002e1d7404d90670519008601280f6803f005400f8021043a0024052802480430d3400c401f8032000401d801501de3df410e80090d0a007c17882f7022200040159137169d007e0bb805c8033008c0008036802b000400280230012005401e801f0086048a00ac015022a3e2400c80ee802b26a400a401987a20ce401488eb036e01d200ac001002a01247c4867f013100560118001003215ec6b380090042009c1a6828d0056087483381e72506023407981b1002a2e4401940278052002401286930ca2191c009801d897601d200cc023024a253400c8023024a26a40118001024a03442bd80210c8e01d433f9093022d006601181251f1205aa001c2fb03ca0f9a000c00900360074001819d00460004091816b003221b41d6837b24fe053400980751e7608740904019804603dc07081231fd23cc40dd834d0372003e31e865100ea29a476080fb03c2003c105401582d6048c34286930d1e00a407b801303723fa487b83ad00ea009c1a340018036000c00280010d0a)) (q (ReplayFast.packedGroup 2 0x72002c025000a08ac000400b855600941a683451f1206e408d800305560004328803f03c201b2002c00300021cdc4b88433258e26aa001c00500020024005801b04560092000c005000608340008005000604ac0b08f8901ea03fc8308171218e0042001c003001a00b400c400d8032000c00a8f8902d6) (q (ReplayFast.packedGroup 1 0xc36280230012015c01281228003000404a8008800b002c0008f89000a03ac0be400b8002000c0028f89001603dc0148077002603ac00483c30d26) (ReplayFast.packedGroup 0 0x60e3c00040039e0200060038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31657 : (runProg 6 (evenMask 217) (s31657,get4 s31657 0) p31657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,Z5233,Z811,Z811⟩,⟨(R u1 Z1672 1),Z5775,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z7417,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4320,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,(R Z5366 u112 112),Z1028,Z1028⟩,⟨Z1827,(R Z6218 u108 108),Z1827,Z1827⟩,⟨(R u126 Z2800 126),(R Z7723 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4495,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z5481 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1986 7),Z6626,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z621,Z4921,Z621,Z621⟩,⟨(R u76 Z1432 76),Z5628,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u74 Z2171 74),Z6973,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4196,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5272,Z882,Z882⟩,⟨Z1724,Z5833,Z1724,Z1724⟩,⟨Z2632,Z7495,Z2632,Z2632⟩⟩,⟨⟨Z287,Z4362,Z287,Z287⟩,⟨Z1070,Z5394,Z1070,Z1070⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,⟨Z2832,Z7776,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),Z4560,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5506,Z1235,Z1235⟩,⟨(R u71 Z2022 71),Z6786,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z4958,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨Z1487,Z5664,Z1487,Z1487⟩,⟨(R (R Z2267 u12 12) u43 43),Z7182,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4247,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z5310,Z908,Z908⟩,⟨Z1755,Z5962,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7557 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4412,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1121,Z5415,Z1121,Z1121⟩,⟨Z1914,(R Z6434 u108 108),Z1914,Z1914⟩,(R u127 Z2869 127)⟩,⟨⟨(R u74 Z483 74),Z4631,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u121 Z1280 121),Z5547,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2054,Z6850,Z2054,Z2054⟩,Z3318⟩,⟨⟨(R u7 Z719 7),Z5017,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1581,(R Z5690 u112 112),Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7303 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4287 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5336,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1790 u43 43),Z6046,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7614 u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),Z4462,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z5450,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,(R Z6538 u28 28),Z1954,Z1954⟩,Z2928⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z4675,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨Z1379,Z5584,Z1379,Z1379⟩,⟨(R u57 Z2089 57),Z6920,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378⟩,⟨⟨Z761,Z5197,Z761,Z761⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5732 u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2472,Z7348,Z2472,Z2472⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z5240 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5784,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z7446 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4330,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5371,Z1044,Z1044⟩,⟨Z1836,Z6294,Z1836,Z1836⟩,⟨(R u126 Z2809 126),(R Z7742 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4508,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),Z5486,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1993 7),(R Z6658 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z631,Z4937,Z631,Z631⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5641,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u107 Z2230 107),Z6986,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4208,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z890 u20 20),Z5286,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1731,(R Z5840 u112 112),Z1731,Z1731⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z7508 u108 108),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨Z291,Z4372,Z291,Z291⟩,⟨Z1075,(R Z5399 u112 112),Z1075,Z1075⟩,⟨Z1885,Z6374,Z1885,Z1885⟩,⟨(R Z2851 u63 63),(R Z7787 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 (R u74 Z467 74) 76),(R Z4564 u112 112),(R u76 (R u74 Z467 74) 76),(R u76 (R u74 Z467 74) 76)⟩,⟨(R u57 Z1245 57),Z5521,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2035,Z6800,Z2035,Z2035⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z4973,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5668,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7221,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3545⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4259,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z917,Z5319,Z917,Z917⟩,⟨Z1759,Z5982,Z1759,Z1759⟩,⟨(R u116 Z2703 116),(R Z7578 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),Z5433,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1922,(R Z6454 u28 28),Z1922,Z1922⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u74 Z491 74),Z4643,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5564,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2062,Z6863,Z2062,Z2062⟩,Z3326⟩,⟨⟨(R u7 Z725 7),(R Z5038 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,Z5695,Z1585,Z1585⟩,⟨(R Z2423 u43 43),Z7314,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3651⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4294,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1008 84),Z5348,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1796 107),(R Z6062 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2748,Z7634,Z2748,Z2748⟩⟩,⟨⟨Z334,Z4473,Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5457 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R (R Z6554 u28 28) u108 108),Z1963,Z1963⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z4686,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R Z1391 u123 123),(R Z5591 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 Z2119 121),Z6926,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨Z778,Z5205,Z778,Z778⟩,⟨Z1637,Z5745,Z1637,Z1637⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7357 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5250,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5819 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7450 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z263,(R Z4342 u112 112),Z263,Z263⟩,⟨Z1050,Z5377,Z1050,Z1050⟩,⟨(R u116 Z1850 116),Z6314,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2816 126),(R (R Z7750 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4531,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),(R Z5491 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2007 71),(R Z6698 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z641,(R Z4945 u112 112),Z641,Z641⟩,⟨Z1447,Z5653,Z1447,Z1447⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6994 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z5292 u112 112),Z897,Z897⟩,⟨Z1740,(R Z5850 u112 112),Z1740,Z1740⟩,⟨Z2651,(R Z7525 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z295,Z4384,Z295,Z295⟩,⟨Z1082,Z5404,Z1082,Z1082⟩,⟨Z1898,Z6398,Z1898,Z1898⟩,⟨(R u127 Z2856 127),(R Z7814 u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u74 Z473 74),Z4571,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u121 Z1265 121),Z5526,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2042,Z6823,Z2042,Z2042⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u74 Z689 74),Z4991,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1555,Z5681,Z1555,Z1555⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7251 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4271,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z943,Z5323,Z943,Z943⟩,⟨Z1763,Z5998,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7590 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4431,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5439,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,(R Z6478 u108 108),Z1928,Z1928⟩,Z2908⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4652 u112 112),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1336 u94 94),(R Z5569 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2075,(R Z6870 u108 108),Z2075,Z2075⟩,Z3353⟩,⟨⟨(R u71 Z740 71),Z5045,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1592 127),Z5700,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7326,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4303,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5355,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u107 Z1808 107),Z6082,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2758,(R Z7647 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),(R Z4485 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5461,Z1182,Z1182⟩,⟨(R Z1972 u110 110),Z6574,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2951 121)⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u84 Z1422 84),Z5606,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2126 121),Z6940,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422⟩,⟨⟨(R Z783 u12 12),Z5212,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1653 u94 94),Z5765,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2515 57),Z7371,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5255,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1713,Z5825,Z1713,Z1713⟩,⟨(R u116 Z2598 116),Z7474,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z269,Z4350,Z269,Z269⟩,⟨Z1056,(R Z5390 u112 112),Z1056,Z1056⟩,⟨Z1857,(R Z6334 u108 108),Z1857,Z1857⟩,⟨Z2826,(R Z7758 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4540,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1225 84),Z5496,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2016 71),Z6725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨Z649,Z4949,Z649,Z649⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5658,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2254,(R Z7000 u28 28),Z2254,Z2254⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5301,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1749,Z5860,Z1749,Z1749⟩,⟨(R u116 Z2693 116),(R Z7548 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4399,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5409,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1903,Z6418,Z1903,Z1903⟩,Z2863⟩,⟨⟨(R u76 (R u74 Z479 74) 76),Z4583,(R u76 (R u74 Z479 74) 76),(R u76 (R u74 Z479 74) 76)⟩,⟨(R u121 Z1274 121),Z5530,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2048,(R Z6842 u28 28),Z2048,Z2048⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z710 7),Z4997,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,Z5685,Z1565,Z1565⟩,⟨Z2339,(R Z7279 u108 108),Z2339,Z2339⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4282,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z5330,Z958,Z958⟩,⟨Z1771,(R Z6014 u108 108),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7594 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4443 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5446,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6506,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u76 Z525 76),(R Z4659 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5575,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2080 u112 112),Z6901,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3372⟩,⟨⟨(R u71 Z748 71),Z5054,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1598 127),Z5714,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7337,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4308,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5359,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1820,(R Z6194 u28 28),Z1820,Z1820⟩,⟨(R Z2767 u125 125),Z7666,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4490,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1198,Z5468,Z1198,Z1198⟩,⟨(R Z1976 u110 110),Z6602,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨Z609,Z4716,Z609,Z609⟩,⟨Z1427,Z5614,Z1427,Z1427⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6955 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3428⟩,⟨⟨(R u76 Z796 76),Z5220,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1658 u94 94),(R Z5770 u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2538 121),Z7385,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4064,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z5235,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5776,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7418,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4322,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5368,Z1032,Z1032⟩,⟨Z1829,(R Z6254 u28 28),Z1829,Z1829⟩,⟨(R u126 Z2803 126),(R Z7735 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4500,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),Z5482,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1987 7),Z6634,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z625,Z4925,Z625,Z625⟩,⟨Z1433,Z5630,Z1433,Z1433⟩,⟨(R (R Z2183 u108 108) u110 110),Z6976,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4200,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),Z5273,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,Z5835,Z1726,Z1726⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7502 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z288,Z4363,Z288,Z288⟩,⟨Z1072,Z5395,Z1072,Z1072⟩,⟨Z1873,(R Z6362 u28 28),Z1873,Z1873⟩,⟨Z2838,(R Z7778 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),(R Z4561 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5509,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2023 71),Z6787,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z4960,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z5665 u112 112),Z1490,Z1490⟩,⟨Z2295,Z7196,Z2295,Z2295⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5315,Z909,Z909⟩,⟨Z1756,Z5970,Z1756,Z1756⟩,⟨(R u116 Z2700 116),(R Z7568 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4413,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),Z5419,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1919,Z6438,Z1919,Z1919⟩,Z2874⟩,⟨⟨(R u74 Z484 74),Z4632,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1282,Z5548,Z1282,Z1282⟩,⟨Z2055,Z6856,Z2055,Z2055⟩,Z3319⟩,⟨⟨(R u7 Z720 7),Z5018,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1582,(R Z5691 u112 112),Z1582,Z1582⟩,⟨(R Z2347 u125 125),Z7308,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4288 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5338,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1791 u43 43),Z6050,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7618,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),Z4463,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5451,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1956,(R Z6542 u28 28),Z1956,Z1956⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z4679,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1384,Z5587,Z1384,Z1384⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6921,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3380⟩,⟨⟨Z768,Z5200,Z768,Z768⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5736 u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7349 u108 108),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4092,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7447 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4332,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5374,Z1046,Z1046⟩,⟨Z1845,Z6298,Z1845,Z1845⟩,⟨(R u126 Z2812 126),(R Z7743 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4514,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,(R Z5488 u112 112),Z1217,Z1217⟩,⟨(R u7 Z1995 7),Z6662,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z632,Z4940,Z632,Z632⟩,⟨(R u84 Z1438 84),Z5645,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2233 107),(R Z6988 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4211,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5287,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1734,(R Z5841 u112 112),Z1734,Z1734⟩,⟨(R u116 Z2642 116),Z7513,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z292,Z4376,Z292,Z292⟩,⟨Z1076,(R Z5400 u112 112),Z1076,Z1076⟩,⟨Z1893,Z6382,Z1893,Z1893⟩,⟨Z2852,Z7798,Z2852,Z2852⟩⟩,⟨⟨(R u76 (R u74 Z469 74) 76),Z4566,(R u76 (R u74 Z469 74) 76),(R u76 (R u74 Z469 74) 76)⟩,⟨(R u57 Z1248 57),Z5522,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,(R Z6808 u28 28),Z2036,Z2036⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u74 Z679 74),Z4975,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5669,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7228 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4260,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R Z5320 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1760,Z5986,Z1760,Z1760⟩,⟨(R u116 Z2704 116),Z7582,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4422,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),Z5435,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1923,Z6462,Z1923,Z1923⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z493,Z4644,Z493,Z493⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z5566 u112 112),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2068,Z6864,Z2068,Z2068⟩,Z3328⟩,⟨⟨(R u71 Z733 71),(R Z5040 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1586 127),Z5696,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),(R Z7316 u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3661⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4295,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5350,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u107 Z1799 107),Z6066,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2749,Z7637,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z335 7),Z4474,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5458,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1966,(R Z6558 u28 28),Z1966,Z1966⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 (R u74 Z584 74) 76),Z4688,(R u76 (R u74 Z584 74) 76),(R u76 (R u74 Z584 74) 76)⟩,⟨(R Z1392 u123 123),Z5592,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6927,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386⟩,⟨⟨(R Z779 u12 12),Z5206,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1640,Z5748,Z1640,Z1640⟩,⟨Z2507,(R (R Z7358 u28 28) u108 108),Z2507,Z2507⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4106,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5251 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5820 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7455,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z266,(R Z4344 u112 112),Z266,Z266⟩,⟨Z1051,Z5378,Z1051,Z1051⟩,⟨Z1851,Z6318,Z1851,Z1851⟩,⟨(R u126 Z2818 126),(R Z7754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z386,Z4532,Z386,Z386⟩,⟨Z1222,(R Z5492 u112 112),Z1222,Z1222⟩,⟨(R u71 Z2010 71),Z6717,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z644,Z4946,Z644,Z644⟩,⟨Z1461,Z5655,Z1461,Z1461⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6995 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4224,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z5293 u112 112),Z899,Z899⟩,⟨Z1743,Z5854,Z1743,Z1743⟩,⟨Z2655,Z7533,Z2655,Z2655⟩⟩,⟨⟨Z296,Z4391,Z296,Z296⟩,⟨Z1088,Z5405,Z1088,Z1088⟩,⟨Z1899,Z6406,Z1899,Z1899⟩,⟨(R u127 Z2859 127),(R Z7823 u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u74 Z476 74),Z4575,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1268 121),Z5527,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,Z6833,Z2044,Z2044⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4992,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1556,Z5682,Z1556,Z1556⟩,⟨Z2332,Z7259,Z2332,Z2332⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4272,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z5324,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1764,Z6002,Z1764,Z1764⟩,⟨(R u116 Z2709 116),(R Z7591 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4432,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5441,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,(R Z6494 u28 28),Z1931,Z1931⟩,(R u116 Z2910 116)⟩,⟨⟨(R Z519 u43 43),(R Z4654 u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1341,(R Z5570 u112 112),Z1341,Z1341⟩,⟨(R Z2077 u112 112),Z6871,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3355⟩,⟨⟨(R u71 Z742 71),Z5048,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1594 127),Z5703,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u107 Z2440 107),(R Z7333 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3691⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4305,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1013 84),(R Z5356 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1814,(R Z6086 u108 108),Z1814,Z1814⟩,⟨Z2761,(R (R Z7648 u28 28) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),(R Z4486 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,Z5462,Z1184,Z1184⟩,⟨Z1973,Z6578,Z1973,Z1973⟩,(R u121 Z2952 121)⟩,⟨⟨Z602,Z4703,Z602,Z602⟩,⟨(R u76 Z1423 76),(R Z5610 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2128 121),(R Z6949 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3424⟩,⟨⟨(R u76 Z785 76),(R Z5215 u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1654 u94 94),Z5766,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2518 57),Z7377,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,Z5256,Z859,Z859⟩,⟨Z1718,Z5826,Z1718,Z1718⟩,⟨(R u116 Z2602 116),Z7476,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z270,Z4351,Z270,Z270⟩,⟨Z1058,Z5391,Z1058,Z1058⟩,⟨(R u116 Z1860 116),Z6338,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2828,(R (R Z7759 u28 28) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4543,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1226 84),Z5497,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2018 71),Z6758,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3200 126)⟩,⟨⟨Z651,Z4950,Z651,Z651⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5659,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2256,Z7003,Z2256,Z2256⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4239,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z5304,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1750,Z5864,Z1750,Z1750⟩,⟨(R u116 Z2695 116),Z7552,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4400,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5410,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1905,Z6422,Z1905,Z1905⟩,(R u127 Z2865 127)⟩,⟨⟨(R u76 (R u74 Z480 74) 76),Z4584,(R u76 (R u74 Z480 74) 76),(R u76 (R u74 Z480 74) 76)⟩,⟨(R u121 Z1276 121),Z5540,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2050,(R Z6843 u28 28),Z2050,Z2050⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z713 7),Z5000,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u63 63),(R Z5687 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7283 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4283,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z5333 u112 112),Z969,Z969⟩,⟨(R Z1787 u43 43),Z6018,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2713 116),(R Z7596 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4444 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5447 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6514,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4660 u112 112),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5578,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2081 u112 112),Z6911,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3373⟩,⟨⟨(R u71 Z749 71),Z5193,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,Z5715,Z1600,Z1600⟩,⟨Z2459,Z7338,Z2459,Z2459⟩,Z3725⟩⟩,⟨⟨⟨Z194,Z4315,Z194,Z194⟩,⟨(R u84 Z1017 84),Z5360,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z6198,Z1822,Z1822⟩,⟨(R Z2769 u125 125),(R Z7669 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4491,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,Z5469,Z1202,Z1202⟩,⟨Z1977,Z6606,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨Z615,Z4722,Z615,Z615⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5615,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z6961 u28 28),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3441⟩,⟨⟨Z798,Z5223,Z798,Z798⟩,⟨Z1659,(R Z5771 u112 112),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z7387,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4068,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5237,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7438,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4324,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,Z5369,Z1038,Z1038⟩,⟨Z1831,Z6258,Z1831,Z1831⟩,⟨(R u126 Z2806 126),(R (R Z7737 u28 28) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4504,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,Z5484,Z1210,Z1210⟩,⟨(R u7 Z1990 7),(R Z6638 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z628,Z4929,Z628,Z628⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5636 u112 112),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u107 Z2226 107),(R Z6978 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4203,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z886 u20 20),Z5275,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1729,(R Z5838 u112 112),Z1729,Z1729⟩,⟨(R (R Z2635 u52 52) u179 179),Z7503,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z289,Z4364,Z289,Z289⟩,⟨Z1073,(R Z5397 u112 112),Z1073,Z1073⟩,⟨Z1876,Z6366,Z1876,Z1876⟩,⟨(R Z2849 u63 63),Z7782,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4562 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5517,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z6794,Z2030,Z2030⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4962,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5666,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2310,Z7209,Z2310,Z2310⟩,Z3522⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4255,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z910,Z5316,Z910,Z910⟩,⟨Z1757,Z5974,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7570,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4414,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),Z5429,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1920,Z6446,Z1920,Z1920⟩,Z2878⟩,⟨⟨(R u74 Z485 74),Z4636,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1288,Z5549,Z1288,Z1288⟩,⟨Z2057,Z6858,Z2057,Z2057⟩,Z3321⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1583 127),Z5693,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2401,Z7309,Z2401,Z2401⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z4291,Z141,Z141⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5340,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1792,Z6054,Z1792,Z1792⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7619 u108 108),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),Z4464,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5452,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,(R Z6546 u28 28),Z1957,Z1957⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 (R u74 Z575 74) 76),Z4683,(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨(R Z1389 u123 123),Z5588,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2115 121),(R Z6922 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨Z772,(R Z5201 u112 112),Z772,Z772⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5738,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7353 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4096 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5247,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5817 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,(R Z7448 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z247,Z4339,Z247,Z247⟩,⟨Z1047,(R Z5375 u112 112),Z1047,Z1047⟩,⟨(R u116 Z1847 116),Z6306,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2813 126),(R Z7748 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4528 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R Z5489 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1996 7),(R Z6674 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨Z635,Z4941,Z635,Z635⟩,⟨(R u76 Z1439 76),Z5648,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6992 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4212,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5289,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1735,(R Z5845 u112 112),Z1735,Z1735⟩,⟨(R u116 Z2645 116),Z7516,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z293,Z4379,Z293,Z293⟩,⟨Z1077,(R Z5401 u112 112),Z1077,Z1077⟩,⟨Z1894,(R Z6386 u108 108),Z1894,Z1894⟩,⟨(R u127 Z2853 127),(R Z7799 u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u76 (R u74 Z470 74) 76),Z4567,(R u76 (R u74 Z470 74) 76),(R u76 (R u74 Z470 74) 76)⟩,⟨(R u57 Z1250 57),Z5524,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2038,Z6812,Z2038,Z2038⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z680,Z4977,Z680,Z680⟩,⟨Z1553,Z5670,Z1553,Z1553⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7232,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4263,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z5321,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1761,(R Z5990 u28 28),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7588 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4427,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z5436 u112 112),Z1129,Z1129⟩,⟨Z1924,Z6466,Z1924,Z1924⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z514 u12 12),(R Z4650 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5567 u112 112),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2069,(R Z6865 u108 108),Z2069,Z2069⟩,Z3351⟩,⟨⟨(R u71 Z736 71),Z5042,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1588 127),Z5698,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7320,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4298,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1010 84),Z5352,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u107 Z1802 107),Z6070,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2755,(R Z7639 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z336 7),Z4475,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5459,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1969,(R Z6566 u28 28),Z1969,Z1969⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z589 76),Z4695,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1393 u123 123),Z5593,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6928 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388⟩,⟨⟨(R Z780 u12 12),Z5210,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1642,Z5750,Z1642,Z1642⟩,⟨(R u57 Z2509 57),Z7364,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4108,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5252,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z5821 u112 112),Z1706,Z1706⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7468,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z267,Z4346,Z267,Z267⟩,⟨Z1053,Z5379,Z1053,Z1053⟩,⟨(R u116 Z1854 116),Z6322,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2821,(R (R Z7755 u28 28) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z387,Z4535,Z387,Z387⟩,⟨Z1223,Z5494,Z1223,Z1223⟩,⟨(R u71 Z2012 71),Z6719,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z646,Z4947,Z646,Z646⟩,⟨Z1464,(R Z5656 u112 112),Z1464,Z1464⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6996 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4227 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z5294 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨Z2658,Z7540,Z2658,Z2658⟩⟩,⟨⟨Z297,Z4392,Z297,Z297⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5406,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1900,(R Z6410 u28 28),Z1900,Z1900⟩,⟨(R u127 Z2860 127),Z7836,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 (R u74 Z477 74) 76),Z4576,(R u76 (R u74 Z477 74) 76),(R u76 (R u74 Z477 74) 76)⟩,⟨(R u121 Z1270 121),Z5528,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,(R Z6840 u28 28),Z2046,Z2046⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z705,(R Z4995 u112 112),Z705,Z705⟩,⟨Z1558,Z5683,Z1558,Z1558⟩,⟨Z2334,Z7266,Z2334,Z2334⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4273,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z5325,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7592 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4440,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z5443,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z6498,Z1937,Z1937⟩,Z2913⟩,⟨⟨(R u76 Z522 76),(R Z4655 u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1355,Z5572,Z1355,Z1355⟩,⟨(R Z2078 u112 112),Z6873,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3357⟩,⟨⟨(R u71 Z745 71),Z5049,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1595 127),Z5705,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2441 127),Z7335,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3692⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4306,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5357,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1818,Z6174,Z1818,Z1818⟩,⟨Z2764,Z7654,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),(R Z4487 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R Z5466 u112 112),Z1191,Z1191⟩,⟨(R Z1974 u110 110),(R Z6586 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨Z603,Z4704,Z603,Z603⟩,⟨(R u84 Z1425 84),Z5612,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,Z3425⟩,⟨⟨(R u76 Z790 76),Z5216,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1655 u94 94),(R Z5768 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2524 57),(R Z7379 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4194,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5266,Z864,Z864⟩,⟨Z1720,Z5829,Z1720,Z1720⟩,⟨Z2611,Z7478,Z2611,Z2611⟩⟩,⟨⟨Z271,Z4356,Z271,Z271⟩,⟨Z1064,Z5392,Z1064,Z1064⟩,⟨(R u116 Z1863 116),Z6350,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2829,(R Z7760 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4546,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1228,Z5501,Z1228,Z1228⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3201 126)⟩,⟨⟨Z652,Z4954,Z652,Z652⟩,⟨Z1484,Z5660,Z1484,Z1484⟩,⟨Z2259,Z7010,Z2259,Z2259⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4243,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5305,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1751,Z5866,Z1751,Z1751⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7553 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4403,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,Z5412,Z1108,Z1108⟩,⟨Z1909,Z6426,Z1909,Z1909⟩,(R u127 Z2866 127)⟩,⟨⟨(R u76 (R u74 Z481 74) 76),(R Z4624 u112 112),(R u76 (R u74 Z481 74) 76),(R u76 (R u74 Z481 74) 76)⟩,⟨(R u121 Z1277 121),(R Z5544 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,(R (R Z6844 u28 28) u108 108),Z2052,Z2052⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z714 7),Z5010,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1579 u63 63),(R Z5688 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7297 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4284,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z5334,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,Z6026,Z1788,Z1788⟩,⟨Z2719,Z7599,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),Z4447,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5448,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6518 u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4666 u112 112),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5579,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2082 u112 112),Z6918,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3375⟩,⟨⟨(R u71 Z751 71),Z5194,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z5725 u112 112),Z1606,Z1606⟩,⟨Z2461,(R Z7339 u108 108),Z2461,Z2461⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4316,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5361,Z1023,Z1023⟩,⟨Z1823,Z6202,Z1823,Z1823⟩,⟨(R Z2770 u125 125),(R Z7691 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4492,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),Z5470,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),Z6610,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z618,Z4723,Z618,Z618⟩,⟨(R u84 Z1429 84),(R Z5625 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6965,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨(R u76 Z801 76),Z5227,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1663 1),(R Z5772 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z7405,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4072,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),Z5239,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),Z5781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R Z7444 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4328,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,Z5370,Z1041,Z1041⟩,⟨Z1833,(R Z6278 u108 108),Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R Z7741 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4506,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,Z5485,Z1212,Z1212⟩,⟨(R u7 Z1992 7),Z6654,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z629,Z4935,Z629,Z629⟩,⟨(R u84 Z1435 84),Z5638,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2228 107),Z6983,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4207,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R Z5285 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1730,(R Z5839 u112 112),Z1730,Z1730⟩,⟨(R (R Z2636 u52 52) u179 179),Z7506,(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩⟩,⟨⟨Z290,Z4371,Z290,Z290⟩,⟨Z1074,(R Z5398 u112 112),Z1074,Z1074⟩,⟨Z1879,Z6370,Z1879,Z1879⟩,⟨(R Z2850 u63 63),(R Z7783 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4563 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5519,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2032,Z6795,Z2032,Z2032⟩,(R u127 Z3247 127)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z4964,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5667,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2313,(R Z7217 u28 28),Z2313,Z2313⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4256,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,Z5317,Z915,Z915⟩,⟨Z1758,Z5978,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7572,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4415,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),Z5432,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1921,Z6450,Z1921,Z1921⟩,Z2888⟩,⟨⟨(R u74 Z486 74),Z4642,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5562,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2059,(R Z6859 u108 108),Z2059,Z2059⟩,Z3322⟩,⟨⟨(R u7 Z723 7),Z5034,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5694,Z1584,Z1584⟩,⟨Z2403,(R Z7310 u28 28),Z2403,Z2403⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4292,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R Z5345 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1793 107),Z6058,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7623 u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),Z4470,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5454,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,(R Z6550 u28 28),Z1962,Z1962⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z577 76),Z4684,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1390 u123 123),Z5590,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 Z2117 121),Z6923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨Z774,Z5203,Z774,Z774⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5741,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7356 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4098,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5818 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7449 u28 28) u108 108),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z261,Z4340,Z261,Z261⟩,⟨Z1049,Z5376,Z1049,Z1049⟩,⟨Z1848,(R Z6310 u28 28),Z1848,Z1848⟩,⟨(R u126 Z2815 126),(R Z7749 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4530,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),(R Z5490 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1997 7),(R Z6690 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z638,Z4942,Z638,Z638⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5650,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6993 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4215,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z5290,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1739,(R Z5848 u112 112),Z1739,Z1739⟩,⟨(R u116 Z2649 116),(R Z7518 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z294,Z4380,Z294,Z294⟩,⟨Z1079,Z5403,Z1079,Z1079⟩,⟨Z1895,Z6390,Z1895,Z1895⟩,⟨Z2854,(R Z7808 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u74 Z472 74),Z4568,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 Z1251 57),(R Z5525 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2041,Z6818,Z2041,Z2041⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u74 Z683 74),Z4989,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1554,(R Z5680 u112 112),Z1554,Z1554⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7242,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3548⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4264,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z942 u20 20),Z5322,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1762,Z5994,Z1762,Z1762⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7589 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4430,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z5437,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z6470,Z1925,Z1925⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4651 u112 112),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u74 Z1322 74),(R Z5568 u112 112),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2072,Z6869,Z2072,Z2072⟩,Z3352⟩,⟨⟨(R u71 Z739 71),Z5044,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1589 127),Z5699,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u107 Z2438 107),(R Z7322 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4299,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5353,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u107 Z1805 107),Z6074,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2757,(R Z7646 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),Z4476,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5460,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u110 110),Z6570,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4699,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1421,Z5596,Z1421,Z1421⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6936 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390⟩,⟨⟨Z782,Z5211,Z782,Z782⟩,⟨Z1652,(R Z5761 u112 112),Z1652,Z1652⟩,⟨(R u57 Z2512 57),Z7365,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4113,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5253,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨(R u116 Z2589 116),(R Z7470 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z268,Z4347,Z268,Z268⟩,⟨Z1054,Z5380,Z1054,Z1054⟩,⟨(R u116 Z1856 116),Z6326,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2825,(R Z7756 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4539,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5495,Z1224,Z1224⟩,⟨(R u71 Z2013 71),Z6720,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 Z3115 116)⟩,⟨⟨Z647,Z4948,Z647,Z647⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5657,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2253,(R (R Z6997 u28 28) u108 108),Z2253,Z2253⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4228 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z5296 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1746,Z5858,Z1746,Z1746⟩,⟨(R Z2665 u123 123),Z7546,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z298,(R Z4396 u112 112),Z298,Z298⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5408,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1902,Z6414,Z1902,Z1902⟩,⟨(R u127 Z2862 127),(R Z7845 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 (R u74 Z478 74) 76),Z4582,(R u76 (R u74 Z478 74) 76),(R u76 (R u74 Z478 74) 76)⟩,⟨(R u121 Z1271 121),Z5529,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,(R Z6841 u28 28),Z2047,Z2047⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z707 7),Z4996,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1564,Z5684,Z1564,Z1564⟩,⟨Z2336,(R Z7274 u108 108),Z2336,Z2336⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4274,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),Z5328,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1766,Z6010,Z1766,Z1766⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z7593 u28 28) u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4441 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z5444,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6502,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2914⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4658 u112 112),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1358,Z5574,Z1358,Z1358⟩,⟨Z2079,(R Z6874 u108 108),Z2079,Z2079⟩,Z3359⟩,⟨⟨(R u71 Z746 71),Z5052,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1597 127),(R Z5710 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7336,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4307,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5358,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1819,Z6190,Z1819,Z1819⟩,⟨(R Z2766 u125 125),Z7660,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4489,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1197,Z5467,Z1197,Z1197⟩,⟨(R Z1975 u110 110),Z6598,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨Z605,Z4711,Z605,Z605⟩,⟨(R u76 Z1426 76),Z5613,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2138,Z6953,Z2138,Z2138⟩,Z3427⟩,⟨⟨(R u76 Z795 76),Z5217,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1656 u94 94),(R Z5769 u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2535 121),Z7383,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4195,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,(R Z5270 u112 112),Z871,Z871⟩,⟨Z1723,Z5830,Z1723,Z1723⟩,⟨Z2613,(R Z7491 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z286,Z4359,Z286,Z286⟩,⟨Z1067,Z5393,Z1067,Z1067⟩,⟨(R Z1866 u108 108),Z6354,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2831,Z7770,Z2831,Z2831⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4548,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1232,Z5504,Z1232,Z1232⟩,⟨(R u71 Z2021 71),(R Z6783 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3204 126)⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨Z1485,Z5661,Z1485,Z1485⟩,⟨(R (R Z2264 u12 12) u43 43),Z7016,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z5308,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1752,Z5954,Z1752,Z1752⟩,⟨(R u116 Z2698 116),Z7554,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4408,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,Z5413,Z1114,Z1114⟩,⟨Z1911,Z6430,Z1911,Z1911⟩,(R u127 Z2868 127)⟩,⟨⟨(R u76 (R u74 Z482 74) 76),Z4628,(R u76 (R u74 Z482 74) 76),(R u76 (R u74 Z482 74) 76)⟩,⟨(R u121 Z1279 121),Z5545,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,(R Z6847 u28 28),Z2053,Z2053⟩,Z3317⟩,⟨⟨(R u7 Z716 7),Z5016,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1580,(R Z5689 u112 112),Z1580,Z1580⟩,⟨(R (R Z2345 u110 110) u125 125),Z7301,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4286 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5335,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1789 u43 43),Z6042,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2735,Z7606,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),Z4451,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5449,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,(R Z6534 u28 28),Z1951,Z1951⟩,Z2924⟩,⟨⟨(R u107 Z535 107),(R Z4668 u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1373,Z5582,Z1373,Z1373⟩,⟨Z2083,Z6919,Z2083,Z2083⟩,Z3376⟩,⟨⟨Z758,Z5196,Z758,Z758⟩,⟨Z1614,Z5730,Z1614,Z1614⟩,⟨Z2463,Z7347,Z2463,Z2463⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4319,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,Z5363,Z1025,Z1025⟩,⟨Z1825,Z6210,Z1825,Z1825⟩,⟨(R Z2771 u125 125),Z7699,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4494,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z5471,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6614 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z620,Z4724,Z620,Z620⟩,⟨(R u84 Z1431 84),Z5626,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z6972 u28 28),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3445⟩,⟨⟨(R Z808 u112 112),(R Z5228 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),(R Z7413 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31657 ok31657)
