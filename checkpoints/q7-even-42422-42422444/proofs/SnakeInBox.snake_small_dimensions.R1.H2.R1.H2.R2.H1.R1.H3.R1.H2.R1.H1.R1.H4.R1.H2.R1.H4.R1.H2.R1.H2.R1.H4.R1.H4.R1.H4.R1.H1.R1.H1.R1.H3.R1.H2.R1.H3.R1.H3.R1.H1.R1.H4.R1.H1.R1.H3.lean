import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s20915 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486322023603420708908) (lf 90117) (lf 90117)) (node (lf 11879637157) (lf 828743704423596040) (lf 11879637157) (lf 11879637157)) (lf 99740291179273090748661770) (lf 3211529)) (node (node (lf 1155085) (lf 963869283418030132) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 909835981346619414) (lf 12819226791) (lf 12819226791)) (lf 5704818709) (lf 3440961)) (node (node (lf 12147957909) (lf 8486457146985404858440) (lf 12147957909) (lf 12147957909)) (lf 12953526425) (lf 15101321435) (lf 1026915282100977708)) (node (node (lf 2214846487) (lf 1117019159479009382) (lf 2214846487) (lf 2214846487)) (lf 46734412161093) (lf 1648378493358686254) (lf 7896017195049270280216))) (node (node (node (lf 1335431) (lf 8486403088396713525292) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 828755799051681800) (lf 1400875) (lf 1400875)) (lf 13758931085) (lf 3195157)) (node (node (lf 647215) (lf 918834386655871030) (lf 647215) (lf 647215)) (node (lf 1450129) (lf 999900283486847014) (lf 1450129) (lf 1450129)) (lf 135254830145746) (lf 3178841)) (node (node (lf 1253401) (lf 1117002666804592712) (lf 1253401) (lf 1253401)) (lf 855786745484361882) (lf 15504023779) (lf 954868683179196480)) (node (node (lf 12953329817) (lf 1103472078054785036) (lf 12953329817) (lf 12953329817)) (lf 125907571875973) (lf 1859795) (lf 7896071238244798824472))) (node (node (node (lf 10000343173) (lf 8265105209906579554348) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 891787499989942280) (lf 26941055131661) (lf 26941055131661)) (lf 16040714443) (lf 3244321)) (node (node (lf 9731940489) (lf 918836585679126586) (lf 9731940489) (lf 9731940489)) (lf 29140480991253) (lf 6510256153) (lf 3309935)) (node (node (lf 87971199090824) (lf 1035940071595622476) (lf 87971199090824) (lf 87971199090824)) (lf 12819325111) (lf 61029942616103) (lf 1035940071326973963)) (node (node (lf 12013887651) (lf 1103475378200330276) (lf 12013887651) (lf 12013887651)) (lf 98531217821735768159698950) (lf 2023655) (lf 918817893981454360))) (node (node (node (lf 1630343) (lf 7822320306140008218676) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 666609717644263436) (lf 3288719399) (lf 3288719399)) (lf 1646737) (lf 3244337)) (node (node (lf 12013707411) (lf 9150539929242110165056) (lf 12013707411) (lf 12013707411)) (lf 11437512780695877238806) (lf 999920078253867210) (lf 810731504870522904)) (node (node (lf 10403094669) (lf 8412724221582542372950) (lf 10403094669) (lf 10403094669)) (lf 869299194305052832) (lf 66527500755045) (lf 1117018060974129252)) (node (node (lf 15369412773) (lf 134703329247300) (lf 15369412773) (lf 15369412773)) (lf 7047028807) (lf 16577716415) (lf 1008889886529028120)))) (node (node (node (node (lf 155659) (lf 7822284272944942678060) (lf 155659) (lf 155659)) (node (lf 11879637129) (lf 891787497707847688) (lf 11879637129) (lf 11879637129)) (lf 119860593524939) (lf 3326217)) (node (node (lf 9887797121270329483274) (lf 9150593965840568942644) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11215908654132681342992) (lf 828753601236353050) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1098999269653364884) (lf 3195205)) (node (node (lf 12147925125) (lf 8412679177889687191624) (lf 12147925125) (lf 12147925125)) (lf 1531963) (lf 14967070927) (lf 900818890580885556)) (node (node (lf 4228112411) (lf 1103469878763061256) (lf 4228112411) (lf 4228112411)) (lf 97926090784102505085681668) (lf 1958095) (lf 9150395792063801491480))) (node (node (node (lf 1597603) (lf 7896125292435443646508) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 7305703361494888349704) (lf 58827831894059) (lf 58827831894059)) (lf 5302214727) (lf 3211543)) (node (node (lf 1695889) (lf 954863183674900534) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 891806191687614506) (lf 3959857203) (lf 3959857203)) (lf 6510272597) (lf 3318163)) (node (node (lf 18143619768329) (lf 954875278302806092) (lf 18143619768329) (lf 18143619768329)) (lf 12953559221) (lf 15504007331) (lf 918844284206678088)) (node (node (lf 15101075617) (lf 134699570495500) (lf 15101075617) (lf 15101075617)) (lf 125908377182341) (lf 2040053) (lf 7822320290746845429784))) (node (node (node (lf 11074117765) (lf 8412724198492798189612) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 5682263784414951669772) (lf 3288702989) (lf 3288702989)) (lf 13893214409) (lf 3162407)) (node (node (lf 10805715081) (lf 7822320312737077985344) (lf 10805715081) (lf 10805715081)) (lf 101716973625493) (lf 8120967241) (lf 3252619)) (node (node (lf 1269787) (lf 8412679184486756958292) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 131407143526599) (lf 1026937272333533268)) (node (node (lf 55528894341157) (lf 1103490771363348516) (lf 55528894341157) (lf 55528894341157)) (lf 127008023060679) (lf 16577781943) (lf 8412670144302153367576))) (node (node (node (lf 9740205138888510980100) (lf 9150485879449511854132) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 891789699013197836) (lf 4228243499) (lf 4228243499)) (lf 6107603027) (lf 3424565)) (node (node (lf 945853788618653843) (lf 8412724209487914467392) (lf 945853788618653843) (lf 945853788618653843)) (lf 1107986675685277862) (lf 14832853205) (lf 918817895927611416)) (node (node (lf 14832378005) (lf 8486529212276024311894) (lf 14832378005) (lf 14832378005)) (lf 5033730115) (lf 1621353597059760200) (lf 136348502524010)) (node (node (lf 125905692565637) (lf 134702925938750) (lf 125905692565637) (lf 125905692565637)) (lf 4899512329) (lf 16510599358) (lf 9150611964845915668504)))) (node (node (node (node (lf 548883) (lf 8412580083304722071596) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 828750301493461000) (lf 12416491657) (lf 12416491657)) (lf 42336231399437) (lf 3260685)) (node (node (lf 13758734477) (lf 7822320307239519846454) (lf 13758734477) (lf 13758734477)) (node (lf 11879702701) (lf 828753601907441700) (lf 11879702701) (lf 11879702701)) (lf 1761367) (lf 3211591)) (node (node (lf 7822230218758660702340) (lf 8412724213885960978504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105016045559979) (lf 6510338081) (lf 900819990092513334)) (node (node (lf 6375858207) (lf 134702523547656) (lf 6375858207) (lf 6375858207)) (lf 125907571876035) (lf 1666396739890462770) (lf 7896026202248525037592))) (node (node (node (lf 1409359877) (lf 918828889097732140) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 909828288926007304) (lf 102816082665643) (lf 102816082665643)) (lf 7449731143) (lf 3326231)) (node (node (lf 113261375783046) (lf 963870382929657910) (lf 113261375783046) (lf 113261375783046)) (node (lf 12550840499) (lf 891817186803892286) (lf 12550840499) (lf 12550840499)) (lf 6510272585) (lf 3514795)) (node (node (lf 2214797333) (lf 963882477557563468) (lf 2214797333) (lf 2214797333)) (lf 1548469) (lf 13134550210374361710628) (lf 1008916276754251848)) (node (node (lf 2617548835) (lf 1103490770289606676) (lf 2617548835) (lf 2617548835)) (lf 8412670170696942895236) (lf 2023543) (lf 8486403077401597247512))) (node (node (node (lf 13221798021) (lf 8486529189186280128556) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 6272559594774731063308) (lf 95119232770189) (lf 95119232770189)) (lf 1843407) (lf 3309863)) (node (node (lf 1319057) (lf 9150485886046581620800) (lf 1319057) (lf 1319057)) (lf 9002857884217955877012) (lf 12691792315561036808216) (lf 3449251)) (node (node (lf 12550627475) (lf 8486511196778003169364) (lf 12550627475) (lf 12550627475)) (lf 175926222913568) (lf 135805726941351) (lf 1008923973335646294)) (node (node (lf 12148056227) (lf 1103490771497566246) (lf 12148056227) (lf 12148056227)) (lf 8486430125394151096454) (lf 16712122612) (lf 8043744270026546003992))) (node (node (node (lf 10268844169) (lf 918833287144243252) (lf 10268844169) (lf 10268844169)) (node (lf 7449600047) (lf 891797393312530454) (lf 7449600047) (lf 7449600047)) (lf 14295916739) (lf 3391803)) (node (node (lf 10182981044251920580612) (lf 1035933474525855808) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12416639157) (lf 1843421) (lf 1026904286984699928)) (node (node (lf 14832279693) (lf 1117010363385987158) (lf 14832279693) (lf 14832279693)) (lf 14161584323) (lf 876645) (lf 7822194189957278826520)) (node (node (lf 10847144907794593103878) (lf 134703462809670) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 110514274869385) (lf 3227907) (lf 8412526040109193527340)))) (node (node (node (node (lf 1204357) (lf 7822320301741961707564) (lf 1204357) (lf 1204357)) (node (lf 96768164659336) (lf 7305649318299359805448) (lf 96768164659336) (lf 96768164659336)) (lf 14832738507) (lf 3260687)) (node (node (lf 647185) (lf 9150485880549023481910) (lf 647185) (lf 647185)) (node (lf 1450157) (lf 855785095410728998) (lf 1450157) (lf 1450157)) (lf 52232641372183) (lf 3342663)) (node (node (lf 84023517438318590189256710) (lf 8486529204579442917448) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 102816351084699) (lf 15101304993) (lf 1116992772206690358)) (node (node (lf 10625756950164884619280) (lf 1103503963624030216) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 117111747322053) (lf 2007219) (lf 7822257240352062128152))) (node (node (node (lf 4630618117) (lf 8412670155297269645356) (lf 4630618117) (lf 4630618117)) (node (lf 102266259734699) (lf 7305793433487435923464) (lf 102266259734699) (lf 102266259734699)) (lf 1827023) (lf 3277083)) (node (node (lf 3288473613) (lf 1026920777712959542) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 999907975907491910) (lf 12282388643) (lf 12282388643)) (lf 5839069209) (lf 3309929)) (node (node (lf 101715631349909) (lf 1008918473831350348) (lf 101715631349909) (lf 101715631349909)) (lf 96111964126363120197550110) (lf 1099004218327990436) (lf 1117002667811340360)) (node (node (lf 11476967587) (lf 134703462531094) (lf 11476967587) (lf 11476967587)) (lf 98530627489893313900199942) (lf 2040055) (lf 7896125281440327368728))) (node (node (node (lf 319495) (lf 9150620983040286703660) (lf 319495) (lf 319495)) (node (lf 846773498580123788) (lf 7231790286609372577804) (lf 846773498580123788) (lf 846773498580123788)) (lf 1843405) (lf 3244331)) (node (node (lf 1812111379) (lf 7896161332227578953792) (lf 1812111379) (lf 1812111379)) (lf 34638307581975) (lf 52232909840411) (lf 3219847)) (node (node (lf 119859250946194) (lf 1026937270387376212) (lf 119859250946194) (lf 119859250946194)) (lf 106115691389089) (lf 1108016365720846502) (lf 1026943869403299936)) (node (node (lf 12148121765) (lf 1103489672254357546) (lf 12148121765) (lf 12148121765)) (lf 1646665) (lf 2007261) (lf 963853890255241240))) (node (node (node (lf 106507) (lf 954862084163272756) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 891806189405683734) (lf 16040468655) (lf 16040468655)) (lf 14430134419) (lf 3309887)) (node (node (lf 117108257235091) (lf 9150503904843137646664) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703129) (lf 1826911) (lf 900814492534374444)) (node (node (lf 990895282853200012) (lf 1117015860944126048) (lf 990895282853200012) (lf 990895282853200012)) (lf 15235342531) (lf 827437) (lf 774702705905336344)) (node (node (lf 12282355879) (lf 828739306377019400) (lf 12282355879) (lf 12282355879)) (lf 1663051) (lf 3326211) (lf 7527091331768779194412))))) (node (node (node (node (node (lf 155653) (lf 8412553061706957799468) (lf 155653) (lf 155653)) (node (lf 12416508069) (lf 7305577260705321746440) (lf 12416508069) (lf 12416508069)) (lf 99740291233317385788735498) (lf 3227913)) (node (node (lf 9887652990688889487364) (lf 9150548929844295155764) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 999907975236206614) (lf 16040452263) (lf 16040452263)) (lf 117112149942421) (lf 3522881)) (node (node (lf 14295441557) (lf 954873079279550536) (lf 14295441557) (lf 14295441557)) (lf 16711688377) (lf 15101321431) (lf 1035922479140667403)) (node (node (lf 4228128799) (lf 1103458883646619656) (lf 4228128799) (lf 4228128799)) (lf 55530505183301) (lf 1958119) (lf 8264952076524132401176))) (node (node (node (lf 1597575) (lf 900814490588217388) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 7305676339897124077576) (lf 58827026571307) (lf 58827026571307)) (lf 14832738445) (lf 3227925)) (node (node (lf 81605370723245044590002182) (lf 7896161326730020814902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 101166210678822) (lf 12953460881) (lf 12953460881)) (lf 135254360342726) (lf 3227993)) (node (node (lf 18143619768341) (lf 7896161338824648720460) (lf 18143619768341) (lf 18143619768341)) (lf 12685107381) (lf 15369789635) (lf 963875882433953856)) (node (node (lf 15100813465) (lf 1103475376589717516) (lf 15100813465) (lf 15100813465)) (lf 125908377247941) (lf 1859763) (lf 8265006119719660945432))) (node (node (node (lf 11074084997) (lf 8412679162496524402732) (lf 11074084997) (lf 11074084997)) (node (lf 3288703019) (lf 8781541966586139164680) (lf 3288703019) (lf 3288703019)) (lf 14966972615) (lf 3277089)) (node (node (lf 10805715085) (lf 8412679170193105797178) (lf 10805715085) (lf 10805715085)) (lf 169328347856932) (lf 8120868937) (lf 3342703)) (node (node (lf 101165808427156) (lf 9150621000632472748108) (lf 101165808427156) (lf 101165808427156)) (lf 12819325103) (lf 57731273252903) (lf 1117004866834595916)) (node (node (lf 15235113123) (lf 1103478676735262756) (lf 15235113123) (lf 15235113123)) (lf 118210990497987) (lf 2023639) (lf 9150503878454858579992))) (node (node (node (lf 1122313) (lf 7896107282434980642868) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 8781316788803793485836) (lf 4228259887) (lf 4228259887)) (lf 1843345) (lf 3260721)) (node (node (lf 14161191059) (lf 8412679173491640680512) (lf 14161191059) (lf 14161191059)) (lf 105015777091751) (lf 999920078253867162) (lf 837753102634795032)) (node (node (lf 12684845205) (lf 8486511197877514797142) (lf 12684845205) (lf 12684845205)) (lf 869298094524989600) (lf 57731273498697) (lf 126452897759334)) (node (node (lf 15369281669) (lf 134703463465030) (lf 15369281669) (lf 15369281669)) (lf 4899528713) (lf 16040845503) (lf 9150593950447406153752)))) (node (node (node (node (lf 286731) (lf 7896071249239915102252) (lf 286731) (lf 286731)) (node (lf 12416508041) (lf 74773770190856) (lf 12416508041) (lf 12416508041)) (lf 119860459299010) (lf 3178765)) (node (node (lf 9887797121270128132100) (lf 1026919678201331764) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369121227842879504) (lf 891797395594592282) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1098995421161226388) (lf 3227973)) (node (node (lf 14295408773) (lf 8486466154184659615816) (lf 14295408773) (lf 14295408773)) (lf 34638576050203) (lf 14967038159) (lf 954862086109429812)) (node (node (lf 6375596059) (lf 1103472077786349576) (lf 6375596059) (lf 6375596059)) (lf 97926681079912863791333380) (lf 1958063) (lf 7379517368183718068248))) (node (node (node (lf 873787397950718084) (lf 8265060173910305767468) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90067113590792198824411146) (lf 792708308187611144) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6375989323) (lf 3227927)) (node (node (lf 1433735) (lf 9150539923744552026166) (lf 1433735) (lf 1433735)) (node (lf 3557187619) (lf 891809490222497840) (lf 3557187619) (lf 3557187619)) (lf 5839167561) (lf 3342687)) (node (node (lf 2214797335) (lf 9150539935839179931724) (lf 2214797335) (lf 2214797335)) (lf 12953559213) (lf 1876069) (lf 954873077803057159)) (node (node (lf 123708011454617) (lf 1103472078591655956) (lf 123708011454617) (lf 123708011454617)) (lf 8412670172896167502018) (lf 2007269) (lf 7896107267041817853976))) (node (node (node (lf 13221601413) (lf 8486511174787770613804) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 5903624713299868942348) (lf 97318390292645) (lf 97318390292645)) (lf 1695949) (lf 3211559)) (node (node (lf 11879456905) (lf 7896107289032050409536) (lf 11879456905) (lf 11879456905)) (lf 9002857885867424759972) (lf 6510157849) (lf 3375481)) (node (node (lf 10404224882845061103626) (lf 963886875604074580) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 35738356162593) (lf 131407143526567) (lf 1035944471588290644)) (node (node (lf 10773132750418740527108) (lf 134701181108260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 127008023044291) (lf 16577650871) (lf 8486457120597125791768))) (node (node (node (lf 9740205143286557491204) (lf 7822338320538517733428) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468971) (lf 101165002047508) (lf 7449468971) (lf 7449468971)) (lf 5839151171) (lf 3506485)) (node (node (lf 1220629) (lf 1008911876761583680) (lf 1220629) (lf 1220629)) (lf 1107989974287311014) (lf 1810651) (lf 954846692946640920)) (node (node (lf 12684894349) (lf 1026938369899003990) (lf 12684894349) (lf 12684894349)) (lf 5033746499) (lf 1621361843598295112) (lf 7084324427007554584600)) (node (node (lf 8412526040113556504708) (lf 1103490773510832196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259970569) (lf 15973728446) (lf 1116976278525526040)))) (node (node (node (node (lf 548899) (lf 8486367059599694495788) (lf 548899) (lf 548899)) (node (lf 12416589961) (lf 7305631303900850290696) (lf 12416589961) (lf 12416589961)) (lf 5167996941) (lf 3162383)) (node (node (lf 918828891648401540) (lf 7896107283534492270646) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953460911) (lf 891802893152731172) (lf 12953460911) (lf 12953460911)) (lf 6376054855) (lf 3227975)) (node (node (lf 30238650343447) (lf 8486511190180933402696) (lf 30238650343447) (lf 30238650343447)) (lf 105016045559963) (lf 193520556818464) (lf 954863185621057590)) (node (node (lf 1318945) (lf 1103489669972656136) (lf 1318945) (lf 1318945)) (lf 117111747289283) (lf 2023669) (lf 8264961083723387158552))) (node (node (node (lf 2483101701) (lf 9150503889449974857772) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 999900281473581064) (lf 102815948431523) (lf 102815948431523)) (lf 7449862223) (lf 3162395)) (node (node (lf 1187857) (lf 8412724203990356328502) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 8191246189211708604484) (lf 12148170915) (lf 12148170915)) (lf 8120967255) (lf 3391845)) (node (node (lf 1677893641) (lf 9150548943038434689100) (lf 1677893641) (lf 1677893641)) (lf 1548461) (lf 125909316706469) (lf 1026930675263766600)) (node (node (lf 2885984291) (lf 134700107366420) (lf 2885984291) (lf 2885984291)) (lf 8412670172895966150788) (lf 8121147495) (lf 900803495471939608))) (node (node (node (lf 1105927) (lf 1026915280154820652) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 6493920523659648335884) (lf 97318390243469) (lf 97318390243469)) (lf 15101173961) (lf 3326247)) (node (node (lf 1450129) (lf 7822338327135587500096) (lf 1450129) (lf 1450129)) (lf 9002857885867424645268) (lf 12691900401952093700120) (lf 3473785)) (node (node (lf 14698111123) (lf 1008922871877861460) (lf 14698111123) (lf 14698111123)) (lf 106115691421881) (lf 131407143297191) (lf 1026938371845161046)) (node (node (lf 15369281699) (lf 134701315325990) (lf 15369281699) (lf 15369281699)) (lf 8486466154191170060422) (lf 136905708437688) (lf 8265105198911463276568))) (node (node (node (lf 13490069641) (lf 7896161325630509187124) (lf 13490069641) (lf 13490069641)) (node (lf 11879702699) (lf 101165807435798) (lf 11879702699) (lf 11879702699)) (lf 14295916691) (lf 3440955)) (node (node (lf 83418980840614172431630340) (lf 7896125307828606435400) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 101717107974297) (lf 14832804045) (lf 1035911486239457304)) (node (node (lf 846764701211852940) (lf 8486529217773582450784) (lf 846764701211852940) (lf 846764701211852940)) (lf 15235326147) (lf 876621) (lf 7895981166252251250712)) (node (node (lf 10847144912192639614982) (lf 1103512763877933126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 13490512009) (lf 3252619) (lf 810742498040643628)))) (node (node (node (node (lf 1335429) (lf 7896107278036934131756) (lf 1335429) (lf 1335429)) (node (lf 101166211170440) (lf 828753600028393480) (lf 101166211170440) (lf 101166211170440)) (lf 13758980237) (lf 3293455)) (node (node (lf 253963) (lf 7822338321638029361206) (lf 253963) (lf 253963)) (node (lf 12953460909) (lf 882806693175001126) (lf 12953460909) (lf 12953460909)) (lf 122609976631495) (lf 3162443)) (node (node (lf 84023517546404981246148614) (lf 1026930673317609544) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 855787295844221098) (lf 123709958095008) (lf 954865384644313146)) (node (node (lf 10625756967207516225552) (lf 134699302060040) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 125907840344261) (lf 2023651) (lf 8264979098121896673304))) (node (node (node (lf 2483200005) (lf 8486457131592242069548) (lf 2483200005) (lf 2483200005)) (node (lf 102266259726498) (lf 8191237149027105013768) (lf 102266259726498) (lf 102266259726498)) (lf 1958095) (lf 3293467)) (node (node (lf 2214731785) (lf 7896107285733515526202) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1071965570348154950) (lf 12282388627) (lf 12282388627)) (lf 8120885273) (lf 3342697)) (node (node (lf 101715094446217) (lf 8486529206778466173004) (lf 101715094446217) (lf 101715094446217)) (lf 11732417495893667069982) (lf 134155788124324) (lf 954875280248963148)) (node (node (lf 12013838499) (lf 16442523670) (lf 12013838499) (lf 12013838499)) (lf 98531217785703672605851654) (lf 16712130791) (lf 8265060162915189489688))) (node (node (node (lf 581639) (lf 1116987273641803820) (lf 581639) (lf 581639)) (node (lf 846773498580074636) (lf 7305577262904345001996) (lf 846773498580074636) (lf 846773498580074636)) (lf 1679505) (lf 3309867)) (node (node (lf 1812127763) (lf 8265096213702441074752) (lf 1812127763) (lf 1812127763)) (lf 65424633159703) (lf 121510733373595) (lf 3416479)) (node (node (lf 10805797013) (lf 9150611997831264501844) (lf 10805797013) (lf 10805797013)) (lf 106115691323553) (lf 1071983720075411622) (lf 123154362876000)) (node (node (lf 11611185285) (lf 1103490771766001706) (lf 11611185285) (lf 11611185285)) (lf 4899528773) (lf 2007229) (lf 9150548914451132366872))) (node (node (node (lf 221195) (lf 9150539922645040398388) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 12348882966) (lf 11745452199) (lf 11745452199)) (lf 14698569875) (lf 3350935)) (node (node (lf 12147925139) (lf 7896161336625625464904) (lf 12147925139) (lf 12147925139)) (lf 136902151184565) (lf 52232909938767) (lf 918828891043889196)) (node (node (lf 990895282450497676) (lf 1035953265735155812) (lf 990895282450497676) (lf 990895282450497676)) (lf 14161633475) (lf 630829) (lf 9150359763266782461976)) (node (node (lf 15503581351) (lf 7231754255613330292744) (lf 15503581351) (lf 15503581351)) (lf 58829979623499) (lf 3449251) (lf 7822239236948668891180))))) (node (node (node (node (node (lf 286725) (lf 837764095804915756) (lf 286725) (lf 286725)) (node (lf 11208532105) (lf 666607518621007880) (lf 11208532105) (lf 11208532105)) (lf 981897982156300482) (lf 3260681)) (node (node (lf 9887797105876965343236) (lf 8412724202890844700724) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040583343) (lf 108858631045142) (lf 16040583343) (lf 16040583343)) (lf 121510330671253) (lf 3547567)) (node (node (lf 117108257235077) (lf 9150539933640156676168) (lf 117108257235077) (lf 117108257235077)) (lf 16711622809) (lf 15101321423) (lf 94565113888779)) (node (node (lf 6375612447) (lf 1103463281693196296) (lf 6375612447) (lf 6375612447)) (lf 55531042054213) (lf 16040911055) (lf 8412526029114077249560))) (node (node (node (lf 1335443) (lf 9150485875051465343020) (lf 1335443) (lf 1335443)) (node (lf 58826892337187) (lf 765686710423339016) (lf 58826892337187) (lf 58826892337187)) (lf 990904631520952460) (lf 3326229)) (node (node (lf 1187975) (lf 8265096208204882935862) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1071957877524906022) (lf 1466419) (lf 1466419)) (lf 135254830145734) (lf 3277145)) (node (node (lf 13745439023113) (lf 8265096220299510841420) (lf 13745439023113) (lf 13745439023113)) (lf 12685107373) (lf 15369789603) (lf 1026926277217255488)) (node (node (lf 12953329809) (lf 1103478675124649996) (lf 12953329809) (lf 12953329809)) (lf 117111747289221) (lf 1728691) (lf 9150449835259330035736))) (node (node (node (lf 13221568645) (lf 963864885371519020) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1071931485487693832) (lf 24741897609229) (lf 24741897609229)) (lf 16040714439) (lf 3195173)) (node (node (lf 11879456909) (lf 1008908578226700346) (lf 11879456909) (lf 11879456909)) (lf 169328347856916) (lf 5704851481) (lf 3482023)) (node (node (lf 101165338624136) (lf 1117004865827848268) (lf 101165338624136) (lf 101165338624136)) (lf 12819292335) (lf 61029808136231) (lf 963886877550231636)) (node (node (lf 1351717) (lf 134702523777060) (lf 1351717) (lf 1351717)) (lf 127007083520195) (lf 2023607) (lf 7896161310237346398232))) (node (node (node (lf 9739988966106397196292) (lf 8265042163909842763828) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 891789696731103244) (lf 7449485359) (lf 7449485359)) (lf 1008919579920498832) (lf 3309873)) (node (node (lf 12013756563) (lf 963875880487796800) (lf 12013756563) (lf 12013756563)) (lf 855785096552530086) (lf 990912328639266970) (lf 864774700399067160)) (node (node (lf 10805747853) (lf 1008923971389489238) (lf 10805747853) (lf 10805747853)) (lf 1597507) (lf 66527500755017) (lf 126450951569419)) (node (node (lf 99517413499013) (lf 16443179112) (lf 99517413499013) (lf 99517413499013)) (lf 57729259986953) (lf 16510730462) (lf 8486529178191163850776)))) (node (node (node (node (lf 548875) (lf 8043645201829859950636) (lf 548875) (lf 548875)) (node (lf 12416589989) (lf 828747002958528520) (lf 12416589989) (lf 12416589989)) (lf 119860593516738) (lf 3195149)) (node (node (lf 11611021453) (lf 1116991671688314932) (lf 11611021453) (lf 11611021453)) (node (lf 11215908654132681342992) (lf 828753601639006240) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9003002017000365523092) (lf 3342661)) (node (node (lf 14295670933) (lf 963880278534307912) (lf 14295670933) (lf 14295670933)) (lf 1414164371814629418) (lf 1008928926708973774) (lf 963869285364187188)) (node (node (lf 4228112407) (lf 1103473177297993736) (lf 4228112407) (lf 4228112407)) (lf 97926681115941660810297348) (lf 1958065) (lf 7527091320773662916632))) (node (node (node (lf 1089541) (lf 8412634126500250615852) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 882806691161735176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449731147) (lf 3277079)) (node (node (lf 1695879) (lf 8265105215404137693238) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 108864000032838) (lf 3959873587) (lf 3959873587)) (lf 8120885333) (lf 3408225)) (node (node (lf 1677910025) (lf 8265105227498765598796) (lf 1677910025) (lf 1677910025)) (lf 1581245) (lf 7047258181) (lf 954873081225707592)) (node (node (lf 1008911880453030032) (lf 1103478675661520916) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 7822338331541218279556) (lf 2007253) (lf 8265042148516679974936))) (node (node (node (lf 11074183301) (lf 1008900881645305900) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 6051198665889813790732) (lf 97318390292621) (lf 97318390292621)) (lf 15101190345) (lf 3227943)) (node (node (lf 1187977) (lf 8265042170506912530496) (lf 1187977) (lf 1187977)) (lf 9002857885867424759956) (lf 8120967193) (lf 3408249)) (node (node (lf 10404368998033136959498) (lf 9150548947436481200212) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 175926223028272) (lf 127008828350631) (lf 116557293109332)) (node (node (lf 10773348923200854310916) (lf 134702523793446) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 127008023109831) (lf 2039929) (lf 954846691000483864))) (node (node (node (lf 9740205143287027277830) (lf 7896125296833490157620) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 828753600833699860) (lf 4228243495) (lf 4228243495)) (lf 14430150867) (lf 3359031)) (node (node (lf 46732801155093) (lf 9150593972437638709312) (lf 46732801155093) (lf 46732801155093)) (lf 1107989974220161190) (lf 15101305045) (lf 963853892201398296)) (node (node (lf 14832377997) (lf 9150611998930776129622) (lf 14832377997) (lf 14832377997)) (lf 13356277955) (lf 7449960523) (lf 7379472332187444281368)) (node (node (lf 30239724199971) (lf 134703328591940) (lf 30239724199971) (lf 30239724199971)) (lf 7047028745) (lf 3187075) (lf 6715425585324827770924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785693569187884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 720650714149552136) (lf 828759099600830600) (lf 828759099600830600)) (lf 5167947789) (lf 3211535)) (node (node (lf 253969) (lf 8412616117599299239990) (lf 253969) (lf 253969)) (node (lf 1450159) (lf 828755801064947750) (lf 1450159) (lf 1450159)) (lf 6376054807) (lf 3260743)) (node (node (lf 47832447000599) (lf 1008916274808094792) (lf 47832447000599) (lf 47832447000599)) (lf 105015911276715) (lf 15101321437) (lf 963870384875814966)) (node (node (lf 53330676293657) (lf 1103490769484300296) (lf 53330676293657) (lf 53330676293657)) (lf 125907840311491) (lf 2007267) (lf 8412535036313332006936))) (node (node (node (lf 4630585349) (lf 7896161321232462676012) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654370) (lf 101164197412872) (lf 837765199746654370) (lf 837765199746654370)) (lf 1695947) (lf 3195163)) (node (node (lf 1140957193) (lf 1008906379203444790) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 891820485338775620) (lf 12148170899) (lf 12148170899)) (lf 6510272537) (lf 3457383)) (node (node (lf 2214797321) (lf 8412724216084984234060) (lf 2214797321) (lf 2214797321)) (lf 1564735) (lf 134155788370116) (lf 1035937874518523976)) (node (node (lf 2886000675) (lf 16443179030) (lf 2886000675) (lf 2886000675)) (lf 8412670172896167501956) (lf 8121147447) (lf 9150485864056349065240))) (node (node (node (lf 73735) (lf 9150611975841031946284) (lf 73735) (lf 73735)) (node (lf 846773498580123812) (lf 828743704692031500) (lf 846773498580123812) (lf 846773498580123812)) (lf 1679561) (lf 3162411)) (node (node (lf 1204243) (lf 8265060184905422045248) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 12691900407449786056728) (lf 3539321)) (node (node (lf 14698373275) (lf 9150593983432754987092) (lf 14698373275) (lf 14698373275)) (lf 106115691421857) (lf 135805189808295) (lf 1035945571099918422)) (node (node (lf 99517413499043) (lf 1103512761730449446) (lf 99517413499043) (lf 99517413499043)) (lf 8486466157489772093574) (lf 136905708437688) (lf 8412679151501408124952))) (node (node (node (lf 13490135177) (lf 8265096207105371308084) (lf 13490135177) (lf 13490135177)) (node (lf 11879702695) (lf 101166210138134) (lf 11879702695) (lf 11879702695)) (lf 14698602707) (lf 3244351)) (node (node (lf 10268876947) (lf 8412634141893413404744) (lf 10268876947) (lf 10268876947)) (lf 12416639129) (lf 1810645) (lf 1116976279532273688)) (node (node (lf 990879889287708812) (lf 1026943867457142880) (lf 990879889287708812) (lf 990879889287708812)) (lf 13624729795) (lf 876589) (lf 8264916047727113371672)) (node (node (lf 10847144912193109417990) (lf 134706147213416) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 13490495625) (lf 3260675) (lf 9150395803058917769260)))) (node (node (node (node (lf 1597573) (lf 8265042159511796252716) (lf 1597573) (lf 1597573)) (node (lf 101166882275464) (lf 7305658325498614562824) (lf 101166882275464) (lf 101166882275464)) (lf 112713566560397) (lf 3326223)) (node (node (lf 385031) (lf 8265060179407863906358) (lf 385031) (lf 385031)) (node (lf 11879686289) (lf 891813892429758502) (lf 11879686289) (lf 11879686289)) (lf 1108007568553951430) (lf 3195211)) (node (node (lf 84023517546408279848181766) (lf 9150611991234194735176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 855787295844221082) (lf 6913040483) (lf 900825487650652224)) (node (node (lf 87046201075363972919787536) (lf 1103512759717183496) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 125908377215173) (lf 2023635) (lf 7379562404179991855128))) (node (node (node (lf 4630683653) (lf 954857686116761644) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 882780300735184904) (lf 1417261) (lf 1417261)) (lf 13893198023) (lf 3178785)) (node (node (lf 3288473609) (lf 7822338323837052616762) (lf 3288473609) (lf 3288473609)) (lf 12550824099) (lf 6510256201) (lf 3244399)) (node (node (lf 101715631349897) (lf 1026932872340865100) (lf 101715631349897) (lf 101715631349897)) (lf 11732412989545260630046) (lf 1892455) (lf 963882479503720524)) (node (node (lf 15235063971) (lf 1103489671583268896) (lf 15235063971) (lf 15235063971)) (lf 98531217821732469624815622) (lf 16712130775) (lf 8412634115505134338072))) (node (node (node (lf 1122439) (lf 7084387492795500675124) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 7453151215494289850380) (lf 1433647) (lf 1433647)) (lf 1843401) (lf 3178801)) (node (node (lf 5570224147) (lf 8412670166292385923136) (lf 5570224147) (lf 5570224147)) (lf 11437512784544503578662) (lf 122610245066907) (lf 3383707)) (node (node (lf 10805797005) (lf 1035944469642133588) (lf 10805797005) (lf 10805797005)) (lf 106115288670369) (lf 1108012517094375590) (lf 1117015861950873696)) (node (node (lf 15369347237) (lf 134701583761450) (lf 15369347237) (lf 15369347237)) (lf 57729259987013) (lf 1810621) (lf 8412724187497681911832))) (node (node (node (lf 352267) (lf 8265105214304626065460) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 891817184522125334) (lf 12819226795) (lf 12819226795)) (lf 1744981) (lf 3375425)) (node (node (lf 14295408787) (lf 8265096218100487585864) (lf 14295408787) (lf 14295408787)) (lf 12416622745) (lf 12913148743045081579550) (lf 954857688062918700)) (node (node (lf 990895282853150860) (lf 9150621013826612281444) (lf 990895282853150860) (lf 990895282853150860)) (lf 15235375299) (lf 1957999) (lf 7379508360984463310872)) (node (node (lf 15503646887) (lf 7305541231908302716936) (lf 15503646887) (lf 15503646887)) (lf 58829979639883) (lf 3383707) (lf 7896026213243641315372))))) (node (node (node (node (node (lf 548869) (lf 7379562415175108132908) (lf 548869) (lf 548869)) (node (lf 12416589991) (lf 101164196741128) (lf 12416589991) (lf 12416589991)) (lf 113263389532354) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 1008905279691817012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1071965570347876374) (lf 1450033) (lf 1450033)) (lf 1098999269653364932) (lf 3178821)) (node (node (lf 117110136316053) (lf 8265105225299742343240) (lf 117110136316053) (lf 117110136316053)) (lf 9150449853405433594008) (lf 14967070935) (lf 1116987274648551468)) (node (node (lf 2080595991) (lf 134699301388296) (lf 2080595991) (lf 2080595991)) (lf 55531042086981) (lf 16040911023) (lf 810731502924365848))) (node (node (node (lf 1597587) (lf 7822338316140471222316) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 828759097586614280) (lf 58827831877675) (lf 58827831877675)) (lf 1695823) (lf 3162391)) (node (node (lf 1433745) (lf 8412670160794827784246) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 891803992664358950) (lf 3691421747) (lf 3691421747)) (lf 1108007568553951430) (lf 3342681)) (node (node (lf 1677910037) (lf 8412670172889455689804) (lf 1677910037) (lf 1677910037)) (lf 1548475) (lf 15504007363) (lf 1116998269764829248)) (node (node (lf 15100813457) (lf 1103490769752735756) (lf 15100813457) (lf 15100813457)) (lf 125907840311429) (lf 1108019663920054450) (lf 7527172385566955733016))) (node (node (node (lf 10000375941) (lf 9150548925446248644652) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 666609712141336588) (lf 26941055082509) (lf 26941055082509)) (lf 16040845519) (lf 3227941)) (node (node (lf 1187981) (lf 1026922976736215098) (lf 1187981) (lf 1187981)) (lf 169328347742228) (lf 8120868889) (lf 3359091)) (node (node (lf 101165808427144) (lf 8265105231896812109908) (lf 101165808427144) (lf 101165808427144)) (lf 864796144299327662) (lf 108203214782563847118798886) (lf 1008922873824018516)) (node (node (lf 55528894275619) (lf 1103489671851704356) (lf 55528894275619) (lf 55528894275619)) (lf 118211393167559) (lf 16577781975) (lf 8265096191712208519192))) (node (node (node (lf 79791760533807327459983364) (lf 900818888634728500) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 828753600296828940) (lf 3154468903) (lf 3154468903)) (lf 1728595) (lf 3391797)) (node (node (lf 14161240211) (lf 9150548936441364922432) (lf 14161240211) (lf 14161240211)) (lf 1107989974287311026) (lf 15101305051) (lf 900803497418096664)) (node (node (lf 12684894357) (lf 9150593984532266614870) (lf 12684894357) (lf 12684894357)) (lf 4765294659) (lf 66527500738633) (lf 1117019160485757030)) (node (node (lf 125906229502117) (lf 1103489673596534846) (lf 125906229502117) (lf 125906229502117)) (lf 7047028805) (lf 16510730430) (lf 1026904285038542872)))) (node (node (node (node (lf 286739) (lf 8265006130714777223212) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 7305604282303086018568) (lf 11879620745) (lf 11879620745)) (lf 1679437) (lf 3244301)) (node (node (lf 11610988677) (lf 7527172402059630149686) (lf 11610988677) (lf 11610988677)) (node (lf 1369129474381430800) (lf 891800694129475616) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1098999269653250196) (lf 3162439)) (node (node (lf 117110136283269) (lf 9150548940839411433544) (lf 117110136283269) (lf 117110136283269)) (lf 1414164371814629402) (lf 1843297) (lf 837769595309211702)) (node (node (lf 6375596055) (lf 1103475376321282056) (lf 6375596055) (lf 6375596055)) (lf 117111478853827) (lf 1949872) (lf 7822239225953552613400))) (node (node (node (lf 872488965) (lf 8486421102795223040044) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 891813890416492552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6375989319) (lf 3293463)) (node (node (lf 1695919) (lf 8412679167994082541622) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 1071965575314260038) (lf 12282405043) (lf 12282405043)) (lf 5839167513) (lf 3490145)) (node (node (lf 18143619751945) (lf 8412679180088710447180) (lf 18143619751945) (lf 18143619751945)) (lf 12685058221) (lf 57731139018789) (lf 963880280480464968)) (node (node (lf 1335331) (lf 1103489670777962516) (lf 1335331) (lf 1335331)) (lf 8412634141899923931268) (lf 2007221) (lf 8412616101106624823320))) (node (node (node (lf 13221666949) (lf 9150593961442522431532) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 6124985642184786214924) (lf 103915460059301) (lf 103915460059301)) (lf 1695945) (lf 3260711)) (node (node (lf 11879587985) (lf 8412616123096857378880) (lf 11879587985) (lf 11879587985)) (lf 9002839869819446395028) (lf 8120770585) (lf 3424633)) (node (node (lf 85232590957989897410068490) (lf 8412724220483030745172) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 175926223028256) (lf 135805726941383) (lf 1117009264881107028)) (node (node (lf 11611185315) (lf 1103489671985922086) (lf 11611185315) (lf 11611185315)) (lf 7896134315035445444742) (lf 206716307161192) (lf 9150539907251877609496))) (node (node (node (lf 10268778629) (lf 8265060178308352278580) (lf 10268778629) (lf 10268778629)) (node (lf 7449468967) (lf 891794097059708948) (lf 7449468967) (lf 7449468967)) (lf 14698586323) (lf 3359035)) (node (node (lf 46732801122309) (lf 1026926275271098432) (lf 46732801122309) (lf 46732801122309)) (lf 106115288719541) (lf 15101305037) (lf 1008889888475185176)) (node (node (lf 12684796045) (lf 9150621006130030886998) (lf 12684796045) (lf 12684796045)) (lf 13624713411) (lf 61030076604459) (lf 7527046284777389129752)) (node (node (lf 10846928735012479320070) (lf 1103503967784779846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13490512069) (lf 3195139) (lf 7527082324569524437036)))) (node (node (node (node (lf 1106053) (lf 7527172396562072010796) (lf 1106053) (lf 1106053)) (node (lf 101166882275492) (lf 828752500516749320) (lf 101166882275492) (lf 101166882275492)) (lf 13758980293) (lf 3244303)) (node (node (lf 385041) (lf 900819988146356278) (lf 385041) (lf 385041)) (node (lf 12953460911) (lf 828759099599880230) (lf 12953460911) (lf 12953460911)) (lf 5839052823) (lf 3293511)) (node (node (lf 84022336846697872777953286) (lf 9150593976835685220424) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911211163) (lf 15101321377) (lf 1035927978913873974)) (node (node (lf 10625612834976808763408) (lf 1103492968507588616) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 125908377182403) (lf 2007251) (lf 819738702179123224))) (node (node (node (lf 1409392645) (lf 8265096202707324796972) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742114) (lf 7305766411889671651336) (lf 95669055742114) (lf 95669055742114)) (lf 1695943) (lf 3244315)) (node (node (lf 2214731789) (lf 9150593966940080570422) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 909835983359918150) (lf 12550856883) (lf 12550856883)) (lf 8120885321) (lf 3228009)) (node (node (lf 88520954912905) (lf 8486511192379956658252) (lf 88520954912905) (lf 88520954912905)) (lf 35738356244535) (lf 134155788370084) (lf 109960223342664)) (node (node (lf 11208532131) (lf 134703328296982) (lf 11208532131) (lf 11208532131)) (lf 56630687899719) (lf 7986798647) (lf 7822338305145354944536))) (node (node (node (lf 188423) (lf 1035922479409578028) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 7010429357724455305228) (lf 792728653582860428) (lf 792728653582860428)) (lf 13758963857) (lf 3195179)) (node (node (lf 1543675923) (lf 918839884214009920) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 1794139) (lf 3187075)) (node (node (lf 120409073868947) (lf 8486529211176512684116) (lf 120409073868947) (lf 120409073868947)) (lf 106115691389105) (lf 1108016365720846534) (lf 1117010364392734806)) (node (node (lf 125905692565667) (lf 1103478677137915946) (lf 125905692565667) (lf 125905692565667)) (lf 8486466157489704943750) (lf 136905708437688) (lf 8486466127796380549144))) (node (node (node (lf 7379382255801213173892) (lf 8412670159695316156468) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 891803990382395414) (lf 12819243183) (lf 12819243183)) (lf 14430134467) (lf 3277119)) (node (node (lf 99516071190675) (lf 918844282260521032) (lf 99516071190675) (lf 99516071190675)) (lf 12953526453) (lf 1810637) (lf 864785695515344940)) (node (node (lf 990895282853200020) (lf 9150612004428334268512) (lf 990895282853200020) (lf 990895282853200020)) (lf 14161600707) (lf 827469) (lf 8412490000317058220056)) (node (node (lf 88859811120685952352403462) (lf 5460866824533992112136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 110514207752328) (lf 3318163) (lf 6863008545114027376684)))) (node (node (node (node (lf 1204359) (lf 8412616112101741101100) (lf 1204359) (lf 1204359)) (node (lf 101166882259080) (lf 747672311913824264) (lf 101166882259080) (lf 101166882259080)) (lf 14832738501) (lf 3178773)) (node (node (lf 647199) (lf 8412634131997808754742) (lf 647199) (lf 647199)) (node (lf 1581233) (lf 909828290939273254) (lf 1581233) (lf 1581233)) (lf 122060220809414) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 1035937872572366920) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846779546229620890) (lf 7181492323) (lf 918839886160166976)) (node (node (lf 10805780625) (lf 1103463281961631756) (lf 10805780625) (lf 10805780625)) (lf 117111478853765) (lf 2023603) (lf 7822284261949826400280))) (node (node (node (lf 9463472261) (lf 9150539918246993887276) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 8191246156226359771144) (lf 26941055131685) (lf 26941055131685)) (lf 14966972619) (lf 3211553)) (node (node (lf 3288604689) (lf 8265060181606887161914) (lf 3288604689) (lf 3288604689)) (lf 12550824083) (lf 8120967253) (lf 3285391)) (node (node (lf 828750302635262088) (lf 9150611993433217990732) (lf 828750302635262088) (lf 828750302635262088)) (lf 12953575599) (lf 61029942616135) (lf 1008918475777507404)) (node (node (lf 11476983971) (lf 134700912672800) (lf 11476983971) (lf 11476983971)) (lf 98531217821735768226848774) (lf 16712130743) (lf 8486421091800106762264))) (node (node (node (lf 1368199) (lf 7527172400960118521908) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 8191020978444014092300) (lf 3288719403) (lf 3288719403)) (lf 15101141137) (lf 3211569)) (node (node (lf 10403094675) (lf 954868681233039424) (lf 10403094675) (lf 10403094675)) (lf 11437512784544503578646) (lf 122610245001371) (lf 774702707851493400)) (node (node (lf 12684894363) (lf 1117009263874359380) (lf 12684894363) (lf 12684894363)) (lf 869299194305118384) (lf 1108016365720617126) (lf 1035953265466703883)) (node (node (lf 12148056197) (lf 134701986414640) (lf 12148056197) (lf 12148056197)) (lf 40136939708425) (lf 16376365244) (lf 8486511163792654336024))) (node (node (node (lf 614411) (lf 8412679166894570913844) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 891820483057057814) (lf 16040452267) (lf 16040452267)) (lf 5704933397) (lf 3408193)) (node (node (lf 117110136283283) (lf 8412670170690432434248) (lf 117110136283283) (lf 117110136283283)) (lf 16711622837) (lf 123710025195735) (lf 1008900883591462956)) (node (node (lf 2214846491) (lf 1117018059967381604) (lf 2214846491) (lf 2214846491)) (lf 1613893) (lf 13503516619794991923246) (lf 7822230218754297856024)) (node (node (lf 8486322024707295297670) (lf 630578721601978376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99739700883462732043010058) (lf 3178761) (lf 8043600165833586163756))))))
set_option maxRecDepth 524288 in
private def p20915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45e02b811687ff01fc1ff408580f20212044c079011108be03e822e880701fc20145d18b5217422f8c6c90be11ac636486b68d471b2435146478d92191a311c6c90c451a6e36b8b748d0b1b5c34d46838d0a1a0a357c6b10d5d1ad636286b48b231b742c8467b8cf61b0a35cc67b0d751aae33d86aa8d4f19ec353468d8cf61a32354c6a90d811a9635486b88d131afc35246438d7e190a2f7c6d90bdd191636c86888bf31b6432245918d8e164200ac5f9002917d62fa80148be317c400a45ef8bde005232fc0bb00aa197a5a7c059172d2cbe06d8057165d180e0bf86028baf16a42eb4acb80c22b2a29bc5ab0a6d0b3e2d782ce85a316bc1684ac180be2b020ffc05f03fd12262d6848887a301841e8407780ba01da29dc5ab0a7514e62d58538891f16b4247448b8b5a122a243c5ad090d12362d6848c859b16bc16642d38b5e0b4a165c5af05950f4e03083d287ab01841ea43cf80c20f3a2ddc5bb0cd12b862d78ae095bb0dd456e4abd80be2af232ac6550459197e5ac80648c0701ec5d445dd8c061b24330828e82eb02f45a7417382ea17740b945d18b7a1742146c263017e0a3232bc65f0cad2eb602c81b1048e2bbc0f746db8312016416c86da9757145c56c428d86960a325b6c421012513ee27d811f162b18bc33c833c89f713ec5b6833c87af01841eb46798d5219e234fc67b0d3d18ce36b863295db2c541138aec959f035c091811687930f242514619808a2b3a0f8c05903e1028e30c80a2975303640a54b6b80b22daa5d3c0d3174b10dc0584ba381a62c720cbc34b032d2e86063817c973f01f435e4b9d8d1e17fa5cdc29501612e6631a869096ef0dac5bb46498c92028a5cbc26716292e5609a81989727034c5c74b918d221a7636c869c971f09cc0584b8d819e02c2309c0550146184c36b85ff00d2001458b429d853a02c259ec0d317151a4e0518b3d0231185e05186130c2e1b5c36485ff0d26019c00383b89717017c13a80b09713034c0584b8785b219425c2c2d90d792e0e05e842916952e0605e842f0a862d2a5bfc45b01612df6063825a8c3b18740514b7b8146184c36b85ff00d12de602a812902312dde2b7840296970f9402a8b4a96eb184c0514b17962e07c25b6cb6d01452dc602a8b7096e72d5c330406d80aa01b25b8c03300c92dbe09480bb04c219425a0c055006a0fac0334b2986960a3a328c05516821aa432881ef001e00145944b4180aa181c3178b408c9319240fa4b6d8c3219de35f867696d7036c0c3807d06160b640a586db0c5618da32dc6a90cb51a2e364868a8d3319ec34c46158c2a028a5accb59032d2da602a80b50106019c5b3cb570c1d1b6e06d8116845701f411546718db619c25b2c6cf0d012d8e0df827b04751b4631586588d9f1b44367461b8c36028a575c2a9058919be13f858e8cab195457582888bfb0d342fe866e96c30aa4161435f853e0d7a310c6210db218025afc43b01612d76143821c96b71b5c32a464d8d9219325acc64116af1b243014b4f80b22d3a5aac129032d1af602b80a3167a047a2f9c64d0be61af42bf4b5185862c2658485ce8c1b2d443064b538cae2d4632f828a826f010409b4b4f80620192585cb0b0b9d2d1636c860c967701f402c81b5168a08b43258b378db2195a324cb3b0c9917de02c8b448bdb192432885ed0bee17fc34b8b36969b185c0514b4b8146184c30b85ed0be617fc3498b37966e01a25a4c6c90d252d1e32886a90d2d2d160da81f096870dac24c83c08cbb028c30985ed0cba0a2a5a0c0650006045a32fc6d90cbd2cfe21a80b096732ce4051462b8d9218aa59ec62b16771b2430b4b398c322b8c08b46658bee199259bc0070775189e36b8626966b015c01980bb02522cce0328b1381462c4c2ff46398d7e18e2598c3ef075d2bb65768288964b2c943244b2f830e045a596c6d70c9118d636c8634965706e411d468f8dae1a3a316c62d0d7e193a594c11700ca2c9e3138b258dae17fa591c63f16431b643104b1f853e0d8a58ec43901612c6e20d8408963317dc3284b178ca2028c2fb861a962b06d40f74b138dae184a588c773096e1db2587c5830bcd2c362d6839909e6121a181c5b906052c2e1628b098d9a199e36d8666960f118405845fb8d9e17ec340834c8b7f16fc33445d38b52174a33ec1bb005517f62fe867c960b0d3c16f867d0cdb1b743364b038b5a11b427a810309112c0627a85de95ff12fc41c4afd854e0b1257dc8490bab12cc42143038b520c0c2ea46698b521742151c6d10cd10a5e151829701612be613e823495ef09ec11b45358b5614d257ac019004e0eb2579c27d046d093e0dc824f046912961ba84a495e310f41ba840c95df0a2c576c64915d71b5c32e4ae98656177a56fc50d15be128a573c06107a2171c1e7413780ba032409b807695cb1a54571c6bf0c592b8619182b105952b7e2e1850c837706ec0de85a695bb018421e83ce95b7111c0584ad9887214322ebc5bb0bad2b5e2d485b90ba9129621e8404893f12942ce849e95ab14642ef4ad38a2a177a566c36f15992b4621b806107de0db41e84acf80ba03341fa8076959b105c21a8404959710dc1f983ce959313dc563c3330bbd2b1627b85de8d671b6c3594ac389de177a560c55315792afe238847300550c36156833706192af60df827b03fd) (ReplayFast.packedGroup 6 0x12f426584b10e9e1bd458187569993148429b4cc78b42166c2514cc580ba0862371c5af0dc51b6603f86d8998709b45c34cc18eae1d3c65fc5c7195929be1f180610abf0fb4537455b8abe166c2ad4cbd89e6306a65dc061155932e60b385de955b0fb41f18aac996f00341e04ac5836232722e0c5c115890ffe1b583fe996b007c64381589967170c6564bbd810a2ef40784bf5802600145fa4cb1865a2c025f5c36717d532be6578cb10ea2132c3974cb1896a12e43984caf8dde1b9c25886ec995b0184655c46d094532a61828ad6994f16e43344ca58256281a651c1f70c5a047a650c0a5065a06b2624c58d04392d861998c48958b018402f85830abd1b8e1988ac48dc31b845b086e2993f017c1a082b705d90ce60c18338993b098458b45ed8bda07c2582c18703122c1264dc23b046e0adc64cc3250639325e1b383db077132560d88c9384de07c2648c03f018201da647c01d004600a455f848a991b11141e84c8b81b20532644c5c50bcd137626e8158990f0c9c5624c8589b2053a0c8c19104e20cf2641c18701b6047a640c26703ed31fe13a824d18fb06fc11b4c7b831a047a2f9c56f0be531e6220837d080d06ae02e81ab028131de2c18c758b821792179c2f318a131ce2908534985f14dc29a8051185d31c60158abf01fa12221d0c333012209621c8c391074200aa637ca95153e15bc5524c6d873a0fda5f0cbe100d12c3e2e08b0e85970ca41654c6b88da140c2e184a0982f13d41968c1697ef10a45fb4c698a06146a2dec5bd0ba507060e081c30b4d319e03e825f0c352e461998c30880710a41b583c11722100a632c42d06d615141e04c6380fe10ac34d40c5818a09340494043808601da630c3270bbd2fa65f483b898bf04b45234c5d80c2127a62dc4450bc929de5428a870a8229da62cc4d907fd315e2a981fe979b02d40178517179a11925d4c03d1751315613e80b08c430fa424080670c4203c2349c0570d25195e12f82890cae08aa629c4310a7e0eea61ac43d1869314615783310599313e18b827d068d313618b8af89897031404942a385461a02624c4f7012205f2623c4f10a35311608082cc988707641654c4189da177a61fc4ed090d30f623a84e298770e7461cc487186f168429a4c3586ea0f42619c5a90bbd0ed6048825a87570eac00e83b49863031c0494c2f86de0eb2616c4e908de1222615c1e705a130a62e584a6984f0a7c2c74c25873a308e236848a98430e742474c1f8b4214dc29a805106e20eb260ec4ed183711b42444c19874614e2339c67305462baa60bc5ad0bbd30562e582e69827058c2ef4c0f89d6303a608c5cb0941303e0aa84e2981b14940154c0b8a4a148c0154c098b56177a14ec2910539301e19285de96cb162c058476596ca0d3a0d3c1a701611d7e08682d08e83040c24447038e0613dc3a085730ec91c0e381875f0ae21d92381c5ab0bbe0ccc38185750ec930160dc82369807178418e4c0188722ffe23180b097fb016434b8b4916322d3400581f097f701fc216869a97f3030c0584bf786d60f945fac3bb173a01a25f9c0d116392fc602b84990d8e2b9408f433984c60d2c19c4bef806a02f41f5806897db13c40be4beb806a0f7c1dd8be9973a019a5e0c0831782066232fc34b0306197a5f3c18d05b2045a2a7c03300d115262a4854f0b4d2f962e285e486ef0de41bb85a697c70cc41654be1964a07c25efc2d901ae2d3c316811686e70dcc1d64bdd82da05ac2ef4bdb886e0f42368c46d090d14162828bd8845f1b441174bd98b1217925ebc1b116e22c940f74bd58b36174a5e9c2af05952f4628b81ac979f019c5b3cb6701092e9e1ab83468be717cc2fb465b84ce06d403e8059169a186c326865b174d2f362078084979713cc2ef414b861606240a54bc984ee2e8a323c1b3045a191c0e64bc788da2c325e2c05107592f0e0cc808517832d1431f4bbf84c215042bf4adb850a2b6a5dec6230c1d2eee31681f4968f2d5c311862b168e019a5dcc2d5068d2ede21b83ce8beb046457185f4976b10dc2324bb380520eba5d8c3ed00d92bbe130854115de07c25d7c1190c4e187a5d6c499023d2ea624080f096f32de41a34ba783de08bc16a8b9786120d1a5c1c4910a7a0f5a0ddc1bb03d52e062d785a9060d2de614285e496ef0a145bac44501612dbe14280b0965f189c5974b6d86120d241a34b6996ae01925acc0c716d92d4e1b683b08cab01f411f81b30ca92d1e07884ab02310dce1b983710b4d2d0e12f823f03662d4c11646478c8e196259dc0d108c90bae05c82ea8c1b02e41308bac85d7183404142e585ca167c1754b3583ea2ca65a383ba89f7064427d4aed80b22bb232ac25f0ca92c5e02c8b168c9301643244acf80fe2e0a36ec261170117b602d85ec8db3060459a46d784c62ca2364c07f16ed1b1e2158b428d8b01e45b446c383022b3a360c061174d1afe0c08b788d7706045b746b784ce2cea034c05500d1019602a806480d70154035406780aa019a0a5c07b029507be02c81ee810f01e4043408b80f2022a116c07d0459053603d814c829f01ec0a743bd80b60ef21ddc05b0775020e03c8082880301fc20043b980b60ee21e0c05b07810efe02d83be83e701640f941f780b207da0fac05903e9047e02b811e8233015c08c411b80ae046a08ec0570239)) (q (ReplayFast.packedGroup 6 0x5c21084651722180c2ef4175831e126408c412586a60184556831306a604e4030823505b60f641ae8a3b062604e41a9812500c20f6405680a5002e28542328b9115a904962428125017a03ac1ec80ad014a018402f8053143a28641f68aa7156e09840ba85ff0c022d145e68763157128660118017141f105c56689b9985a0eb23b1c18f18c5121603084848db7091c041435d86a601844f742358db6018407583d9015a02940118017046a27bc23283ad075e146424485a1041a14da11ac4f70bbe0ccc030835d09ee02ac02f80210bbe11640af8ca1064e048417a8235068e0fb45538a8515522a2c5b58ab08db70f640308a3b0db51b661f589ea86270d4c030831307da2a3a189c0ab00c2017c0108a0f030205fc0c1818514e229f454189b90db20c4c26f8a810bc60ccc543823514f215bc2e08a770ec526e6507818100c2061454189b906a604e45698061025e02ec01883d9015a0294232840f150a0fac53f8065084218045328b4513f9283e50c83d9015a02945078465081e0d4c09c812f017600c403080650c022d144fe8a1d87da29a250cc0ad014a0f64507846506a6018450ac42113dd284e02f8cc4941f0d4c09c812f017600c45078b690c81283e2878353027204bc05d819886a7018402e8139145e28941a94a0980fa06d42f749fd816e02121a9c3d9143211f4011801700c201742408a39075a103c25e8a09024e035c07580ab004213dc50e89fd006e0d4c51a8a0f02f6061c1938333023208d43148a23168a021404580b914290d4e02e806113fa03ac509817d016e0d4a51ac05d00c22654515c15f0bbd28761ec8023002e10841d64a1981d628ac02e80611412049c50c89fd01d628740a086eb0dda13d460d4a1d80ba01844ca8bdc943301740308a0901ae28645078187175e1b7a50cc03700ba018450480d700be287400f815901e2187c31186270c1e2f9c08c8a37012a0c5c0418a19144528ae0308c2d0e8a127c27f8ca70e8e13243a746df806e03c2361c6230c6d180e011801709da1b7a1a9c05d00c228240c080d700be287405580530332190431f862b0c6a1b0c5f382d5146e0d4c1a383090626180c5074a25944a01740308a09027203ac5158a13024628d251fc411010928d6515805d00c228240a08495096e12ac51f86f50dd61454334859d091128b601b80b7177928ae02e80611412145c24a8a3e945316842464a25896212dc653875c943f150c13080bf17fa0f040068013193928661208a15848a28a41068a1894070b6435d49ff8bfe01924ccc22706191b6600f832702b10b5e1f183db145904e609c84f102720f6405680a509ee119209cc13907c604e4030805f05ae0fb455342d78272018416b848587da2a1216bc6d90272018416b82db87da2aaa16bc139025a098409c80bd090a063c4cc84f918ba194416d82d707da1254376830505fa1d5c585870c93f702f4130869b0d2617fc0018064933332ec09cc06100ba27ec4cc848509f231741ec8a03195e04e44ff806100ba287a501c48509f2266450183d9142a28ec2ef4a1580c201746718a0587c20f9c51c4a0382ce146a4ccc06100ba280a36cc06100ba1b644cc8a03940a280a4ccca6f0db312144cc8061142a2ab427c83d9015a029410681670a3611942c683e300c227bc20b83ed00c2017c55d8a93154e2a145478ab7086609bc36c4a1589f23174030805d02ce146c50a8a1f9412284c24a85110ea1285627c8c5d13ff017424983e10ea2144450a49fb945e0f8451a49ef87d20fb455a499987b201842ef8a3b19ba0f8c36dc3e913d5121636d83e30909196e0da8b168bef150464a455f84ce17da242c6db00c22ab436d83ed07d233442af84850a2e14540308a8f150a2ad44f880bb030226642ef89ef1562196c2808acd156d27be0308a85030204a405d805f19862a9a32dc05f00c22a9c0558353068e178c1888abb155210b42b7865a933301845428181025202ec02f8aa705aa1aec5558061150a017c553858d157609bc328448587b201844f783e91566121466a46df89de0eb236dccd10abe266428b851519960f64030805f00ba008c00b8cd90dbe0f841f38995141228745098a3919c204ac1d689fd0db616342ad8a430a82040c37946db80ba01844ca8ad30a2e284c2c786db02c6283a36dc0b700ba0184504818100be28740cc86410c561b6c2f18a368dbf0f6428a806100ba1b7c4ff8cdd19c227f41ed89fa93ff017451d8ce113fd1b7e02f805d143e018402e8ce314820f6451d8ad30046005c1d680790a2e01740298a0b142a125c0958181016e1b7c2c68a4504de10c42a28ccc8dbf017428b8a15141604ac515833319ca289412081030dbd33960558021046d338e030805d147b29041ed8a3c999b1a4c66680110781338600b8b910bbd337e32681f099bb018402e899507b6264a66dc32d15a5336622c8cd099af2c2457e4a3b8046005c2d685ab076126661ec806100ba28fc1ed8a3b133212160118017083e12141d6499980ba266466accb90a35327e2e28c9e99a7332c6538cd30eb933466658ca70eba3344669c4c30e8d33466658ca70eba12dc65987508abf334402e80610abe280a668c3e300ba28161f08a04999f1644365475b8256125c37647598eb215c43ad4ccd8d2a2d245718b4d00120462665cca70992) (q (ReplayFast.packedGroup 6 0x1b4c35a85468f7333b43dc89449a1f0bd417447b999da1ee425f8ce09a1b148429c47b98f721fca685c5750ff11fce3f9857b0ae620f23f9c9290aea209a3f7c7ef0fe533c600d8029075933866788ce09a13078c29d4d0789ee3022682c3950a7122de45b8d00946312fc26184c70f59245e2648950916f13042628916913322dc25e889890f7341446d486190c221a444484bd10f521866838a3109922182683c865098621d2682c4c9119134063f187b5097a1f3a39bc73700a615d437c4cff80a61b9a543c05d028d28ee6808a3b150e33fa680cd071a0a3402683c94712aa12dc47e4d05895a130c4834d038a4614d2680c9170956259a67fc94d09622412431c4b310c533f667e8783097621f267ec4cd09661e0267dc2bd063933e63bd84b5108d33de26684b309921eaa67accf50976133c4834cf58f5a12dc3e947b9864e13d460442bf8152143215ec2bd057e00aa1fdc7d907f61ee2061c17702f6030c0d64cf384e608da591c0f116460662631c36f080d2516631894499cf13d46734cf18aea15cc4154cef8aba156422283ce99db16ac643431b856e0d0418d4ceb917215dc4504ce9926215dc4b54ce78206123a672c57712e9338e46b857b1029338649c857b109933761d1853499b312cc264890c99ab15e440a4cd38a4a14d2579c2090ab50c7e18f8af3063930e627983a31871334625b8960999f03ac57e4ccd8a4a074c29b4ccb88de13a4243489f8ae6227a662c573125d17ee2fd85ce99770adc1904351850e0d4265ac4bf12e932be02883b0994312fc4594c0d8b2616542ab45b78d4a1a5a28fc51f054e16dc2c848098aea202249ec53b0a6e0e9c6064839907224f42bc8958907320e4649c571107932162ba8854990315d4424435183260d425cdc2a117352fa62d98be885870a9c1614c638ae615d44194c57895a12fc4b047ef8aea15cc3f7493d8ae215d441c483198ae24f42bc8577106124f6429857b1279251642d857b1289315e2b985710aea20b2438c57910991fce3f9857b10e1234e2b988d2924f15cc2b88926988b0a1c12a48d58ae623525d7c299175d30a649a89750aee24e249ac5730ae224d25e6cbcd12fd2fd62b98571127d0df61be840697e310d42034be98ac2173a5f2c3410b8a17a25efc57712512f362bb894497830dd421e8406977b15c44b04baf83ba0952234c46904952e56256896496d715c443b4b6989e6105c21a848708e211bc2064af7957e121a563c5c30b4d2aee55f848709120dbc07e802a956713cc5594ab99572244426787dc9573132426687ae956f03e40154ab5899212dc4b24ab38746121a558c0530e711c76029871c8e6f014c39b4aad804e00740884aab897e23aa554c15902f5115e22b80b0954f11dc0154a938532096a547c0d102f1092e28f85b304950df61be836f0a69070e0e181b90a6d2a2e25f84c3122928e62608a38950f12cc26488fa950b11e461442a395fa0a8c1a84a838ae223a2540c571110929fe1d381e90a7129f62b289728e13014c3844a7983ba14ea53bc4bd097e2472538c4bd097e2482537c1dd0a6d29a60ee825a94cb15c43f5472d80a61cb2522c5711219290e2c68558948301d40a04a3b897a12fc254890e947312f425487aa946f12cc3e24a35929e15c44a94a3380a61cdc2b88732946312f425f8868945f12fc2608788945702dc5e046db817e1b6a513c0bb172928960c78bf0944706345ef46df81b21b7a4f7c3e313dd28860c58c84943b09dc5c646d7817e1b5a364c4290d911b1e02d86c68d8b00bc3624a19866231124fec03713f9285e1418c5694130ac450441ed84fa07b2179c10105e528562a285ec941b111c505c27f01612826191831a8c2f185c000800d17d127e62e185e68ec702f42f6475b8b4a0ba23aac36707791d1e11f828c8bdb2fd42f64745836a3202391c4750a0e1272377c4ed0911137607384dc8d9f18b408e45298a5200aa340c36d176d180e0df8af6890b2f941a3435d89e22b1a1a9c1b703fd0c4625784b50976255216bc2d70e8e0b6e259874485af12fc2568750849f14742b0824b999e173a092c5451925014e092805307c601741f08a0a846b13cc24641ed8622093a0d5c181017e1a4a09cc2d5189d021e24886be80a704941f18139024e04941f0849700a603ac043819303da08d428c85170356317439183050eae130c3a284890b3a092c1a783350bd1092e34086cf0b9e16cc63b8754846b0f6405680a508ca08d43a884c9060a1d5a11accbd19a507b603086ed093e145c1254087824e125c07583d900c201740a086ed093e092c60e84ff010e008c00b8a3b046a07b465a83ac84971bbc65384c90de907b60758172810f0f8467140538272014c093812500ba0f8c503405380ba049416b813900ba32ec50380d700be286c4c8812507b2014c11a89f9006e0b6c2078417083e28c4214836b03da2844043862906a6061c5158a0c810f01e402f805d143602ac0298021168a17bc50481b11442285c11b823d0496021c05c8a2686a732ec02e8139140e049406b8313892e04620f6c03700f2035c0c089fd016e183c305862b0be21a6c0f6811685b732ec092813901d60f6405680a500ba008c00b8465075a307416d8517028a28cc24986ec85b7017465d8a07024a04e4075813f0eb6284211ac0ad014a) (ReplayFast.packedGroup 6 0xfdc23c839098e731cc4184d9d80a207aa639cca7106631cc6cdc39d1a72209a6ccc2950542081c05885850ab12f5617f81e117aa14da6cbc1fb0161365619182d09a7312fc22e882a8797149c1e5855c98a3131c4134c11821a31423b8cc110eea12fc3b8484f907e213c260877a982313342638836908f34e442342ef86520bba23cc47909450bbe1778bd297eb141c608476384c21d8a5e6cbf51799364e5f98d91886e1272118c2310ba9005634c801496f701545bd4d8f831e12543cd4d8d885e325a079c629164203ca6c5c0cd00ba2c726c4c27b0161361e214836b07712f3e1f48411179d36162888185144d1886018862086ab0d542ef4bad831e2eb2658c36707b612041c44c038dfe300c3768ca7099a1d5a607c0bd00d1300e60186ff0966329c37a4c03896a1bfa586c60500cd1d760e2821a8ea32b8c08c473d87321cf239fc4b30dfd1cf61ce873f0e85065665381950b3a170c37f84cd09660b5c3a086ec832b1cf43a8859d0b8617143ab81950e8235f23a9c59f0b3a055460783271805065638c86ff014a1bd40d6830703291d466538726863b0554193831c8e7b170c3a886ff0966014c397859d00c2017416b8b0d0e7a0fdc029872f073a1d4a3acc2a9061d1d4e2bb87528ea3170c3a883031afa1d5a3a8c59319611cfe2bb87608e6313cc24347238b86018439146ff80c2017c02e80530e620fdc3ae845504321cfc3ac87510046005c65983b303ba15ec37f475d85321bfc029873108aa15ec39f47598eb21244653875d00c20174029873118da0b5a2c8c2a90b21360e02e81030289360627485de85bb0ab419b82dc85370a6c2c74d7f945214e26bec49105ae1d3c254875c8db700dc36d4d37824635f25a3c0911a6d22ae19888aa8f730ca43dc415389d6054a59cc127168d13ee02b84fa960b015c59c4aed82fe2c12114c22915d92ca62a28b29024935f60c0879a9af7193c3028065000a07c26bcc04100ed310e1978c429aef07ec2ac4d759a4e2c3a6b9c535199a0e426b8c32f0bbd35be02783ac9adb03445af4b65850a034405847658eca173a2c4c58916c92e3613c8b8c867f0cfc0584a8b9516240c26489529ad7012c02781729ad30ccc04881dd1525331e2918bdb198d359e2518d1309413596173820305d9358e2ce859f01d10e9e1d38d089ac30af401580f502a233da6afc0c10125357629183970a69356e19681a9163d356629d85370a460eb26abc3a91a111d0627a87409aab068c0a34d53898e130c3d545518aa2169a6a8c32d03522fb26a7c5cb094535364b585d49a9714940eb85368387070c11d4cfb8056054467d4d498206068c28d817309ba122261ec72d00a612fc39844ff899a24920afc4ff187a057c28d4c3d89fe30f267cccf9109d351e0818c2c9a8b08fc1a648c18af615d44604d238af615d446b415382a6348a6a1c36f00551e6e06b81188f331e6c25f87989a6315bc116437b86f61012689c44307a133de23c80e893f727ec2c74cf599ee33d2680c81d097e2062638c2b3056a00aa476c2b911d92d660258b58897b209442784bd107d304623a8d3093f710ec23248ed857600aa45bc43908c91eb63d687a9099a23f23d6c4c7097e1eb22f9c26f0be51e9602c89fa899722dc68084cb12a91e863d087a491c3172c23c82bb0b4d234627a8c70919b13c42ef44779822127c23b83d0915704041694899913222aa43dc87b11a2238425e88ec90f721ec26184bf119928e651c8d128c2f016c30b40e181c2038c2d34d41833e02c269bc4f7084934c627584e09a4711ec27148d9811a09623d2c7a511c11e8646c84ad11b2131c3d048e79a6e12b426387d891b3236425d879e895f34c469184c5095e243a3d2c8e7095e1e9269fc4590ba934f669e84c3098e1db269ec819099e1dc269dcd3b0986131c3d94d3b9206133c3e647c58986133c3e24d399a7212b426387729a7320d425d87709a6f252c25d87cc9a6b34d426184ad121934d648184b7129534ce2e385589a6325343e784b91209348e3da84ab0fb5211e41f8847095e1dea630c0530df12bfe2ce848692d713c463048f986da0f4a3dcc2f7163d0e1e1c387b89117140c63b47b9870a23e23bcc3430b16179a383c5790e0d1b4e3ee84bb12c117563bc87b911161de436987b90baa25fc25f84b3099a25644b58b030fcd20f62598d228bab175441e87790f722bfc5818575099a1dda57fc83d0ef21ee42ba8afe8bab20f43bc87b90aea1752691c4cd0fa921c62598948907b1ee43bc86d319090a5e14b83628a53149c294477990e2348c25984cd097e15c42bc88450ef22c0c41e4d2f8f0e2c0c43c4195832a045453941d183a2077c0154d238da61ee46918d289a5b0c0458f4d0f8b96343a695c57511dd34a642a857512fd349e2c18c771a4b2f242c74d218af23482691c5790da634862b8885a992715e46494c81898e12b43e9488b990225d2438c57110e11fc63f8857511151b4e3dc86d31061347e27a86d09a3b0e646734d1b887e143222bc44908ad2dd60308b749a330bfc56b4d139a2623ec25a87a89a2b345448384af0f59132e2658904958f11dc5634a1985fa286268bcb210d21345625584c50fa5344e25884cb0f890bee17d8ad69a23012c0bd47b9994e1ee2676c3910a691b4e19384f718651ad621f84068a8f)))) (q (q (ReplayFast.packedGroup 6 0x167c2d18556921f086466481fe911308fc52947d3949a14bc52c478989ce1392363c6c717322882306c1d911550f2627983a31452306216bc32f03b20952160c0c9008507ce0d881f2849f16d458482c281df1a3c350406f85ae01bc07782c101da1e2425f87d3097e130c076847f090216ac2d6824f11120f2430687ac9113130c6e0845d0f61093e2d5824f0fba16ac22e87ae8fa71f4c22e8d5290f72e746c347898b5216ac53287e88c1b11641d589ec858316a42d78a2f05821e2422e8888858316bc2d48a2f0986131c160877c85af01bc16b812713750b5e30680ef0b5616a42d687c90f9e13243d4845505ad18362d685ab0c1a253c07785a912aa1f1c26787ad0aee1154492460d81de117430685a90b5a1f3c2d587c90ae234ea306c0ef00de03ac09381330c1a32444c3460d8b5216bc6a8860d05aa21ea306c9e51336084c108820b13be272c4d4860d13a521ee18389b490d30a146b647b58352146a160c45d0f05093e28e85b30b9e093c36682c10d6614c216bc5770f6d069e0c6879a81df03bc22e82d7034e164c3da85890bcd0b5e16b87b580a6220c39742d7834e0b5c56d8d2485af03bc2ec81a30a3503be03782d701dd1d962da87648ac7142c5ec40ef8b5a16a451d81a70bb61ed469689bf10f6158c44180ef0161158e14a89df0b1e0d2c2b147b58f6a218644185930b2e364c05842d780de069c22787b50b5216b4058895105ae1d5a3dac121052a163c13f8283050a27744e989e9144626ea2b1c28513d107262d785a90b5a21842d584bd039211464ad8a7712ed01c62618070834f03ac5d04131922229dc47f406f81d6158c499806e81df164c2cb8d9080e313244a7406f8ac6243c03785ad00e21eb42b1890f00de01c407585ab0bb616b407784810f5223fc09881330ac224040d38bed192226220d3c451110636e46dd81a681df158c487806f00e216ac2d684590756278407784c7026223fc4de856110d22402077c563121e01bc2d685ab08b20eac4f08071110603ac2d7877d0f5e1ea42b080ef0f621ed44c9806b0bfe189c43489bd1a6e26da434c8830b2a164c6dc8d990b1d1ed62ec85950bb63244105817d1b7234ca038c5ab0b5a130c6df406f910616ac2d485ad0f6a0f841f683e700de132c228846308b20eac4f5899300ee324400e8bdb00e236e46dd80b080e303ac2ed8bec80df21a4038806e913301145a9406f910603ac2c985a90b5a165c6e1806f1b8a371c6e484a1028626dc17a820b042622644e7858f05b22b6c4f34dc9827a27826e3c5ab0b5a2d4a6e2c5930b2e128a6e1c8831326265421b8ad10162161c6ddc2950b1d01c62d585ad00e2264c22d83aa90d3118c07585ab0b5a114422c83ab1326220c2ed81a317da02c46af82950286163c1088dba8f6b03ac2d485ad0b5e241443480ed0f6a24ce4998ba18bb2176c0cf8ba09267164c2cb89331b2310e46c84933910624cc0584dbf899e159c3e447898b5216bc3c484c510d125464418dbe8f97254426687ca9b8312fc26387de9b7f113c05843c98b26165c1e4496d8aee24da487c96d121d35de14a896f8b16163a4b6c563014e220c499c2950b12163a487c563121e0f1e2c98597078e10e424e490f8ac62c1c441c5930b2e018425145638b5216b42d78d771106253407687db0ac616a42d5896d08aa15dc49941f9852a07e410e45638b521d5c2d5896d0bb216542c985ad1476243c0d185630a3625bc60081fb0b0e15626bbc5ab0b5216b46df84c31aee28ec48484590aee23ca6bbcdbf098e12fc6e08d7708ba1f4a6bbc1a30b5616542c989610dfe15840cf8963089e36e46bb80b09b8312fc075845d148232026dfc5ab0b5a25242b388fb0b5a16ac4a484550aee248a6dec4c70fa936ee13f82549b73161c6b64cb1807a32c2622c2f706bd088619b830d069a08846224b018b5a0ccc5804db781c200aa5d9c01b176535d637f8d749b6b03ac60d4b8d888e2e326d9c217043201d41834db188ea0dea5b9cb7316e136be2368d4e9b0316b46c04b2381ae06045914af789ea2bda6afc03f1abd138e06f80e309c52f4e1788bd29b5b09fc6b641f584da07d259ac54304da2cd250ac431142936ae24b8d369b5309fc11d4da7886e0f522fec30d066e17f2331c4f3091d066e0cd86430cc5329609a8ca49b4b00bc0414da381b604626d0c4290d35367e06d814c8513090412f828896e72dcc1444d9b87de1a0269cc02f00cd318e21a8c62861f0ab41874cab8a66367232bc1b3047e195a32aca53149a19545284c7382462952628c25f051d2ade0208110905f25cc4ab84bf12f91ae62a08c950ca61ae42b4482d97fa0eec415c00d00262c5a2f8c36f0d690b8602b805905c10856648821488d718ac2f8846b0f3520a627a848e88f306841968d2c87870f0c4148ca7106612cc41584b708ba205a1e1cca710660f0c2cd85c7105e15842b2882d102e366c29a43c38786329c41988170df615946ba882e8787329c4198c73105e1584416845d10560f0c61284bf104d0f0e62884790786329c4198c73105e15844168ccd0df632ac4138d57156d32ae6538d3910653146653883318e620bc2b0882d0ede3144653883308da0e7461f84cd105511e6653883318e620bc2b0882d199a1bec23c876f1b3e32ac4134d9f994e131c419447980ea) (ReplayFast.packedGroup 6 0x291c0c6807d00ae0c2431b863916ae18ac0518b35149e021c1418427004e372456583cf13ee0f640f6cc5f00d9021e2138a4701aa009c00f80b101a207b423d8a4b079e021c4fb4be183fe0f5c16a849119052cd631b864d036a0b640f74ac5817a15145628d988c27184c5304a1587c62852416c88914c11f4e0a7842909ae1d462068a5c8d73007c0598b5e8bef2bc452e45518a7e29822a6c54d0aaa169a2a5c0d1019a292c4fb812907ca01b223dc01f019a2e92184c5f70612298c1328b76861310ec12e801f004a02c4184823b0d722942184c25d003e02c42fb8027003200944cf82bd06120c840ff82a10682349452943218a961542184c027003e006415e83090bee097406a802508f6039c523840d149229743a8853d0aa6296c19086c70eb3178c52f43219932180c190475183fe0d0464d8cba8bef293c00f826784de298c21d826686f3292c0c082d50166294c094831f94aa0b8c52b864b06960cec33a8b5704062cd208eca4f0362296c09286530d320c7c696812102390c7e21885450eb20efa12bc27916bd081605d813500cd001e3298b2d0d3217fc1dd800700d5072e1358d30823b033421c811d14b60734525805d14c20f840588be114a602fc0e5831f050609fc52b8a4f14a20d2c2a1855f0c9a198462841cb94c2296c531853f14a6017406680b104ba072c6c4820503f6294412b8a4d047e20820e5ca6114b6298c29f8431039a292c52980bf149e371c416411d94c2291c08e836d14b20f9c647805d08860334058825d003a01dc1bc81cd1496050c108821306020c143e9853914a6233c48e88ff0696295c256831f14c607345258181041608445278a4d039617da08ec44300ba344c08e8a4f019a365a367c2d90d9e07d208ec1cd1496110c1e78a4703021244689853d00ba03343a88a63063e295c16c80b1023a09fc3178a5119472c643a24751839a292c52381810ea132360e6812b1495184e137861298fb070411d4c6398be27da05ec0bf017a292c0e689f6977f09941474b9989320efa5bbca0b14a52dce4fb8a570696098c05d8a2f149a2dcc11e823f18fa294259acb711499282e1038a54911301840588c5504ba0a0413b8a51149e294c0da8b7703e202f4329867b177e15bc5cc8a5c8d73097c0698a5286a70f94050809704ba017c1b586b90a7a2af41a98a51149a097c0198a5300d217fc34783b9148e12640698adb14bd1ae604b8bf7006636ea325c26304e2294c53180d308762e2a2b4ca5906ce15a20e6c1cd0bf3082c52a41cd8d72293c53080c900ba328c52c83e70876073452d83670bf2294462a827f14ae2fcc52f8a47085e0b6459a45f9949e29840e68a5b0a861ae46518a5907ce01746b6828514ae291c16c8b4f0ca61a6424b8754839b0fcc52786b9141629440da8a6119460324631804300ee29343e9801d005a323429e855f0c9617e452a81cd0426222235cc6b91947318c30c46b994c2293c5318a5907ce2e1c52687d30d712eee5dd811c94171114064805d14152dde2a1854114b62ddc53141f7831a015c16c8ca3169a1af4326800f03ed328e004800b1945327603e81b51939372e12e827504ee293c52b81b505b207dc3168c829b93298c2188433085a296c52f8a5d0a0e2bc22f9c42d0be5371e0c08a468b6f097c2db4b25964a01a25b6c129148d08ae12f823f16e62db41154dc58932291a6e1c0d1149507b61ec80b301a2033452581ed13ed36fe18b8b62974f2e9c52a4dbb94aa080c5264751892209bc066875114b610dc0e58dbb0a8229820e5c05d0c96193c59b85f915c6047408c82d90006036c52a8a570422315452680b114a209dc0e58a529b7732546cccb871499364e0088013023218b40f8475189221d44066826f0a8a10c434b8c65051a0f0452e8a5906ca10d420b8045075a307423246978d2a1a5c5718b1902322ca600781f08ea30f641f983f514b629641b38431051a2ca434a800f0ea12e4e03e82691699099e130826714a62e4c5284d9186ee2b2a6c5c3751595354e2a18a609aa310bc6c58a5e9a5b124c52f4d2584c6295a631c13d14a930be5298be1842629525d0c27f0882101c204802909b608ec60382368b6f08fc14545698a7e29643e983dd18a616dc2b44b9d85c6295232dc07d0cb52d566278a4895f3296432ec41718c50c7e02e80cd15b50c5626f8af083db04d4036405984c2016458b8ac50cba06bc0da8a4d047a29440f68c4d15f20c5418f46138a822d543094b99887a01842a08c5514a206d42af8aef165a08fc2ff8a4d1782105c52c8bef13ee2e1e1088a5496ab00040058be08b0f01842c38bf2961306345234a7389be1032532ca4718be2e1a518c5790ad128be1018a548eb30f84530467387c627da146c54506ce10c41e041cb836608fc0e5822b0ce61d620cdc28d0696060c0cd4a29866602340be4a238162288621c8bd88997132c3d6c7ad1462133c26487c6942328443bb857b0f7928462bc85770edd23a626384cd129d0b5e14c82d691bb23a425f88dc93e70d4c10f49e9942204b4539484f81762d52419c57710651dc63b8884e93ab0d9c629461384de184a4e8c9d10a82150c4f949d193aa14fc4e849e78096371a211c0c7084622da4efc0cd1af1273e29788fe936b07441674989985e0eaa4c3c029076125561ce86d09267)) (q (ReplayFast.packedGroup 6 0x46e52980bd023507be05e811314c601645278a47030e002c52d830901aa009c057828504fe295c52882d906162cd43e9811a822701645278a47030e002c52d83090a8a10c408981fb14a602f40f782d908f6295a0fdc1130016296c02c8a4f0a8a291c1398a51092e372a089c00b14b601645278545148e035400f811303f602cc05e80870162294c16c8439086a295c52a8a5f14ba0d5c5cb86c683f7002c52d843100b2293c2a28a47030e01ec02b83090c36187458c869903de07ec5298ac5024a27dc00980050782045459941fb948e01645278a550016296c2188187061201ec02b861b163215141068c95149907be0058a5b0862291c0c3830900f6016452785450c91044e0058a5b086201645278545148e061c03d830905aa1924043c00b14b6291c06a801f016602c421c843514be289452e40598016296c52380d5003e009402c8087016602f452982751716095c5d181ff086a298c52f82d514ba298429f8a24810f01640438a47030e01ec0058a5b0612044c5318a55041629844fb853f1695044e03d8a47030e0c2402c80870016296c06a8025050607fc16a8112810f002c52d8a47003e00942138431085e298c52f82831ada2e8c0ff80b1019a0de44fb40598292002c02c8149010e0a040f78a47030e002c52d80d5003e10ec6b68a610162292c2a580cd0bfe27dc3138129062507be00586b900b1021e0438a608237002c52d8a4700f6061c06a83090227125c35e40878292002c523801f00b20a0c04384270162034406980cd1496294c4fb80e982522dca043c00b0292016414186b90a7a291c0c3807b0016296c1848a5504162d2c4fb40599ac624cc2ab85a101d1002e5238057010e267c0f7800b149e01645248187061201ec2a98a6303f6155429e801f0bca1604221867b016202cc30e405981ca039c2a6400b87fa27dc0f7853d02360b5452382d90016295c52a80950302061c0898a4b14920d646278a510abe2cb42ff822e8017291c08d82d914ae0c240f7853d010e11ec00586c114a5002e18480bd010e07bc29e865b14a2291c08d82d914ae0b5402c800b00f60d245aa400b817a0164147800b19be198223dc27704fa294c52880bd0cb50ff608d8a4709f607bc0438a47039a292c0c0847b0a7a09dc0fd827d14a6293c52880bd1939021e04389f70236291c1fe84fb94ae0b6422fc5f9149d0ff604389f7084e009c00f80cd01620a146e48aca810f317c0438099045d021e013842701aa027c52385ff0c4e046424883cf00c607bc08d849514be0cf4529808708be03442868141185a329c6ba84a909661f3a043c6070cca17fc5968099084e07bc08d801f01620ff45278553050236245318a5714a22efc19b808687fb07bc29e811b148e007c16c855f14ae3154528433d948e007c19e41ef948e0354013843707ae0f4424883f313ee317c0f7809f01320464593833883df009c21b83d107e627dc1f78a59006a317c1ec83d70922291c06a81ef14be063c08c8ae30c0a01aa0f7c4370236291c00f81ef14a60cf65e480d314ae2e2c16c8a4e83df009c21b83d107e627dc5308a47003e02f40f78181031a292c52b80d115b6222453141ef804e10dc1e883d907ae1244523830901aa317c08c869315c6000458641b586122af4528807d16f506460da8a46823710dc5238309004e00640f783cf07a2124429e811b13ee073423d80cd149601dc0c081fb02422eec527411b8322294c05e802703de0f3c62f811b15c61814117cbb114c107be1ec822f15c618141f989f703de293c59e8a5318be02f4036433987de317c5308b4114b107be1f989f7045e2b8c302862f16320f6418481ef0322294a0f7cc0f000a07ba117ca47004e267c19c8a57045e027c0c08187149629240e680e501ce27dc08d83d70a9203444168a628237291c06a849118be046a117ca4701aa08ba19cca4701aa0634117c117036b32346314191948e035401386c104f209d413b827314c6293c52b8a51032229842a0874516320fcc31789f718be2f9a0c8c3cf07a2124429e8c7b014718b43a24087810e294c051814f9416293a051ca47031a01f402b830905b206d42138443088a028c52f8a630cee0642043ca47031a015c18480d5004e021c52782d9029e109c221844518ce297c19c8a62810f021c52480e701ca291c0c68057004a267c2a6822f015e109c221844503fe319c52f8a6305aa0ce633c8190845f267c0438a4901ca039c2a6822f14ba01f4013802507ae153c248842d0672298c16a8a16845f021c52480e701ca01f40138025133e10f41178a4f0a9a0f5c2a7849106720b5450b8a6308660c5452f4339948e063418480d5162a31ea117c43d036b291c0c6830901aa009c16c814f829e19d419e414f8c56193408f8b830e89021e523818d01aa021c0a784d70bee0354523818d010e053c184807d09ae18e42bf8a4f05b213ec52f81b5004e0ce41eb84910d7a320c1fe822e867314f42f9874514c6193c2c386770672292a31cc443087a297c26c8a5c8aff01f41848a47031a015c0a4863901462b8c63386a9004e00945f08a630a9e14f45788a5d0ade15fa2a7ca47031a015c1848b4d16ae009c1e883d914aa082c10189f70a9e29325f0c2830aa62f8231cc027004a109c31c8a170aa60aec67b83d68c73298c21685f6810f) (q (ReplayFast.packedGroup 6 0x9fc1428a4f14a2295c1a58b87149a195432b80a30451044e06681cd1496017452d8113023a298c21d80b1050609fc1428a4f14a2295c2af864d0cc21d1c6cc411d94b629845c38a4d0ad218641fa85f90239044e0668a6100ba150c29f8a4f14c60a0c5af40e996da371c16a8a53017a0c7a009cb2d0d1e04940098c52812b291c0c68a6480c702f45298063000e1b0452d8a47092e317c52380bd14a6018c00386c114b60f9404c8095012e03a452f8ba300be293c2a18d930d2e0eea074cc5f148e02f45298063000e1b0452d83e50132044c0748b9900be150c527411387ca1a5434c8ae30c1205d4001806a800f27dc05e8a53013209e413a827314c6293c52885410abe044c52d83e518be001a089c9f7148e317c05e8a5304ea293c13b8a5705b209e4531854104e629442af8b2d0bfe193c57180950d9e045c248800300d60f641f5868114b103a605980bd14a6095c53186c10162296c21a80e906d62972074c3e518a5021e53083ef14b227dc0308a4f04ce021c531805914a62fbc2ff8b2d0226295c08f8a4b1b5a03a208fc0bd03062992089c061086e0a145834087810e29740308a4f13ee0fbc52c83d9086e10b408980b1016603443098dc71495044e5308a4f0a8210b44fb8035014e222452b815714a209cc52980bd1612184a043c061149e099c4fb83ef14b200d453083d90226298c2a08087023e294c1398a5102af157c59685ff18be01aa08fca61149e15044fb80bd17de181c33286a514620a2a043c061010d044e0308437160e27dc53083ef14b2018402c8a5317de17fc596828504fe295c074ca51169e028e16c8a46810f115c5e0405981a6095a006ca4b13ee04a4006811b0132027c02f80279986293a006c00d04f22e8a006ca4b13ee294c0138a4f0bc627dc00680e8804f280c08d400d85060a145278a0314ad002e013800b14b60164524800d084e10bc2148a5f14e62972006ca470612035400f800d14be06d408f808714c6055c22380b101a22e8c0668a4b14a627dc09481aa810f002c52d80a3149e15140068a5f023e021c0da8a470612007c089818117e6292a08fc1b50146293c0058a5b148e0c240ce811f03de298c2a281f714ae09f4528855f0ca61a64632828d14ba2b3452c411f815e06d40518a4f001a297c0058a5b148e035404a80bd14a60cf413c8273023e298c528862f0a8a328a0f7c1b50146293c523830901aa0a1413f8a5714a2063416c8b9e833b06d40518a4f001a297c02c8a49148e0c2406a84df14ba01fc0ce81ef14c60a1452b818d170907be0ce80591492003452f84df14ba135c0da80a3149e002c52d8a47061215140fb840314ae15bc13e8a50833b02bc0da800d14be291c06a8095017a294c19e827904e6047c5318a510c521a740fd40a3801a297c051827b14a20a0c531807d061209d452980bd148e015c1408a57031a187434f81fb0d3618f430d8679169a18ac05780d503de292c1a5819d0d261afc639820b13ed06760c684910a1a143c0ce8115067507ee02c8a490016296c26b84df0d9229720f7ca470016296c24b81cd13ee028c13a8a53017a291c1408a57031a09ec528807d061207ba0dac00b14b6125c52340a3801a297c043800b14b6291c00f8bf30872292c0588181019a27dc0948497001a297c02c8a490016296c523830901aa1a4c30b807f07be297452c84df1599021e00f80b31639003602c8a4909f2003404382d5004a028c527828103fe267c07380e5064231d2043c0a3149e00341408a47031e002c52d849900b2292418480d5010e1af403e8dbf14a1021e0058a5b0d72021a006c0a3149e002c52d801f036a003405980bd14a6095c13a808794c61544043400d94ae07ec0058a5b01aa291c0da8bad0c621a6431580a3149e063c24c80591492039402b8309004a1af45c9800d14a20f0413d853d03fe171417341fb836a002c52d80d5148e2eb431886990146293c0c784990612081c0fd8a53077202f400686bc836b028c5278a47031e002c52d849906120b545058a5314aa02f4105820303f627dc526803300d218240da8b7b0d3214f465b41fb841619ca051c1fb14a6002c52d828f14c615140518a4706260c2c04382d505b22e9c52b40a38016296c52380d504e609dc5288a5705b2028c5d6431380b20544524430b8016296c1478a630a8a291c0c784990612044a147c1fb14a6291c0c7800b14b6126402c8a490612035413c86b902ae1af414782d505b2292c52b835b02a20d1a0abc0591492009c012807d00fe29440ab8a5c851f07ec52982790d72291c0c7800b14b6126418480d50d2604a4639821313ed07ee523818f0016296c24c81fb13ee07345258a1f14c108be2a2811283f702f4523818f0016296c24c805914920c2401380250226151453181fb00fa01fc5288a5d04fe055e220823b02ae10320fdca470612063c0058a5b093207be06a8c5f0d25044e5fe882b0781016608980588237178c52b41138226298c00f82791712044c21d8a6280b3044c531843b0016296c523811314c6294c08d8059149e0b6452b85e314be126405e8187061201ec02b81ef0c3a1aac01384fd09ae13643a841ef948e0164527811b05b2295c0898a630016296c21787588237294c0f78059149e002c52d8a47003e046c2138d51016203444fb86bb1495) (ReplayFast.packedGroup 6 0x9a053c311014e131c2668946817b10d458d40b39b821f2a053c31112ce0c44260894c814302843f187cf09521f6a051c0a314d604cc50340a3825a049c50040a1814232043e340a1897e28da04dc7b70f7612fc3e140958a0a2ffa043cca513d101f62368ab280f70cbc15a80fb185501b62d78d7080d30e643314033873a30dc245402d86621d7a009c59d0e8100362ba8840801700ac55f80098726122a003c1dd199100161968360800300040068a4f000a192c52b4005801a293c505800b05aa00345278a47014627dc0048a4b0252000405080070166294c132825f000a298c5288a5b14c22af41a9853d14ba2fac57c400b801a293c52380a313ee002452581290002001c059800b012a294c12f8263000a294452b8a5b14c206fc1f2806d002617fc5978a4880270c5c626815909d628a2006c001000e029413340058002098c52b825f14a209945318261149e2e745604001800e034400080a3001a2974525802d14b6291c4fb8005149e004c2ff8627165a021c56e8c35092214f459486be801b291c051842d08560032009ca4b000a293c52380a313ee04a40038001005a296c059806500260ce40018a5915a21a0429e84911af62b8c35f40059b76291c05189f7025202545298033000e02cc0538b710bfe181c5ad866500d229443a3800514ad01a63038665012a294c00380b300d20a2a019c00105aa00cc527809f148e001c05980a313ee317c3284033800e028c4fb80d101a603a4525402d948e001c0518431085e0344006ca63001a297a013c2b11b2900060c8800080130344003400182260002002c1b3045500060138005149e000404a8a53148e001c05980a313ee0154599802d000600d40198b0514b2293416a81148003291c00380b3014e028c4fb800b133e01f403f807b013600040048a5114ba292403281bf062e17fc62681590c4e136c08b8a2906aa2ee2002c0a313ee317c00380b3012a294c05e83490bba001c05980a313ee01940898001000902f60138a47000e02f406780048227001c52380cf8302370a002c09514a6291c00380b30152028c4fb80550d362d3459987a50bfe1934002849100da07c41ec83b70a7a0f5452d40bd948e001c05980a313ee01f403d809b14a2292409c8650804f291c00380b3014627dc52b818d017a294c0678a4b0252009c5bb80bd800e02cc05189f700aa291c52b818d022602f208ac1b7000e029c05280a313ee002c0ff853d0056350c1b68a5d14b62b3c5304013814627dc01a80070166028c4fb806501a2004a089c00714ae370c05189f70002291c094865e817b1a6c31e8a47031a001c05189f701a2034c5258a530696213a057c4d715e10256069800680c70db41e74007822602bc52d8061000e018c5278261014627dc05e8055086e025453080b104fe294403e8115169a196c5ab853d17de2b4452c4115812a02bc52d8061086e02c41428b0914ad0256531800700c6293c13080a313ee02f408a809514ad04560578a5b086e044c051882d13ed044e0578a5b00c2001c0318a4f04c2028c4fb80bd084e025462f8a5718aa2944089811514c62b4452c803500ca17fc5308b2d0a82157a08ac0af14b601840898a63085a2974213800700c6293c13080bd014627dc04a8a5718aa294429e8dc90abe2b7459685ff0671044e0898a5f000e018c5278261017a028c4fb809514ae02bc52d806115b5044e0038063149e098405e80a313ee025452b80af14b60184219842b14c629741428b3e815f044c04f80ae8227018c5278d53000e098405189f7017a0f8c2f640af800e018c5278261014627dc05e8a47015e14f40898a6314c20f9408e842f14be125c08d82d903ea193c5968ae30bfe31ec0018c0e8227028c4fb800700c6293c13080bd142902be523800700c6293c13080a313ee02f402a80af14c61514218822f0e062c5c324869b000a04544ff40af948e001c0318a4f04c2028c4fb80bd14c2150c1f287030ec62b3c36e8a5d14be00340578a510abe2cb42ff81ec815f36b4011873508aa1ad2031c06304f629441418a63000e02f405189f714c228bc5268b430b6e15bc3308a5d16ae19745f78a5880c7017c59f8a5d015e018c52d40af80be2e92031c05f00c62c7452f406380be298400380a313ee02c421d8a630a7e09940318ace80d308f43014063831e291a003ca53000e2982009cb6d1495001e0a780070a82150c5318a5b04f22dd2003c0a313ee001c02f8061148e018c5278a5b07ca02bc089871705b2295c52a820d149a06c401980690bfe1a3c596801303e2298c05085e31732297a089c007014627dc0308a5b07ca017c527806305aa044c526820d14a9044e0f98033164902be00380af00c2017c2ad85e318ed02be05189f700be293c0318a5704da0252003c05914c6028c4fb8113149e02bc5c780b114a2001c2af8b2d0bfe07b405183ed13ed044e05189f71716047c52d8201149a018c089411f84ea1b02089c0a313ee0f94019842717ee01a452e85ff087e1a3c52f8dc5077d02be13780a313ee02bc2138113023a1b0452d411d87ca17b2089c0a300c627da051cc2f170e028c531805d019a044c21b80b1149a117c530825d017a07345258541036207c4577864d047e198452886d704fa295a051c05d019a044c21b80b1017a0a1c0e68a4b0506))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd4260874e832b19a417f819482ef028c6538ab08147028c055806100ba05dc1fb845f08ba1bfc26686f1073a1baa0bbc0a30156014c67f82570976131c397817706e21cb20bbc0530e661cb41d1872904ae08ac199857b18c1028e0bb80a283e70cdc6a2830c82ef15dc5f486cd0d6614742b0852b03e60dfc2988579038a05dc0298023002e0ebc37c8299054907ce02981f30e52116412bc4cd0dfd07ce030805d07ed05de14384550df5028e0558cff08aa028a056c177172205ca055c08705ea02b4055805d004228cc0f981dd0532243a0f9c737015b005c04382fd015a00840f98257058a07ac18281c50b822c043a4874f0e161d2c2b0824e858b077416286fd08aa15ec39d42c580c2017463642278b421674030805f0ab902b6056845d044e351c58187410a1a1674509858d0bc9089e11382878532284a113c25708ba0a1c0f982c50baa115c38d85fd044e1d32162c6fd0206347427a8c210df615dc38042a586660ed2143c2871425095e12b845d0dfe115425f87430ae61da2151cb270505095e182808683e7117437f81f30e2a32cc3898ca7097e1c620f9c6ff0966329c38c4087858e117404340a38aee1ba2043c087014607cc3758cb303e61bfc0438ad7035a1bd20f9c2a303e61bfc0518d8305b607cc6c186ff0146018402f849f150e10cc27c819301d6040438581950946095c3898afd0cd61abc28942a381462b5c6c1874e835b12cc37640a3810e028c0d684bf0dfe07cc25686ec83e701746aa41ad81462b5c043847d00ba1d5c37a8147034635f2051cad7010e017444180a30dea051c25c81448147317425f85030dfd021e02e801f002e04840d6808708fa12a2043c1ad0242017400f80170952021c0d6845700ba028c6598ca501d607cc152845700be017415141f380ba028c0758ca503e6327c25741f383e60a9625d870c83e7017c1728aeb058a1c3c15281f285cb017c333867f09760d3c38a833505c9021e56b874f0b5a017404380a3097305a465c44af89761c52254c111014506b602e8087014a04840d6847b89e20cc42d785de859b0434198848b0b4a0b32163c45715ae2ac4029806100be11ec1728257066a12e425784a91b5e1cbc39f819300be017437780eb020e1c241a7867f0cce1d7416344a9895e2b5c25c84a9156112be56b847b156233fc257805300c212ec6d7872e89a312ec39744b980ba12e223dc05d08f612e60a3808719fd11ee56b8ab100a6029423d8cff035a12e425d8c6b0e5d12e667f84af898e1cb223dc19300a61c4456b8ab100ba051423d84a9834630f223dc0eb08ae017c02e81070e120a8e5ae82a288bf12fc22e86fe88af115c02f805d043a0a6437b871d08aa117a23ac51d0a8d117e2bd871e88af117c22b86ff194e0bf439384cd0dc9117e22b86ff0e3a018402e81950cd21c9c1fb84550e3e15dc392839d097e1c8222bc45d0e390c8e1918ac2888f013c68844418e0e1d82219c05d028910be48d8575103d108e2d680e109060132206c5c3068e128a19fc589067e27e2201cb6304a90ffe0b985d502b1028605380a0878b0f14499438d890200f41c643fd8bd221a428d43eb892a0a0a1eac5ad17950f2e26184bf10390efe02e80411b6d0eee23a84a0876f2b94141412f806202ec097806486ef0ddc6a5839083a31694238847303a200b21d8c3b1127e15ec42a43b18af220ca1d2cd211a510dee55985a118310d1e2e1836d068e0f421bcc2f518290dde29a8c0b03d214ea0edc4a506f6128a0e7c1cf03b600aa1b8c46d187d0c3e19b830e86bf22f425f88be86b7131c27f426d84160bb2134c26d04d22a521acc19519590d5e12f864686a731e4270434b8b3e16642d28c7c868f142c62d410581f20414015428b82fe0a2a144c0b90511057e278815e85b30b64587433d88520ffa19dc51508450ce617e860c837b06f4655432f816a34e2195c5c707950c860938d8e863f124c6c643138b86158a185c0d716710c261938cfa85d313c46a442d98b82349a15dc4f5157507be0f784ae857327cc10e429b87de2ed2147cc8b0d861b7a146c4df1a350136026867c851702dc0cc4283830e368a140c13b13bd09ee1208da484cf01141fa861908422d640ee83af07560dc43a0426187ba275212bc59d0eb508a608580fd0a51080e1b68b308027004c4468203110e12cc25f84cd0451004e00985d11101004e1018887096a1e1c2548879002619a20f8c1f1053508d62848bd8845f13c43da422b8b5a3102101c45d10ce080c44684b7099e130c114cd2f1101080e2e8888108ba219c65484b90f0d07ee4c381ea83ef171c25141f58ae233520f9c5c505d107c621d832b06be2d9458f41ef83de12dc3e241ef83de12ec26388fa83df1ea425687aa83db28e468a88fd0f8e12e44a341e5850207fa0e6c571104506fe0c08198836f168c15d82b919d906d61cd853a836315842d98b50833b0ddc1e74191804a00a4678893d0761055e26886a10d461a3c32083b9013e02640cc40ef885e144424983b901de13420a7cb790bd104e606c8620825310ac62c412581c62a9a08fc2fd09da041c24485a508e211cc4da411d862e1372084c2fd1155033e08480ce8237076c54941179ae6333460583911a1104561978c7105a1044e1d2823481f70bc45f140e9865e07645e940cf83ca) (ReplayFast.packedGroup 6 0x208a2a8c5750af623da084c1e10211153e2648ce088af1324267856708ae2c0c3ee4529951615d468045158aea20da280c4b7098625220d4c2fd0b5e0cc408081a8879b133c26187c887430e842ac41b78b0a0f342ad40b3816606dc1a9cd571aba333416d41b785ce06da010c5a10a020d4c010432b86662eba0dbc32b0b9a06dc05044d19032159441d41b7836e0b9e2e283450a0a118c05841b785ea02cc28a85c5036e134417345158656173451d42e3843e0b8c10c432b865613fe1898441868a1102195c4ff08da02cc28a8397065614f227fc32b0b8a02cc27f85288a2b02cc19585c5062614ec29a8d090766168c29183910b1e2f6c54285e31ac90d161a2858b19110cae05985ab0a4223840fe832b03c7332466681e30055013605581050ddd006600c83a9009a14521e1c3c3128215ec42b454d923e15d4410404d9aba16ac29a85a10b3601321e1c5730aea0f0a2a5c4bf095a24b22a4c39d19cd151e67084bf0fe514a660f8cc7094614d41b685288a7b172c6b345318986245a294c535178a14da28ac53b0a6e0ea41c8451380560e441ca853488bf116c22580b0816702cc22e80b308be02542b3856512f6116428944fb89da16b408181a3015a20a41938c0716b205f2223c4471b7a2522059c45f09f6145404a8529016514562b38a7c89f7145427d85299602149e22a88308a2b132404a45138ae624ea285c5730f7914262ba897a89ff35dc18984e188b602c20fcc0ab0e8102ce2708565016613ec48881f90fba131c4a744fb816613fc47484fa89ff13842b280b303f2173409844fd8fba13ee25f87c889c302cc270845f12e613343f284b3160625a2270c0b308be173441740b389f613842b0845f09fa1f7c05984bb12c62f1c4b644fd89f6138427e856108be133425987d7178e15dc3df44fd89f6158422f80b289f713840fcc2f500ea07e425c44e188be15842b3891309c213343d844e188be159c2b089130ace158422f84b3121612fc581890089bb139c2ef44db99b22452268c3450973113c22044b590e2253a119c23304a9043e25d84cf117503fe08780fe845313d411444af921212b447f445f88be07f42c1855b079a0ecc2c7448d8c320862026c04d091912a6254877f097621ca254c4ad098e1e0222fc1fd0b92160c63b8b0f068a15642ad852708860f3c220c461016107d60fa844088af13242b38cd0833b10dc0ce42298b4208a424441d58a06075207fc0ff0055111e25d84ad0f9103f607e802a888334ac408443395fa004a091c1231645017602e891c845f0ca462241d1845e118c14f8005039a309a0d4c1a317da0d745618d5f027d054608684f503a1033e067809102a100160d48004883f2244263878a87fb068c0a141d183a2122204ac095160201820eac3fd0bc9054627a8c2d091211cc55440cf89ea30b4244848f08e611c40ac841e80170c9c27a809102f60544067802703aa002a217c91d0f5e12ec484442385862bf40e280eb05d1107e22383ae86a3218c43242e996c20d4415240cb8436085c02280cb00ed02b627a82e90e82040c0d188290a36012c21084dd01590cfe189833e812b329c04a4017802e108a1ffc01714190ff600b83fc809b005c02641d1802e07420e7c017039d041600b810486ef005c1bb4229802e08a21dac01710d107c600b81f08767005c5cd411f802e047a0dbc017036d045600b81148323005c0c84125802e04921d0c0170a510cfe00b833e80b3005c02c439b802e2dba005c01700150e4e00b8a228723005c6054387802e2bda1b8c0171b710d6600b8dac869f005c6b64323802e1622184c0171719045e00b8116860b005c1844303802e3582172c0171a810b6e00b88d0858f005c63842c5802e23b214bc017052d0af600b82bc8577005c15d429d802e0e42143c017171d09f600b8c5484af005c50e423b802e0a72113c01717f107de00b8bf2839b005c56d41ad802e2f22058c017016100ae00b802a8157005c55f40958156025402980170b861de41898b7e812b025451d41958b5e0c8a04ac017015625ac2c98779012905de2ba8920815702ac030411194ee2442055c053014b2b242c98299054a0e840dc80a3847636a413e85e680c310bc2bc81cc80bf005c600405380a623d42b888f680bb15c449040538aee15cc48d4023920a0e1c48e40218a02179200fc3930e61005e029830300a60a7c00b805300be0174180821c802f005c030805d01460fdc37a801f0e7a1d3a00fc45d09821bfa00bc0a3032a017402f8219038a02940308023003e005c1fb845d0dfe300c39183591106317408884f900420ecc0ee8d4d01260ffc0c985130d5a199c26686e0804300841cd841f02ee3672051c19500a6017c02e821d1562028c2d680ab06b2336c62e419580a6017c02e82f7043905de5748052815702ac26784b70dd902ae26886e68147014c3968301098e33fa016c10d005a169424440878b5625aa029c0a3010e05dc05180ab00a6065422e8ab119fe1cd426384bb0e5a32fc39741958dfe028c0558061032a095c37a822703ee06b212bc6ff099a130425a8cc0832b02ac37984cd0ecd05de02985bb0e6a11740ca40a3994e05dc051844100ba014c39c80ab00be0a6410c81d908ba095c1ac8c0282ef05dc030805d07ee0e74051808708ba065412bc0ab0dfe)) (q (ReplayFast.packedGroup 6 0x1ee084800d801a01ec3cb84bb099e131c26688b1112e22a445a8bc709da22844aa8577117101ee006807b02161f3469d84bf08ba1f82085c10f001a01ec3ec88e7058e12cc3d987e108a6159408587e680f7133426384cf001a01ec481845d12a501ee03d810f801a16d4088846d09ea0544244801301d6335a03dc4c7097600342da81110b9a252c2e786cd0cce0544183801315fa049c53d400d801a01ec087878f09861e2c15a857308a61e32087c00d00f6043c0ca807d0ae61e320cac00d021e01ec3c884b70f1612cc0858792821f0034294807b801a133c263807b056a107c2b98453113501ee26684cf001a01ec087807d032a13b44aa8554832b01f42b9889c821f133426784bb1126042c456407b899e003403d8377178e026e2b8889e80f715c415240618ae222ca006c061001a01ec04d810f0b0a16d408885cf0d9a19c42e687710baa26643cc410f801a01ec2e68575108d026e0878061801a01ec2638061013615d40ea857309de209a04dc4c7099a1452030c4c7097615d441a400d80f60034030809b00fa15d42b9876e8137026c2ba87730ae612cc3b784530ee9043e03d85750ed5026e2ba8b1080c301ec00685750ae21dda006c07b0976133c2668061001a13b404d807d12aa154a04dc07b09761334030809b02220ab40068195021e13b42b1419580f612ec266806102160036006807d19c1026e03084cd099e12ec03d809b09da06544aa807d0aa2201a0cac8cb02170e7461b8c3e813715d44074061899e01ec030835b013616d4088810b0b9e1b3425d807b0ae219c42bf8573032a24ba1adc4cd099e12ec03d83c300c30d6c03043c3908215e408b409b813631ac26784bb00f60f0c40d857912110f0e04d807b09a1026e088809a8217133c25d807b021615c4467835b978e20c2174c5710a15026e266858709e624d203dc07b0b12026a10ac571088d01ee04d81510f5a01ec2b883c28137044410a82e906b6026c278848703aa12a2243c111042a0ba41ad85b50b9e1b3433386d50d06108c2b8850b0b560d7404dc09b0efe12fc3c1409b8b6a173c36a86830d9a199c2e684230ae6026a1adc11109ea0d6c2d6835c86b70d6c3c18cfd099211b43be8487073a15c43c2435b8b6a173c366866715fa03ac2478c1b19ea15c41ce811685d30ba42d582150b6a04442e786cd0cce1b5434185bb06ba13342638875084615cc1ad42e9822208542dd82e8855b16d42e786cb0cda0ab419b82df02561d92174c4c716d6131c2da85cf0daa1a0c366866705d116ee2da81110b9e1b3433383330b5a13d42dd88cd099a133c25d85c110ca241c6da8afc8b8325546108ccf19f916ee27a84cf0222161c22e80948b0f13342da85cf0d9a199c2c38c1b01d62bf45404587899a12ec5de42158b9a0854580879f0f4212fc2c287a2859f0a9c2c34215899a131c10a82cf08ba236a10ac4cd0b9a0ccc10a85ad06ba2a0a2dbcbdf12b116262d7835c842b077400382148b0f0ab442e4215860e0a6427e82148b0b13c40ea45818aea200a174c2c315fa071407582e9124d085614c821486ef15c444a407b80f60dda2bfc8431332230a2b4c57119890d0e1a188528acb15dc3e045398aee24c2085c80b0af2238a07ec4f50a7235fc6698523021603f22b1c3271811085612a825b157a08522afc5731a150e461c885368a63230440245298ae21e52290c0b50a5103fe2d280fe88d71484663400b821a002a0eac5c303a90d1e1a388f884f702d413d402d89ea00b2068c0d117a10026238800881bb0374235452980722f3a185c0310615064600d8190827304cc09c419b817e066a25ec0d110c10f2e17e84bc868707cc46342fd9a020f2c2648836859f0b3c26384c30f390b3e3cf84cf11910b1e26784b70fb1077e2e683c30af21dc2089c1df009e0b4a07fc2b301fe044c163429d868602c208bc83d0da503de0f0829d05fa0b3c07b811684a7094c62542b5856a12fc266878e823714a408d88a48a5312fc25988a28a1312fc256887c854b22bc25d8794852f0e7429d411182220a94230844f052d141e2ad85591b362bfa1c3c2db071e0e1a118ca09046202c210cc299000e077453c8baf157a0fd410c44fd9b662af412a4403897e0cfe259894a823712b4456408f8666023c08d432d880636ca14bc23b0646163a0d2c32d06260cfc0d28296894f14d42d084a6896b141c0a7445798ae12d2152c11108ae0a94273c4f518750ad63c984c711490a762d182b3056a0a7429a44d188a620c222bc52702210f0e47484fc854b0a9422e8110854b151c22a8111854a044427a83c30666139a1e1c2a50aa60f0c61c811087870184152c5650ace044416c84f5054a0ccc60483c309f6133c3f243c389ea0ccc6048456854b044415282d90aca355c66680ab07862acc08842a58aca159c16c850882230a9426882d9066614c408889010ac214a447f4531866613c4273cc0901290446199852905b2173427385610221139e48f8571123100862738020854b134416c84c3066615942b3895705320774152825b011e3562294c5ab15920a640ee8b7d13f5134629484d108b2154a010c59b0041134616c8565098613442ba895c8a5314a416c85650a61155e4788575102514262848850803313d46a580191aba0b6a2aac573111d154e2a888170ae6) (q (ReplayFast.packedGroup 6 0xbdc14f821e80430bdc0d2802080f7163c22d844b073500364f78a050019018606b80f30f3500b669e883f098a1dea010c02d05ee008419482d3041e0d8c0d082c0805b008409b87b880430bec03d832900fa3024010810d005a01842444021804207ba03ec4f500f613dc1d581e100f613d427b83ab05ee2bd41948113072101ee01082f7059a356c0f6402183420404010406188e201441ea83ae80a704b453a403b807615042a18aae80772a7429f8aa480430be409f40199522299c1228a94802734d44b8895f09562482006c9ef1479002e2b888488013133c25b87d4800f001c22c800a800f002c00680f70012001c005800d1162004c05684ad1151004e004800719d5002e0038009116a00340058b03097e22a2005c009000e22c425988b48013003400480f70032004c00580070aea35a43fd84ad0ff900660058009000e157c19982188027003400480ad0017001c00484590135002600680090212002a004c0190026002400381110aea1fec3f685d50fee0aa416c8151100211a43ff40098666002c68380088033004c003811a8017004c00385710015004e0048c390012001c03084b3099215c44578bc71129002600380090ae6004a004c007001215d42b980190ff1004e44d84bf1139002e65088a68013026c003c009001a042401d8459000e002c00980090a56044402980210a620024043803a80a7002c0038ce2807700ec03d8008807700ec003800b002616d408885cf0d9a199c16181c5054e2c2c07580090a5601f401080530a6100862da85cf0d9a199c16186d50d0619c40f9802080fb0b0c0e288151a46014e0da83c9151500ee00585d4801300ec00681a90b6a014c08885cf0daa1a0c36686710016001c2ea8009118e214c19b830d04860d32004c00d000e002c01d80090af2324c25f884c8013040400488308077014c0058007001a004c090803b1a7e20c201dc111049e16d42e786d50d061b3433883430b6a04442e786cd0ce21b2c33682a71616093c01d82e10af2071c3828805066e0c3c18682dd0bf60b7c576825f045a1adc32c851d01ba1642029c00b03e900862da85cf0daa1a0c3668671049e0a9c585803b066e0c341ab834c8017001c2da800d02220ccc01085cf0d9a1b5433386710d06047c02984f70122108c5b0817b0026064c0cf81a302920454005830f0eca0cd4083810b00fa112c118407d897e2312029c07d000e0ccc10c822b08ba16dc261805280fb073c006807d1606001c08883330b9a0ce4009824f038a332407f41cf801a01f45818007039e24e425f8928839f001c672800d00fa2c0c00384bf0b6d047e0758101086501f603e8007097e2e5203ec00700fa0064085c33f12a501f60038b010b6d0086003833300fa001c006802116062aac46f40218666001c472802100fb0864477857708b2235a010c007096623aa003c11f0042001c085807d08b211542ba82fc823f001c6b4810b801a008400384591606042c2b88575107212fc424410b800e042c0888021001a16d42e786d50d061b343338b0308b2108c2b8833910ee12fc442410b821601ec08f411583ce0b4408a85a31a0904560f382d1022a168c53f411f8042001c085807d0b56047c6a682d902a20b3c40481110aea155c234880c82a3170c25a411f800e0ccc683810b801a00840038b0308b215c446e41078b8602943bc845e81ef068c2788c68800f001c2c28020800f008400680070a8e153c07b8107106230942a940f7822220c43f78553049e071414b4007801a0ce40068021160616d408885cf0d9a1b2c333811f01ee042c2b9886f000e2bf449b847f0a3d042e2b9892481ef044400680211606042c08f85b50b9e1b5434186cd0ce2199c19984bf0ae621ac1278afd038a03ac11080f706bd047e49a84bf124d042e00680211606234c25f88d481ff07740e7829909f903de19983130b861de406781e903ae16ac11d82e501620c0c0468523158e05cc18c8258819f08ec5be80b0804300340108109001a008406780f701fe15c4229819481ff047c07bc5cd01fe042c07b8a3a8217041c1d1866281ff03fc2b8845681ff041c0348150819f042c03d80208013002407f8a188017041c03483310016033a085c831001a0ce4010c10b004207e422c8c3903a907e6010810b001a07e422e857310da12dc42f41f983aa07e42a4835083f3132425b887c821f249425989228043044412781c502161734010837b08aa116451d40218b6a04442e786cd0cce2bf4075824f038a042c00681f9046602b40d1810f004108ce088824f038a33242da85cf0d9a199c57e80eb0a8e0a9c08887410066119c125854d099212dc4b141f9866600640fc821989e230220fcc5cd043228ea010c5ab12d614dc29d8d5900422bd40ac8d6a839f0774047c08f1ab1042e00681110216073c2b8887f095a21da0eac50910e612cc43a41cf8b6a173c36686670ae22bf422b80eb021e065628084ae82a315c40a88961099224220a8c4b70129042e00684fb02a2042c2b8857515f5042e047833302061d040678473021602aa0a8c00d0206173403488310e8211cc673839f071e0ccc14c81f9039e0542026cd5d00990546196810b80520a640e78325046502b608583270159043e0d18a40821713c40d18741020605f441483a9074605040558d4b1abd) (ReplayFast.packedGroup 6 0x28fa06aca75153e286c0448a9b006a01c41ec80150a42299c0b28161151a2a241518204811301c41ec801507ea0fbc50d8a9d14ea125c32e8a9f01aa361c533869515c6058407140118d1e189c1dc8011023101c600f80df14760224038846b0a6901c606f801f00e2022454d852d1545037e2de801f01bd022600f80891476037e65481ec8113124406f8a9d0112286c07a80150842105c5338133153d03d606f8a9d07c6007c00a81d51ade0dbc54f81331b0e299c34a81650c862a346c288b71541022624880df03aa04dc5468a75093e22dc27b840f0302037c54e8015139a108420b8a67153e02dc044828318262a22044c42906d618a4315869d168a0684200808904ba088c11e80e1833e2a5206fc01f009e2d4c1b689cd01be03d429980e1086e2b9a07ac1d501ea35e410d40df803e013c5a9836d025a0eb2068c04f16a6037c1b681e317b5030e2488495079e110c550401f83aa007c0618a9b01a22ed445b8aa1153a0f6c249849f0349034608180c301a22a7c07c8ccb1536007c00a8ad701fa041c53384110f7612cc3e14107803e011c5808c3081fb0fec3e840f987b22a6c1b4847d002a1244368817114ce00e420883890d0e1a3434786091b0e0cbc54e83f31435034600f84350186332c2028029003a0aea061c01f03aa0a6c06883f51892030a068c01f03aa0a6c232843b01872a8c56b855b0076029e08881c0803f273400f80c3153a10dc0538399009e120c1d18ad115ce0f5419980fd0436186407c82170b1a0e82053c437003e13cc4e68a9b0e62332c2ce85a10b4a11b40ce8d9107ae286c083859d08da03440538a8c81a307545d5839b0bd1030e00f847d002a0344546812715361cc466583db06ce11b407780c315421124286413387c60352093c3a307320254090c3e11545038e1418a8881a3005406884210732105c5338a9f026e286c53a80db87c6125c06ac87b065d034600a8a9b0e62332c2368bab02b62a845448a75092a0edc18f40c3976e2a741ed81a509262b6455040a787b2103c23e8035040a1804322838906d22da454f4053939a177a00ac01500a6286a00ac015024e29b200ac1e1151a029c28b8aa10a32048430c8a9b13be01040ad83f308a600845448a9d03160c7c00a8691156e2ab431a80d509c6102c0f9814c814f048430c8a9b0186299c0f08a8d024e29b44ef804107b20fcc0108aa3153a0d9c0ad8a89002a2adc06a80e314ea061c24b80a709ae054c0a680d103ee18dc31d834905262d243328a97077a0a2401d827f1529029e053843915bd029e24f8ad7014d00560f08a8d02b62a2454d836700b6030c533803900f20e1c68f8ccb035e2eac5508a75063e036c00a4127824e29d2061c1e1151a04840b2816d02d629b40fa80c3081e106c2108a9f15360da40998a1b19220f641f98069153a10a465886870d1e30cc18883b88267078454681650265030e0f08a8d02ca29b40f381f503c22a340ae816502d605b40908d5f03e2030a0fac1e1151a05ac4e68ad483e7136454f4133826629b20f3c133143507960ad8a8c83c304ac53a41d9840a18143218a2683af0fb455141d5819a034c10e41d19366177a0e7c1dd011d071e15b8378838326042b985750ae2250c42c8d6912f906ee24983db063e1a5434484d4837310e405841b58b6611d45f441a98b9a02cc08a8306834b069440d890d148a24242d58ac90ae623ca0d2c575121900ae0f481d70055068602d807f08522d320bcc17d02f2037c55b417b823e17240bd419f8baa08e20bdc11f045207f42c1855882b30924175415183723014679866e801b2f6c00641498832177a09fc19d001904c615f88b6825b33341d38512824b2b743408424821f152c087411f822a001a04dc4030135045660b8115023735dc25c411583a211e43d641138a5620c2086cbb31b39042e300806a803f11c400f41079a66141a07ec0210375009e01384b3099a1f62047ccc901fa023c0568333068a113c06740fd811e0a5c0838546811f03f4580808e82130afc1ff40fd821203f40848ccd072e0ea416d41098b9a041c265853b0212041c2ea80ad0b5617341a38af5068a171451d8d4f062605642d2837305ca35aa084c0ad0b8a041c2e6823506fa2fd451d410785ce02b2080cab509b503ee23683970a7903ce67084c90aa502b6003853b19920a7c6bb8ccd03fe12341808216811b0234547400b80162132036c06d19f10126024825281470704051409b972a254a036c06d099a12cc3b9406d8eea12ec420402792ca12ec3f040218dc6009c04d8021004e01b401380ad1a3203ca056c101188501b61588c43015a2b82011c0910045009e01382c9066203ec14c806c804f0cc407d81d9004e0b44080c2d71aee0d2a07dc2ff01e700844a2406d80da05c412d40e992b613044bb40dd824a1282010c0dd01d2008206ec021055e03740f080fa81bb00840798c11004220c42e6847b05e6037207fc50308ed0086010800681ef1734004842e81e70084178800681bb1154265409b97aa174c2cf8c43106101c6098807108a10246048809b12b502b60f083b081370e041c2893e81230e0c1c2892a810f001c1d2407d8aea1faa010c02108aa01f40ec81e1106101f617b8021065216bc17782d30596167c2d182b300fa0efc14f822f042e07942c183c480fb)))) (q (q (ReplayFast.packedGroup 6 0x2a2406c80151752187c319840909ae05340c38a7480a3011c53380511542106c21a815d151a101c288800314da00541b2836f06ea2a6c54e848107b6124c0ab405189be02f2023c00314da005401b8053151a02dc0288aa1086a011c54484df159a2a6c2408a7501ae048c516850f081e0a342e181da808f014c0238a8c80a7000c536801500a6286c05a8061153a0f8c1978065151204e40618071153501960298a1b002a018454e83e3065e181434486010c8a17fc34783f900ca2a840018a6d09be2b345d58a9b092212041b38c970eaa134c1c684310ac206d2030c3f900a601945508a1b00c20c545444061816a000c536813901ea2a6a029c06107e6014c57840618006034454e8a7507b62a8c54e8367000629b4240805b006e01e400a81d501ae125c0338aa100f6325c3aa809f00761e6c03085f507fe18a431882ab152a191435381b3071a06c4269407b890200dc3488645082a0e22033c32115ca0c7a028c3f900ca000c5368037002a07544e680b7030a14445e18199081e02643208a9b16920c7c54e83f300a1014e0018a6d139a07540288417153612041ba843d15ce2b7402983ba80cb286c05a804c80a7135c0018a6d002a137c53a8a89030e0a3a028c43d15ba1294232815f09b9013654f800314da286c018801503aa10d4028805308ca0f64026806680a7000c5368031002a103c20d841714ce2a6c1f4805280a311640018a6d143600c400a8065009b17fc347865d15360c7c5e08a9c8033013400c8aa2809b01ec22c821b019613ec0228d59075500660018a6d006e00bc5488aa5009a2a5c040801900a101ee1fa821a80330064139823d033d01460018a6d006e00bc5488aa5009a2a5c14c829500a209ac0704051802a1b1450d83f51522000c536803705320a540cf8a95012a14ac323865d18dd0136123826505d500be0018a6d006e03f450d820f152e00bc552826502b100be07e8a1b041e2a5c05c800314da00dc017860b010608f41208151152900be21d80fd1436083c54b80b90c320fd403c81d5139a00bc026853300a211940968417072a039c0728a9f14ea169c03d805715ce2a6454e8263031a3682028c43b152e0754058850f04fe0a1454a8a990482066c0d18a8c809b0fd404a402f81fa286c1fa802f03ba0252017c00314da2a2434780fd1436083c54b80b900420fd4028803701020054026840f010a183c31186b10dbe11f40fd852b005d013601081bd087618641fa805100060754086846503a6013460f83ad13120db454f8789153a361c248849315422eac0b940fd800629b401b801500a615ec36240f986de26e425240f5882e2f02061c00314da03642ff86010c662d140a681d5031606245508a99087e09f412b80c281c7000c5368d370c522d1420989fc81ab000c0978a6c81a3026454d40ad802a09e41428a9700722a6204cc36f008a0fd4507404782fe000c53680d914ea011c50d80bb061604e431b8a9b029a01c626b8acc808f064c001814314ea29b406c80150c322a6c5d4861f0c4e36ac1418a9d0922362a01cc0bf032d00d618f8d17175100be088856a803f00d41024003939a007c0018a6703aa011c017800314ce007c0b789cd158500be1ae809280070264544816300e22a340018a1b00722a6c027801f016a143c00a81d5005e02b454e83e3065e18043028b450c8606646c2818315422a6421c827d035a030e54a827b152d02b62788c09040500be01780b5139a103c0428ad30c222a843218d84813301c454680031436007c2878015051619045ab81d7065d01c601c8a9b003e056c5448a75002a061c28b8aa107d618a431a8d9f09ae13645668a9e8007007c01c8a9b00e2143c00a83f50c3204dc53a8103151a06fc320862b00062a741b680d10186038a001c039153629d400a801f0a1e01c41fa8137151a06fc31f8b450c8218ac0c08619020613c424b81190506000c544808502c6103c60483aa81132a941328a9680e302dc54681a30c3100e6040801f0a1e00540ea8039016a02e405b8a1b152e2a340d18517026e083c550844d07e62a8c5488287153a14bc00c81bb047602cc0568776807329d40388491092e2a7400f803909e2143c00a89cd011202143088643037e32e4546408988222a7c22e8adc80e3007c01c80890d2a18440388085153a103c2088bc1153d022600f850f002a2b8c3218283037e0794544407186ce0f6c01c850f002a273418f83b91b0e2a8404f8431153e145c5528a8d037e28ac320863f0c562d142c68283010a2a5c544840f04822e8454a401f802a273403883d901122a6c06a801f081e106c533803900a6286c1f98a9d14ea125c04c80850c1e18ac1418a8902c6052204cc071002a0f6400f840f01aa106c5338089153600e40298a1b07e62a7453a8497013202dc64b8a8d0d2a056c57180e280a70cbc05a8b66803f007c546816902ce014a00fc089153601c406a843501ea03e41fb8ad7003e36c42e184a2803f007c06f807081f3299c05b803907b200541f98a1b065e18045a28415010903d64e6817102de177a06fc0750141035653a807101aa124424b8a9d07e6286c54f80891536007c00a852114ce05940a38ad70141035653a8a9f01122a6c03883d9002a03541f98a9d1b0e1a4434a8b4515c60a0c544815b02c22a345338039016e) (q (ReplayFast.packedGroup 6 0x286c01a8a9f06d2006401883d9001e2a343228b2107121044533815d00a62ea200cc02d143600bc54d83e9003200bc54d8011001e2a340018a6d002a075461184810f52007c20781a31769007e00a8003005e29b454d8481005a00d454f803715420da450d8031001e2a341c486870d1a1a143048129065e007c5444037803200bc54d802d143600440018a6d002a126c0a2848b09020fa43d44019803200bc01c4019800629b40168a1b006200540358035153e00640178a9b06d2000c536802d143600c43008645071614ac04a4019802200dc1e7801d005e2a6c01a8a9f03aa273420784110032299a01bc437002100be008802f0922366a017c02d143600440ea89cd154629d40178a6707da000c53680d7005a286c00a832f0bfe189c08c81a7031e2a6455081ad043900be210804b003100b600883f3086e003c5468003005a366c56880450b8e00bc5a9846b06e21562017ccbd183a2cea016c00314da2a6c2408035153e0da401e801107e6003c546801503aa00b40d18a75176a035c20780f10c4a1a3455183e7071100b6001882914da2a6c240801107e600d454f801503aa01dc64880430f5200745338bdb0822175c68687b70f922d1c2bc802c803f05745334011953a29d424b8011000629b453a80d7006a2a7c54e836b0852016c0078a8d00fe007c314869d168a0cf4200802f15421364544815d14ce00dc04280b9011617bc54b823d035e08946798a94805f29d4008801f0c522d1431a802f008e00ec5444047801e2a340018a6d02ba0c245338a97006e02e4042403b83aa0ffc54a800314da035c0a585e3153100be54e8035153e0dac2148011003e18a434e84010ada2a9200fc035153e2a7453a8011003e0dac21483c1000629b406b801503aa05d40d38aa11532073401d8aa2803f000c53680d7006a2a7c1b58429002a07544e686910d2a1a74571840102ea0a0c0d38aa115122a640e68c6f023a0c5c2f080a2802329d401a8a9f153a007c54d841114ce000c53680d7006a2a7c214800f151a00540ae8a89030e0f6c24b8ba90022187a00fca75081e2a740078a8d03aa007c533802f14360fd40248aa1031e011a024c517116d011e24b800314da00d454f80150f3618c434c81211b0d00be01a8a9f002a036a00fc00f151a27345ee4019976a2e44466400f80322a6c0018a6d0902007c4148049001e144427c8193188e23f200fc035153e01fc00c8a9b001e10ac0c2802f003e286c0018a6d09020da400a83d907e603bc54e402f805e0974007804709262a72023c1d5086e02c2017ca75013a097401a8a9f00322a6c1b4800314da00f4007818500fe005406b8d370bea00bc50d80e314ce011c54b825f152a085c1288150808f06bc1078a9103662a541268236805f2b8c30280d4803329d40018a6d001e011c69b862b0c8200540178097037e143c00c83d9006a2a7c0ea80e314ce10845ac8465053210ec044402f801e29d4023800314da035c01a8a9f0856061403f80150d2606ac05b802e808f124424c8d9b153900660078185002a144400c8199016e02fc017ca67152e0a645ac40198c7e2d1400c8421000629b400781850a22011c50d83f516b2011413380351546085c02c823b018a10dc6378af30076247a00cca67005e000c5368a9100321b6c026404780620762007c193006a2a7c007842d154a01440018a6d008e286c01882050c0a190c04f842703aa02b40584047832600d454f800f08522a7400183f3008e2a6c0018a6d0902064c01a8a9f002a29d40a180d71922018453340518006075c50d80470073012454d400f801e2a940288a991542075402a805700720ffc134405780ae29d202ac0bf009900e60078aa500a22a640c18035153e01fc34d863d002a00e4026c58d152d003e0288a990306064c01a8a9f00fe000c5368271001e2a6c0328a67006e02dc033804d00aa01c2033c00314da019453380b700a22a641388183006a2a7c03f8067143601545a6830b14e9019e1ec8003001e2a6c0c981d5008a050c03b4065801e2a6c55081d5139a019c1ec843916b21084032406780a22a641388183006a2a7c03f800314da019c50d8055006202ec038cb130409019e0078a9b154207544e6843916b210841fa806586662b4c232400f80a22a641388183006a2a7c03f800314da0dfc240801f1436003c02d8a9d009220a41f9872a80c31044516400f801e01261f38aa2801f00d454f807f00a22a640c18271003e286c0018a6d09020dfc550800f016e02fc5338a9715460124343868f04c22a741f9820f06762a4429d848f139d012601a8a9f06d2000c5368481007a0e341c4852f081e0124548400f806a2a7c03f818304e2007c50d8369000629b4240803d002a2d3430a8bfb0c461a2c59b863d0712103c2088a67007e357c11e803917522a5c00780c503962a5200fc05507d202ec589801e80a32a840ea8051039a2a92029c0d91511014655081ad0afa163a026ca1b008f050c30c402f805e2a8a01ac003008e299c026803f006a014454d841d07e203e2028c03500a22a240298aa10316000c53680d9002a2ea430f8633015e053201ac05315422a74026800314da014454480d9002a00d4068404d80a62a840238a6707f2273450d804d01762f745464053808e299c20d85f1153610fc0018a6d00a2) (ReplayFast.packedGroup 6 0x369c01c40238b2a164c2ac8c0d0006009c01485d90b5616a42d68209040226744cd898b022200c409283ab0046264a018c1110052000c0138add132e16ac2d489e718fe264c4c7852f0ade25fa014c029004e17640018031024a020414c8056806316ac14c88308053009c00a802907c627c2014c02707da0052008c027002a000c2d585950b2616b42d7823d005200441078caf040233bc1e98030805308f40018029009601346cd80571326009c00a805987ce266a02bc027000601346cd801500a70fb41f489ec809b012c0138015009a2d64018c03100a61b644ca405387ba0f944c9404d9352269c1f2898280970824109804d0b2616542ae85a900962792026c209004e000c2ca85931486369a014c04d047a014c014805680a30f9c4f04029804e0054014805107ce27aa02bc05313e200a6139802700062edc014823680a7009c00a805307ca0f7c02889ec80a7014c4cd805584262792029c02707c20052028c273004e16b40c88236809b02040138015000617642d585950b2616a42d6804d07560494028805307ca0154104855d0097044402581c080ab263c122898a809b02040138015000617640268055024a0f6c0284055804e16ac2d485ad00460444029c9cb048a2772028c9c9048a276a026c9c7048a2762013c2950971000e14f85ab0b52000c14c80868007000c0fe81b7076500362d585ad03bd000e013800d0b520a5410986c113ca278c0018543014d009e00685a9004e070402689d3052a1b044f885450b1a27d2026c00d0b52009c0e082950d82012e2c689d0804f009c08889cb041a2792013c00d004e0a7c14a81c504362e0416a80b313a6266c2c684bd13ea26fc13780bb026a2f5a013c29f004e0a642d485ab010d011e0278b52807326344ca85451339009e00685991a1d0036104820104ea0a6410382a1001a07fc4c889e5004e0fb422e8014801b16b401483b3078e112c00a8cf10019009e4e289e5016625440e44015994e00e404a8015023e009a01cc0470129009e02e8177008e209200fc01f023d003e261800e803f01341a28033003e00e40548392803f0134013804b003e0d140198b2b05320ccc46c8392803f0ccc00f8341038e015a026c027002a20e402684bf0015013601385790aea32d2025c0270b9a028427f87ac8067012c2c98033009a0ccc561404d8b72171408f804d074900ce02585c5023e00ca026c02d009500ce2dc80328097170c2dc811b147500261e68ab9183a0022023c03d00330c94537859b0a46288400c80470bd20a7411d80c714d1011e19285ab180e01346a585e3097208ec19d825b03d20c1200cc0470b1d001e00c8015000d010e51080b10646163c13b85e6802b16fc01680150086005c51d4043889e110200bcc1700a2010c16c80151aee174402982a10b1e0d3c06682b90096005c0a04053862602c2028c4e7187235745f8805109d211bc6c084e508de13a40b1848880a3014461c802d13f603342c7858b008604c42f480530a6e1494171890e80a700b40288c39026227ec06680431aba305c2d58d57199a02ac02985a70a6604fc2a94053858a0af40a7405180861634023c0d30bce179413b81b8802f357408285250a6a005c29b40438b72305c2e280070b3633744a2400f8992003a009c043008e16c428280131116117407f404380260d1400a804300a6003c261805080a700541a284c900a312e404a4043802a2c0402184c9099a02545e38b031421010e5808015008e16cc02182d912e5010e2bc817b109500f61958d77038500ee01d8245048e275a01dc9c10482270a01ac5db06c22e02019c02d179900ae01987eb0ae215cc01587e8806701f43bd402b9ad21f0a013c5850025005627f85c506260b641d980350b1e005429a853b0b46009c6b2401585b200ec27f82d9002a307c20640278bc6129a009c02b002613ec01340138056173401e84ad0066010c009857708a624a2021c571006700ac01e84ad006606544ac8453124d00f62e68033005600f422e8012807b15c42b9819508a624ba019c02d005700ac04d85cd147615cc22a810e8057009c081802b006630a403480428067132425981a5006612cc26481a500d200f2021c1010ae2014201ec03d096630a201ec56919d100ae0138741105215241d180f308e611c4015803c804f009c02c80550086045c67a839d0b9a15d453c806c808701640298059004e114c01682e90ae612ec4974027804e0b1c22e804280b315c41638043004e114c02c84bb0ac901662b882c70086009c229853880af1714192834106362f9408485e680ab239c10a85cd005a0282021c04309760692029c02d01ed01466688094809b0a444b7404b80420c1a024c313068a02c2023c0b30b9d010e3d980950aea15cc3b68d690f4d00f61bd808e80770e7407d40398666033a01bc8e901d100d61e883471a0500c64cd89f107be27b2017c77b0fea03b441f402d805e00b4623402f9aee017a016c517005a0ed428c85ab005a0d542c7827712d61212016c463064617aa00fc15509d6301c3a98599046a0c74046829c803b32440bc40199ad2073a00ac34508bd0046014801d03d5003e007883712a628d42b98d691249003e2ba89528007004400c800307de2a6a001c01907b2000c536802d143600c400a810b000629b42408015005a))) (q (ReplayFast.packedGroup 5 0x44b54003990e000601c8011008e0844000800f002201d403784910051000600880030bb2176c2d485ad0b5e006c006825b000205e4002884706b2009a002c00f0022176c2d785ad00e6011c1058ab7004a0104001825b0b2616642d480dd039a0ffc1768027170200143b840018006176c006825b0036003c2d485ad000211743b8400d8b52003400d802b001e16ac2d6801d004600bc01889ab0a5e117401b4031802200fc2ec85930b5216b42d78165156e009401a80dd0a360282017c5d90bb607440b289bf025626ea011c9af02ca26f409589b6803b1864008401b809e003e02380110bb2176c00a801b0276003c0e883e107ce26c402589ae801f011c00880230006176c00e825b04aa030400785d900620ffc28d40238422004200ec011008e006c09d801d007e0304049802f08b2008a017c459007500760088047003604ec00785d90bb605f2000c003135626b4123800080370074007c00d008e004400185db0b5216b42d780c9027a084409b80771922006c022825b001e00bc013827f046d003e00185db04b617642d585a903a226ac4d689af000214bc1238854801b011c008800f027a17642ed8053001a1174140801500a20742006c04d008e00440078211027a000c2c985db0b5216b42cb80a1001a127412d8255088a09fc11340538b5e06a2026c0470022003c108813d0192000c2ed83ff04aa145c006400f801e00d4027804d002a014625b806e809b011c00885d90bb6013400e813b0222074200ec0110bb2176c2d685af003901360238011009a04ec520404d801e00d602380110006164c2cc85e304da00d2007c04d001e16b400885930b52165c25080de801f16b40078014809b176428d4047808e013400880750022164c2d485ad0b2e02841f984a2809f01d4008404d93ca005402683e113c5013600a8051009700442d585ad1131011e2d585a90b5a117422c801513ca0eac4f0811101210046001858f0022118419140118022013402384590095004600a8011008d01362c985ad0b5228ec2cb8015008e128c008c3ed0021011e00a804700b2264a023c5ab0b2616a42d685970756116451d80310946011c4c2404b802a16ac2d683ab13dd00ee01889aa8073000c2c740318b5216b451d849100dd00a62d485ad014211740f74027800600ec4d289a1047e268a011c0150b5a003c0e44011886e17642ed801500a6018c0088491009e01bc0e840118b5616b41f78b528007163401480030412081c4c840038046009c0018da70046004401380150b5616a401889d1053207042b388508063015401880290222266a018c0230052009c00185a90382) (q (ReplayFast.packedGroup 3 0x2945e64001805a001c00083a48007001400385d50032000a003c01f1602001c08f802300261b343338021001600240758aeb0fe10026012800b0046005400d8009003e047c17a810307f9001e00e800700360c9c007401d8046002c00e401b804e15d4011800b0052006c4244029804a132400a40278046002c0128015099225d2003c115000e007c5808830804b007c580852700470d4c00f401d8b02231a005c00b00372c0400f400b8a56047c089801b0af2002c2b88455002a12c4422845b0091000e0018bcc803717141a2850509c100465e6800312fe0294642400180020d72007c001158500360008d4c800b) (ReplayFast.packedGroup 2 0x800d0032329c0054001994e000c00380010aea0014004801708aa0f2a003c03d000d000665380008017000c003c571000e0042004c0071289001600383a48007001c000897900060d4c4af803314e211840214003800e000c008857910b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20915 : (runProg 6 (evenMask 217) (s20915,get4 s20915 0) p20915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h69 h75 h78 h79 h84 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20915 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5217,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z997 84),(R Z6738 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1894,Z3352⟩,⟨⟨Z247,(R Z5386 u117 117),Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z7272 u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 Z2151 44),Z3616⟩,⟨⟨(R u78 Z478 78),Z5667,(R u78 Z478 78),(R u78 Z478 78)⟩,(R u84 Z1437 84),(R u127 Z2430 127),Z4230⟩,⟨⟨(R u7 Z710 7),(R Z5864 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1723,(R (R Z2850 u56 56) u63 63),Z4790⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5253,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z6819 u28 28),Z1023,Z1023⟩,(R u104 Z1963 104),Z3413⟩,⟨⟨(R u7 Z316 7),(R Z5460 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z7594 u28 28),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R (R Z2238 u75 75) u108 108),Z3725⟩,⟨⟨Z546,(R Z5703 u117 117),Z546,Z546⟩,(R Z1499 u125 125),(R u121 Z2535 121),Z4430⟩,⟨⟨(R u78 Z796 78),Z6046,(R u78 Z796 78),(R u78 Z796 78)⟩,Z1754,(R u121 Z2961 121),Z4829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5278,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z6867 u116 116),Z1079,Z1079⟩,(R u71 Z2019 71),Z3471⟩,⟨⟨(R u71 Z361 71),(R Z5538 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1296,(R u44 Z2255 44),Z3824⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5743 u117 117),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,(R u127 Z1592 127),Z2620,Z4535⟩,⟨⟨(R u65 Z854 65),Z6354,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1791,(R u127 (R u121 Z3055 121) 127),(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6899 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u120 (R u104 Z2075 104) 120),Z3547⟩,⟨⟨(R u65 Z421 65),Z5615,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1365 u28 28),(R Z2342 u125 125),Z3986⟩,⟨⟨(R u78 Z683 78),Z5796,(R u78 Z683 78),(R u78 Z683 78)⟩,(R Z1656 u128 128),Z2668,Z4686⟩,⟨⟨(R u84 Z905 84),(R Z6538 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u44 Z1826 44),(R u127 Z3256 127),(R Z4885 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5237,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1002 84),(R Z6757 u75 75),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z1921 u69 69) u117 117),Z3359⟩,⟨⟨(R Z271 u14 14),Z5401,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1203 u20 20),(R Z7322 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2185 u108 108),Z3633⟩,⟨⟨(R u78 Z483 78),Z5674,(R u78 Z483 78),(R u78 Z483 78)⟩,Z1447,(R u127 Z2441 127),Z4266⟩,⟨⟨(R u7 Z719 7),Z5970,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1734,(R u127 (R u120 Z2859 120) 127),Z4797⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5259,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z6832,Z1038,Z1038⟩,(R u7 Z1990 7),Z3424⟩,⟨⟨(R u71 Z322 71),(R Z5469 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z7671 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u44 Z2243 44),Z3756⟩,⟨⟨Z551,(R Z5713 u117 117),Z551,Z551⟩,(R u126 Z1539 126),(R u121 Z2548 121),Z4470⟩,⟨⟨(R u78 Z800 78),(R Z6094 u116 116),(R u78 Z800 78),(R u78 Z800 78)⟩,Z1758,(R u126 (R u121 Z2992 121) 126),Z4839⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1092 54),Z6885,(R u54 Z1092 54),(R u54 Z1092 54)⟩,(R u104 Z2057 104),Z3498⟩,⟨⟨(R u71 Z365 71),Z5588,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1328,(R u44 Z2259 44),Z3854⟩,⟨⟨Z599,Z5755,Z599,Z599⟩,Z1606,Z2651,Z4566⟩,⟨⟨Z882,Z6374,Z882,Z882⟩,Z1799,(R u121 Z3059 121),Z4862⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5361,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),(R Z7020 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2089 57),Z3566⟩,⟨⟨(R Z436 u75 75),Z5632,(R Z436 u75 75),(R Z436 u75 75)⟩,(R Z1391 u75 75),(R u126 Z2380 126),Z4006⟩,⟨⟨(R u78 Z691 78),Z5802,(R u78 Z691 78),(R u78 Z691 78)⟩,(R u1 Z1666 1),(R (R Z2689 u20 20) u56 56),(R Z4714 u117 117)⟩,⟨⟨Z909,(R Z6594 u116 116),Z909,Z909⟩,(R u44 Z1833 44),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5241,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),(R Z6783 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1931,Z3376⟩,⟨⟨(R u78 Z293 78),Z5444,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u120 Z1212 120),(R Z7491 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2189,Z3644⟩,⟨⟨Z490,Z5687,Z490,Z490⟩,Z1475,(R u44 Z2461 44),Z4322⟩,⟨⟨(R u7 Z725 7),(R Z5990 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1741,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4804⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5264 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,(R Z6842 u28 28),Z1051,Z1051⟩,(R u7 Z1996 7),Z3430⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z5477 u117 117),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u121 Z1268 121),(R Z7780 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u44 Z2247 44),Z3763⟩,⟨⟨(R u44 Z559 44),(R Z5721 u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,(R u126 (R u78 Z1545 78) 126),(R Z2584 u58 58),Z4486⟩,⟨⟨(R u1 Z814 1),Z6142,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1762,Z3018,Z4844⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z6889,Z1108,Z1108⟩,(R u120 (R u104 Z2064 104) 120),Z3505⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5596,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,Z1339,(R u44 Z2264 44),Z3861⟩,⟨⟨(R u78 Z631 78),Z5769,(R u78 Z631 78),(R u78 Z631 78)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2657,Z4594⟩,⟨⟨(R u84 Z892 84),Z6422,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1814,(R (R (R Z3118 u108 108) u116 116) u128 128),Z4868⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5369 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1149 7),(R Z7181 u75 75),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2117 121),Z3591⟩,⟨⟨(R Z462 u14 14),(R Z5643 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u84 Z1422 84),(R u126 (R u78 Z2390 78) 126),Z4026⟩,⟨⟨(R u78 Z696 78),(R Z5812 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u65 Z1694 65),(R u62 (R u54 Z2777 54) 62),Z4774⟩,⟨⟨(R Z940 u20 20),(R Z6646 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1848,Z3321,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6799,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u104 Z1952 104),Z3386⟩,⟨⟨(R u7 Z306 7),Z5452,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z7588 u28 28),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,Z2207,Z3651⟩,⟨⟨Z515,Z5693,Z515,Z515⟩,Z1490,(R u104 Z2495 104),Z4362⟩,⟨⟨(R Z780 u14 14),Z6018,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1749,(R u121 Z2953 121),Z4816⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5271,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6856,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u104 (R u71 Z2012 71) 104),Z3446⟩,⟨⟨(R u7 Z337 7),(R Z5495 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z7830 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u44 Z2251 44),Z3799⟩,⟨⟨Z584,(R Z5734 u117 117),Z584,Z584⟩,Z1574,(R Z2611 u118 118),Z4506⟩,⟨⟨(R u65 Z843 65),(R Z6206 u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1787,(R u127 (R u121 Z3045 121) 127),Z4850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5305,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),Z6893,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u120 (R u104 Z2070 104) 120),Z3521⟩,⟨⟨(R u1 Z392 1),Z5608,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1358,Z2310,Z3868⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5775 u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z1638,(R Z2661 u116 116),Z4650⟩,⟨⟨(R u84 Z901 84),Z6462,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1818,(R u126 Z3205 126),(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5378 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z7231 u75 75),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2125 121),Z3611⟩,⟨⟨Z470,Z5661,Z470,Z470⟩,Z1432,Z2401,Z4206⟩,⟨⟨(R u78 Z702 78),(R Z5848 u117 117),(R u78 Z702 78),(R u78 Z702 78)⟩,(R u65 Z1701 65),(R u62 (R u54 Z2790 54) 62),(R Z4780 u117 117)⟩,⟨⟨(R u84 Z948 84),(R Z6721 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1871,Z3327,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5229,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z998 84),Z6741,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1897,Z3353⟩,⟨⟨(R Z268 u14 14),Z5388,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1174 71),(R Z7275 u75 75),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2171,Z3619⟩,⟨⟨(R u78 Z479 78),(R Z5668 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,(R u84 Z1438 84),(R u127 Z2433 127),Z4235⟩,⟨⟨(R u7 Z713 7),Z5954,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1724,(R u127 (R u120 Z2856 120) 127),Z4792⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5254 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z6822,Z1027,Z1027⟩,(R u104 Z1965 104),Z3415⟩,⟨⟨(R u7 Z317 7),Z5464,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),(R (R Z7595 u28 28) u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R Z2239 u75 75) u108 108),Z3727⟩,⟨⟨Z547,Z5708,Z547,Z547⟩,(R u126 Z1533 126),(R u121 Z2541 121),Z4434⟩,⟨⟨(R u78 Z797 78),Z6054,(R u78 Z797 78),(R u78 Z797 78)⟩,Z1755,(R u121 Z2962 121),Z4831⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5279,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 Z1080 54),Z6868,(R u54 Z1080 54),(R u54 Z1080 54)⟩,(R u71 Z2021 71),Z3472⟩,⟨⟨(R u71 Z362 71),Z5553,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u44 Z2256 44),Z3825⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z5745,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,(R u127 Z1594 127),Z2623,Z4546⟩,⟨⟨(R u65 Z856 65),Z6358,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1793,(R u127 (R u121 Z3056 121) 127),Z4857⟩⟩,⟨⟨⟨Z141,Z5354,Z141,Z141⟩,⟨(R u7 Z1137 7),Z6900,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u120 (R u104 Z2076 104) 120),Z3548⟩,⟨⟨(R u65 Z422 65),Z5619,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1372,(R Z2344 u125 125),Z3994⟩,⟨⟨(R u78 Z684 78),Z5797,(R u78 Z684 78),(R u78 Z684 78)⟩,(R Z1658 u128 128),Z2669,(R Z4694 u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z6542 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u44 Z1827 44),(R u127 Z3257 127),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5238,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1004 84),(R (R Z6762 u75 75) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z1922 u69 69) u117 117),Z3372⟩,⟨⟨(R Z272 u14 14),(R Z5404 u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z7381 u116 116),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R Z2186 u108 108),Z3635⟩,⟨⟨(R u78 Z484 78),Z5675,(R u78 Z484 78),(R u78 Z484 78)⟩,Z1461,(R u127 Z2444 127),Z4274⟩,⟨⟨(R u7 Z720 7),Z5974,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1735,(R u127 (R u120 Z2860 120) 127),Z4801⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5261,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1044,(R Z6837 u116 116),Z1044,Z1044⟩,(R u7 Z1992 7),Z3425⟩,⟨⟨(R u71 Z328 71),Z5471,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1244 57),(R Z7716 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u44 Z2244 44),Z3757⟩,⟨⟨(R u44 Z553 44),Z5715,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u126 Z1541 126),Z2560,Z4473⟩,⟨⟨Z803,Z6114,Z803,Z803⟩,Z1759,(R u126 (R u121 Z2996 121) 126),Z4840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5293,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z6886,Z1103,Z1103⟩,(R u120 (R u104 Z2059 104) 120),Z3500⟩,⟨⟨(R u71 Z366 71),Z5589,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1336,(R u44 Z2260 44),Z3858⟩,⟨⟨(R Z620 u14 14),(R Z5757 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1614,Z2652,Z4570⟩,⟨⟨(R Z885 u20 20),(R Z6394 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1805,(R u121 Z3060 121),Z4863⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5363,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z7043 u28 28) u75 75),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2097 57),Z3569⟩,⟨⟨Z440,(R Z5634 u117 117),Z440,Z440⟩,(R Z1392 u75 75),(R u126 (R u78 Z2384 78) 126),Z4010⟩,⟨⟨(R u78 Z692 78),(R Z5803 u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u1 Z1672 1),(R (R Z2692 u20 20) u56 56),Z4771⟩,⟨⟨Z915,Z6602,Z915,Z915⟩,Z1834,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5242,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1013 84),Z6786,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u54 Z1934 54),Z3382⟩,⟨⟨(R Z296 u69 69),Z5445,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1213 84),(R Z7550 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u44 Z2194 44),Z3645⟩,⟨⟨Z499,Z5688,Z499,Z499⟩,Z1476,(R (R (R Z2478 u40 40) u46 46) u64 64),Z4330⟩,⟨⟨Z758,Z5998,Z758,Z758⟩,Z1743,(R u121 Z2949 121),Z4806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5266,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R Z6845 u28 28),Z1054,Z1054⟩,(R u7 Z1997 7),Z3441⟩,⟨⟨Z334,Z5488,Z334,Z334⟩,⟨(R u121 Z1270 121),Z7800,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u44 Z2248 44),Z3776⟩,⟨⟨(R u44 Z561 44),Z5723,(R u44 Z561 44),(R u44 Z561 44)⟩,(R u126 (R u78 Z1546 78) 126),Z2596,Z4490⟩,⟨⟨(R u1 Z817 1),(R Z6162 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1763,(R u57 Z3020 57),(R Z4845 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5299 u117 117),Z88,Z88⟩,⟨Z1114,Z6890,Z1114,Z1114⟩,(R u104 Z2067 104),Z3506⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5598,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1340,(R u44 Z2266 44),Z3862⟩,⟨⟨(R u78 Z632 78),(R Z5770 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,Z1633,Z2658,Z4598⟩,⟨⟨(R u84 Z894 84),(R Z6442 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1815,(R (R Z3119 u116 116) u128 128),Z4869⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5373,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1158 71),(R (R Z7192 u28 28) u75 75),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2119 121),Z3593⟩,⟨⟨Z464,Z5654,Z464,Z464⟩,Z1423,(R u126 Z2391 126),Z4030⟩,⟨⟨(R u78 Z699 78),Z5838,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u65 Z1695 65),(R u62 (R u54 Z2780 54) 62),Z4775⟩,⟨⟨(R Z941 u20 20),Z6650,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u104 Z1851 104),Z3322,(R Z5204 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5249,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6808 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u104 Z1954 104),Z3388⟩,⟨⟨(R u7 Z308 7),Z5454,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1223 120),(R Z7589 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2226,Z3661⟩,⟨⟨Z517,(R Z5694 u117 117),Z517,Z517⟩,(R Z1495 u125 125),(R (R Z2503 u108 108) u128 128),Z4382⟩,⟨⟨(R Z782 u14 14),(R Z6022 u116 116),(R Z782 u14 14),(R Z782 u14 14)⟩,Z1750,(R u121 Z2955 121),Z4819⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5272,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6860,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u104 (R u71 Z2013 71) 104),Z3447⟩,⟨⟨(R u7 Z339 7),Z5523,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z7832 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 Z2252 44),Z3800⟩,⟨⟨Z586,Z5738,Z586,Z586⟩,(R Z1578 u63 63),(R (R Z2612 u116 116) u118 118),Z4514⟩,⟨⟨(R u65 Z845 65),(R (R Z6226 u75 75) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1788,(R u121 Z3046 121),Z4852⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5308 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u118 118),Z6894,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u120 (R u104 Z2072 104) 120),Z3524⟩,⟨⟨(R u1 Z398 1),Z5610,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1361,Z2330,Z3875⟩,⟨⟨(R u78 Z679 78),Z5777,(R u78 Z679 78),(R u78 Z679 78)⟩,Z1640,(R Z2662 u116 116),(R Z4658 u117 117)⟩,⟨⟨(R u84 Z902 84),Z6466,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u44 Z1820 44),(R u126 Z3206 126),Z4874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5380,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2128 121),Z3613⟩,⟨⟨(R u78 Z472 78),Z5663,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1433,Z2412,Z4210⟩,⟨⟨(R u78 Z703 78),(R Z5853 u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,(R u65 Z1703 65),(R u62 (R u54 Z2792 54) 62),Z4782⟩,⟨⟨(R u84 Z950 84),Z6723,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1879,Z3333,Z5212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5231 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R Z6746 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1919 u69 69),Z3355⟩,⟨⟨(R Z269 u14 14),Z5397,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1175 71),(R (R Z7276 u75 75) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2180,Z3620⟩,⟨⟨Z481,Z5670,Z481,Z481⟩,(R u84 Z1440 84),(R u127 Z2435 127),(R Z4239 u117 117)⟩,⟨⟨(R u7 Z714 7),Z5958,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1726,(R u120 Z2857 120),Z4793⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5256,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z6827 u116 116),Z1030,Z1030⟩,(R Z1975 u118 118),Z3420⟩,⟨⟨(R u71 Z319 71),Z5466,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z7596 u28 28),Z1235,Z1235⟩,(R (R Z2240 u75 75) u108 108),Z3729⟩,⟨⟨Z548,Z5710,Z548,Z548⟩,(R u126 Z1535 126),(R u121 Z2542 121),Z4446⟩,⟨⟨(R u78 Z798 78),Z6058,(R u78 Z798 78),(R u78 Z798 78)⟩,Z1756,(R u121 Z2963 121),Z4836⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5281 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z6883 u116 116),Z1082,Z1082⟩,(R u71 Z2022 71),Z3489⟩,⟨⟨(R u71 Z363 71),(R Z5568 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u44 Z2257 44),Z3830⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5748 u117 117),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,(R u127 Z1597 127),Z2632,Z4554⟩,⟨⟨Z864,(R Z6362 u28 28),Z864,Z864⟩,Z1794,(R u127 (R u121 Z3057 121) 127),Z4859⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5356,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R Z6910 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u104 Z2078 104),Z3550⟩,⟨⟨(R u65 Z430 65),(R Z5621 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1388 u75 75),(R Z2346 u125 125),Z3998⟩,⟨⟨(R u78 Z689 78),(R Z5798 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,Z1659,Z2674,(R Z4695 u117 117)⟩,⟨⟨Z907,(R (R Z6562 u28 28) u116 116),Z907,Z907⟩,Z1828,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5239,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1007 84),(R Z6769 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z1923 u69 69) u117 117),Z3373⟩,⟨⟨(R u78 Z287 78),(R Z5413 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1206 u56 56),(R Z7413 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2187,Z3641⟩,⟨⟨(R u78 Z485 78),(R Z5676 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,(R (R Z1469 u30 30) u61 61),(R Z2449 u79 79),Z4278⟩,⟨⟨(R u7 Z722 7),Z5978,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1736,(R u120 (R u104 Z2914 104) 120),Z4802⟩⟩,⟨⟨⟨Z35,Z5262,Z35,Z35⟩,⟨Z1046,(R Z6840 u28 28),Z1046,Z1046⟩,(R u7 Z1993 7),Z3427⟩,⟨⟨(R u71 Z329 71),Z5474,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z7752 u28 28) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u44 Z2245 44),Z3759⟩,⟨⟨(R u44 Z555 44),Z5718,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u126 (R u78 Z1542 78) 126),(R u54 Z2572 54),Z4474⟩,⟨⟨(R Z809 u79 79),Z6126,(R Z809 u79 79),(R Z809 u79 79)⟩,Z1760,(R u126 (R u121 Z2997 121) 126),Z4842⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5294 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6887,Z1105,Z1105⟩,(R u104 Z2061 104),Z3501⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5591,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1337,(R u44 Z2261 44),Z3859⟩,⟨⟨(R Z621 u14 14),Z5759,(R Z621 u14 14),(R Z621 u14 14)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2655,(R Z4574 u117 117)⟩,⟨⟨(R Z887 u20 20),(R Z6410 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1808,Z3071,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5364,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),(R Z7097 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2112 121),Z3572⟩,⟨⟨Z456,Z5636,Z456,Z456⟩,(R Z1393 u75 75),(R u126 Z2386 126),Z4014⟩,⟨⟨(R u78 Z693 78),Z5805,(R u78 Z693 78),(R u78 Z693 78)⟩,(R u65 Z1689 65),(R u54 Z2722 54),Z4772⟩,⟨⟨Z928,(R Z6622 u116 116),Z928,Z928⟩,(R u44 Z1838 44),Z3318,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5243 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),(R Z6791 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u54 Z1943 54),Z3384⟩,⟨⟨(R u7 Z304 7),Z5448,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z7568 u28 28),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,(R u44 Z2196 44),Z3647⟩,⟨⟨Z503,(R Z5689 u117 117),Z503,Z503⟩,Z1484,(R u104 Z2482 104),Z4334⟩,⟨⟨Z777,Z6002,Z777,Z777⟩,Z1744,(R u121 Z2951 121),Z4807⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5268,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u69 69),(R (R Z6846 u28 28) u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u104 (R u71 Z2007 71) 104),Z3443⟩,⟨⟨(R u7 Z335 7),(R Z5490 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z7801 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u44 Z2249 44),Z3789⟩,⟨⟨(R u44 Z564 44),Z5732,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1553,(R (R Z2607 u116 116) u118 118),Z4494⟩,⟨⟨(R u1 Z823 1),(R (R Z6194 u28 28) u75 75),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1764,(R u57 Z3022 57),Z4847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u118 118),(R Z6891 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u120 (R u104 Z2068 104) 120),Z3517⟩,⟨⟨Z387,Z5601,Z387,Z387⟩,Z1341,(R u44 Z2267 44),Z3864⟩,⟨⟨(R u78 Z635 78),Z5772,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1635,Z2659,Z4602⟩,⟨⟨Z895,Z6446,Z895,Z895⟩,Z1816,(R (R Z3120 u108 108) u128 128),Z4870⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5375,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1161 71),(R (R Z7217 u28 28) u75 75),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2121 121),Z3609⟩,⟨⟨(R u78 Z467 78),Z5657,(R u78 Z467 78),(R u78 Z467 78)⟩,(R u84 Z1428 84),(R u126 (R u78 Z2393 78) 126),Z4042⟩,⟨⟨(R u78 Z700 78),(R Z5839 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,(R u65 Z1698 65),(R u62 (R u54 Z2781 54) 62),Z4777⟩,⟨⟨(R Z942 u20 20),(R Z6710 u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u104 Z1857 104),Z3323,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5251,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6811,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z1957,Z3390⟩,⟨⟨(R u7 Z312 7),Z5457,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1224 120),(R Z7590 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2236 u108 108),Z3663⟩,⟨⟨Z518,Z5696,Z518,Z518⟩,(R Z1496 u125 125),(R u57 Z2509 57),Z4422⟩,⟨⟨Z783,Z6026,Z783,Z783⟩,Z1752,(R u121 Z2956 121),Z4826⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5273 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z6861 u116 116),Z1076,Z1076⟩,(R u71 Z2016 71),Z3469⟩,⟨⟨(R u7 Z340 7),Z5532,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1279 121),(R u44 Z2253 44),Z3821⟩,⟨⟨Z589,(R Z5739 u117 117),Z589,Z589⟩,(R Z1579 u63 63),Z2613,Z4518⟩,⟨⟨(R u65 Z847 65),Z6318,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1789,(R u121 Z3047 121),Z4853⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5327,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z6895,Z1129,Z1129⟩,(R u120 (R u104 Z2073 104) 120),Z3545⟩,⟨⟨(R u1 Z402 1),Z5611,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1363 u28 28),Z2334,Z3881⟩,⟨⟨(R u78 Z680 78),(R Z5779 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,Z1649,(R Z2663 u116 116),Z4666⟩,⟨⟨(R u84 Z903 84),(R Z6486 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1821,(R u126 Z3209 126),Z4883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5383,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z7258 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2136,Z3614⟩,⟨⟨(R u78 Z473 78),Z5665,(R u78 Z473 78),(R u78 Z473 78)⟩,(R u84 Z1434 84),(R Z2427 u63 63),Z4214⟩,⟨⟨(R u78 Z704 78),Z5855,(R u78 Z704 78),(R u78 Z704 78)⟩,(R u65 Z1704 65),Z2825,Z4787⟩,⟨⟨(R u84 Z952 84),Z6724,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1885,Z3341,Z5213⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5235,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),(R (R Z6754 u28 28) u75 75),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z1920 u69 69) u117 117),Z3357⟩,⟨⟨Z270,(R Z5399 u117 117),Z270,Z270⟩,⟨Z1182,(R Z7277 u75 75),Z1182,Z1182⟩,(R Z2183 u108 108),Z3632⟩,⟨⟨Z482,Z5673,Z482,Z482⟩,Z1443,(R u127 Z2439 127),Z4246⟩,⟨⟨(R u7 Z716 7),(R Z5962 u75 75),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1729,(R u120 Z2858 120),(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5258,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z6829 u28 28),Z1032,Z1032⟩,Z1977,Z3422⟩,⟨⟨(R u71 Z321 71),Z5467,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R Z7616 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2241 u75 75),Z3732⟩,⟨⟨(R u44 Z550 44),Z5711,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u126 (R u78 Z1536 78) 126),(R u121 Z2547 121),Z4462⟩,⟨⟨(R u78 Z799 78),Z6074,(R u78 Z799 78),(R u78 Z799 78)⟩,Z1757,(R (R u121 Z2964 121) u125 125),Z4838⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5283,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z6884 u75 75),Z1088,Z1088⟩,(R u71 Z2023 71),Z3491⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5573 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u44 Z2258 44),Z3833⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z5754,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,(R Z1600 u79 79),Z2635,Z4562⟩,⟨⟨Z873,Z6370,Z873,Z873⟩,Z1796,(R u121 Z3058 121),Z4861⟩⟩,⟨⟨⟨Z163,(R Z5359 u117 117),Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z6961 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2083,Z3564⟩,⟨⟨(R u65 Z431 65),Z5623,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1390 u75 75),(R u126 Z2377 126),Z4002⟩,⟨⟨(R u78 Z690 78),Z5800,(R u78 Z690 78),(R u78 Z690 78)⟩,(R u1 Z1663 1),Z2680,Z4702⟩,⟨⟨Z908,Z6570,Z908,Z908⟩,(R u44 Z1832 44),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5240,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),Z6772,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1924,Z3375⟩,⟨⟨(R u78 Z290 78),Z5443,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z7472 u116 116),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R Z2188 u108 108),Z3642⟩,⟨⟨Z486,Z5678,Z486,Z486⟩,(R (R Z1470 u30 30) u61 61),Z2454,Z4314⟩,⟨⟨(R u7 Z723 7),Z5982,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1740,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z4803⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5263,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z6841 u28 28),Z1049,Z1049⟩,(R u7 Z1995 7),Z3428⟩,⟨⟨(R u71 Z332 71),Z5475,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R Z7753 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u44 Z2246 44),Z3762⟩,⟨⟨Z557,Z5719,Z557,Z557⟩,(R u126 Z1544 126),Z2576,Z4478⟩,⟨⟨Z811,Z6138,Z811,Z811⟩,Z1761,(R u126 (R u121 Z2998 121) 126),Z4843⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5296,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z6888,Z1107,Z1107⟩,(R u120 (R u104 Z2062 104) 120),Z3503⟩,⟨⟨(R u71 Z368 71),Z5592,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1338,(R u44 Z2262 44),Z3860⟩,⟨⟨Z625,Z5768,Z625,Z625⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2656,Z4582⟩,⟨⟨(R u84 Z891 84),Z6418,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1813,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4866⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5366,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1148 7),(R Z7156 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2115 121),Z3589⟩,⟨⟨Z460,(R Z5639 u117 117),Z460,Z460⟩,Z1421,(R u126 Z2388 126),Z4022⟩,⟨⟨(R u78 Z695 78),Z5809,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u65 Z1692 65),Z2735,Z4773⟩,⟨⟨(R Z938 u20 20),Z6642,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u104 Z1845 104),Z3319,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5247,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6796 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u104 Z1951 104),Z3385⟩,⟨⟨(R u7 Z305 7),(R Z5450 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),(R Z7578 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u44 Z2198 44),Z3649⟩,⟨⟨Z514,Z5691,Z514,Z514⟩,Z1487,(R u104 Z2489 104),Z4350⟩,⟨⟨(R Z779 u14 14),Z6006,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1746,(R u121 Z2952 121),(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5270,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6849,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u104 (R u71 Z2010 71) 104),Z3445⟩,⟨⟨(R u7 Z336 7),Z5492,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z7821 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u44 Z2250 44),Z3795⟩,⟨⟨Z583,Z5733,Z583,Z583⟩,Z1554,(R (R Z2608 u116 116) u118 118),(R Z4498 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z6202 u75 75),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1773,(R u57 Z3033 57),Z4849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5303 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),Z6892,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u104 Z2069 104),Z3519⟩,⟨⟨(R u1 Z389 1),(R Z5604 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1355,Z2295,Z3866⟩,⟨⟨Z644,Z5774,Z644,Z644⟩,Z1637,(R Z2660 u116 116),Z4614⟩,⟨⟨Z897,Z6450,Z897,Z897⟩,Z1817,(R (R Z3121 u108 108) u116 116),Z4871⟩⟩,⟨⟨⟨Z189,Z5376,Z189,Z189⟩,⟨(R u71 Z1163 71),(R Z7220 u75 75),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2123 121),Z3610⟩,⟨⟨Z469,(R Z5659 u117 117),Z469,Z469⟩,(R u84 Z1431 84),(R u126 (R u78 Z2394 78) 126),Z4202⟩,⟨⟨(R u78 Z701 78),Z5841,(R u78 Z701 78),(R u78 Z701 78)⟩,(R u65 Z1700 65),(R u62 (R u54 Z2789 54) 62),Z4778⟩,⟨⟨Z943,Z6713,Z943,Z943⟩,(R (R Z1868 u108 108) u116 116),Z3326,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5252,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6816 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u104 Z1961 104),Z3412⟩,⟨⟨(R u7 Z315 7),Z5458,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z7591 u28 28),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R (R Z2237 u75 75) u108 108),Z3670⟩,⟨⟨Z519,(R Z5698 u117 117),Z519,Z519⟩,(R Z1498 u125 125),(R u57 Z2518 57),Z4426⟩,⟨⟨(R u78 Z795 78),Z6030,(R u78 Z795 78),(R u78 Z795 78)⟩,Z1753,(R u121 Z2957 121),Z4828⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5275,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z6866,Z1077,Z1077⟩,(R u71 Z2018 71),Z3470⟩,⟨⟨(R u7 Z342 7),Z5535,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1280 121),(R u44 Z2254 44),Z3823⟩,⟨⟨(R Z593 u75 75),Z5741,(R Z593 u75 75),(R Z593 u75 75)⟩,(R u127 Z1588 127),Z2619,Z4526⟩,⟨⟨(R u65 Z849 65),(R Z6342 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1790,(R u121 Z3048 121),Z4854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z6898,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 Z2074 104),Z3546⟩,⟨⟨(R u65 Z418 65),(R Z5613 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1364 u28 28),Z2336,Z3982⟩,⟨⟨(R u78 Z681 78),(R Z5784 u117 117),(R u78 Z681 78),(R u78 Z681 78)⟩,(R Z1654 u128 128),(R Z2664 u116 116),Z4675⟩,⟨⟨(R u84 Z904 84),(R Z6526 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1822,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5384,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z7265 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 Z2140 44),Z3615⟩,⟨⟨Z476,Z5666,Z476,Z476⟩,(R u84 Z1435 84),Z2428,Z4226⟩,⟨⟨(R u7 Z707 7),(R Z5858 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1712,(R Z2848 u56 56),Z4789⟩,⟨⟨Z969,(R Z6729 u116 116),Z969,Z969⟩,Z1893,Z3351,Z5214⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20915 ok20915)
