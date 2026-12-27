import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s24243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855247886883911794712) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 1116992771199942710) (lf 15637717129) (lf 15637717129)) (node (lf 14966939803) (lf 114360618450986) (lf 14966939803) (lf 14966939803)) (lf 3162439)) (node (node (lf 1302667) (lf 810733701276532764) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 1080981565829988424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1630363545428901930) (lf 3219847)) (node (node (lf 7896026205551489900678) (lf 7084369473998944649260) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864795044384964764) (lf 130851011411976) (lf 864795044384964764) (lf 864795044384964764)) (lf 991351) (lf 1116987273641295883)) (node (node (lf 53330676293657) (lf 7896071253637961613364) (lf 53330676293657) (lf 53330676293657)) (node (lf 1712331) (lf 87970996813846) (lf 1712331) (lf 1712331)) (lf 3293453) (lf 126452897726536))) (node (node (node (lf 89070240874630) (lf 83569997725720) (lf 89070240874630) (lf 89070240874630)) (node (lf 95668988559498) (lf 117654187327546) (lf 95668988559498) (lf 95668988559498)) (node (lf 53332689952801) (lf 114361960628286) (lf 53332689952801) (lf 53332689952801)) (lf 3211601)) (node (node (lf 3288473609) (lf 85766739279900) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 1117024657037197384) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 61030076833839) (lf 819738704125280280)) (node (node (lf 87421711769747) (lf 1116987273641410604) (lf 87421711769747) (lf 87421711769747)) (node (lf 105565935550638) (lf 87970325725196) (lf 105565935550638) (lf 105565935550638)) (lf 1117028512710705334) (lf 98963160465419)) (node (node (lf 864779649611399312) (lf 8855401024664405458996) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 7449731147) (lf 130851950936086) (lf 7449731147) (lf 7449731147)) (lf 3326231) (lf 7114326027))) (node (node (node (lf 1122313) (lf 1116976278525247512) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 1117024657037197370) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 23891583012) (lf 130856782774366) (lf 23891583012) (lf 23891583012)) (lf 3506533)) (node (node (lf 1543675923) (lf 85768350007324) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 1080990361923141728) (lf 169328347742228) (lf 169328347742228)) (lf 202317723713584) (lf 819740903416971292)) (node (node (lf 103914654638221) (lf 8486466138791496826924) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557105825) (lf 15570403340) (lf 106115557105825) (lf 106115557105825)) (lf 210014640521278) (lf 4832313351)) (node (node (lf 8338730055520019054755) (lf 9150666023434607001652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843434569) (lf 7453340374375221149722) (lf 62127843434569) (lf 62127843434569)) (lf 3326247) (lf 1117024658312331376))) (node (node (node (lf 1663115) (lf 9150666008041444212760) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 105560230592576) (lf 11879702699) (lf 11879702699)) (lf 135805726941351) (lf 3457393)) (node (node (lf 1237015) (lf 85769021325340) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 82472499068936) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9445818464107210014896) (lf 1116978478823964700)) (node (node (lf 6375858207) (lf 1116987273641803820) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 855771894291628052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3326211) (lf 105562176749632)) (node (node (lf 10847144912193109417990) (lf 100062001168438) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12618104422856248672326) (lf 104464611000356) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359031) (lf 774702702684110872)))) (node (node (node (node (lf 548869) (lf 819738699897421848) (lf 548869) (lf 548869)) (node (lf 1044931881714614408) (lf 105559559241786) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1654938) (lf 7453340383171314171946) (lf 1654938) (lf 1654938)) (lf 3293511)) (node (node (lf 1433735) (lf 8855247889082935050268) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 7114326088) (lf 12953460911) (lf 12953460911)) (lf 16175177901) (lf 3408255)) (node (node (lf 13745439023113) (lf 819749696892747820) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244511) (lf 765688905285664780) (lf 35738356244511) (lf 35738356244511)) (lf 974951) (lf 864790088797028363)) (node (node (lf 87046201075363972919787536) (lf 9150449850652492824628) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1941713) (lf 8191075027137100775446) (lf 1941713) (lf 1941713)) (lf 3244303) (lf 136348502523976))) (node (node (node (lf 1409392645) (lf 7896071238244798824472) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 6711672890) (lf 24741897609229) (lf 24741897609229)) (node (lf 6913040483) (lf 111063962566726) (lf 6913040483) (lf 6913040483)) (lf 3408215)) (node (node (lf 5436219409) (lf 85769020981276) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 1035945568885309526) (lf 3557187603) (lf 3557187603)) (lf 7449927727) (lf 83571943997464)) (node (node (lf 711654513434574986) (lf 864785693166534700) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015575691422) (lf 91268860657676) (lf 105015575691422) (lf 105015575691422)) (lf 25233924214) (lf 1116991672963498036)) (node (node (lf 6644080675) (lf 98963160825908) (lf 6644080675) (lf 6644080675)) (node (lf 14027448523) (lf 6272613645666841002010) (lf 14027448523) (lf 14027448523)) (lf 3244315) (lf 126450683117579))) (node (node (node (lf 9740205138888510980100) (lf 83569595383832) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 1035933474257174592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13208400242012121219142) (lf 8191291226307494019142) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615)) (node (node (lf 1812127763) (lf 1116978477548503068) (lf 1812127763) (lf 1812127763)) (node (lf 12148162724) (lf 1117024657037197408) (lf 12148162724) (lf 12148162724)) (lf 132507192074449) (lf 85770967253020)) (node (node (lf 103364630364300) (lf 94564711661612) (lf 103364630364300) (lf 103364630364300)) (node (lf 1153027620231151776) (lf 8781505939988143390732) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 17249018049) (lf 117653516009483)) (node (node (lf 29140078338053) (lf 100062269489206) (lf 29140078338053) (lf 29140078338053)) (node (lf 12396644407632502259728) (lf 104464342564896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3309867) (lf 702645108646051864))) (node (node (node (lf 9887652990688889487364) (lf 774704902646890524) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 105560230625344) (lf 11745452199) (lf 11745452199)) (lf 9076870068535266394278) (lf 3424627)) (node (node (lf 84022336846697872777953286) (lf 9150620974244193681436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 90169080578056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9445818463007429755056) (lf 864785690750451723)) (node (node (lf 14966595743) (lf 819754094670823476) (lf 14966595743) (lf 14966595743)) (node (lf 117661570228358) (lf 11408850964) (lf 117661570228358) (lf 117661570228358)) (lf 3547567) (lf 105562445267008)) (node (node (lf 15503581351) (lf 1116992771199664182) (lf 15503581351) (lf 15503581351)) (node (lf 16577716439) (lf 96768163708966) (lf 16577716439) (lf 16577716439)) (lf 3359035) (lf 8486276976612030644248)))) (node (node (node (node (lf 548883) (lf 8486322012608304431128) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1116998268757737530) (lf 1400875) (lf 1400875)) (node (lf 6510338135) (lf 111062486171696) (lf 6510338135) (lf 6510338135)) (lf 3490121)) (node (node (lf 1695919) (lf 819740898920677404) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 7114358856) (lf 11879686289) (lf 11879686289)) (lf 7584211051) (lf 3539327)) (node (node (lf 88520954929289) (lf 9150404810258172526636) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576148527) (lf 82472767504396) (lf 34638576148527) (lf 34638576148527)) (lf 7986798647) (lf 98962489376779)) (node (node (lf 88521223381137) (lf 1035926877187407924) (lf 88521223381137) (lf 88521223381137)) (node (lf 129756332376204) (lf 93468555034646) (lf 129756332376204) (lf 129756332376204)) (lf 3178773) (lf 1035945568885194763))) (node (node (node (lf 73735) (lf 864774698452910104) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 136347495694394) (lf 97318390292645) (lf 97318390292645)) (node (lf 6913024067) (lf 130855172161606) (lf 6913024067) (lf 6913024067)) (lf 3318163)) (node (node (lf 14026940557) (lf 7896071240443822080028) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1035945569153761366) (lf 12148170915) (lf 12148170915)) (lf 131957436235982) (lf 1035911486239457304)) (node (node (lf 2214830107) (lf 963864884029227052) (lf 2214830107) (lf 2214830107)) (node (lf 175926223028256) (lf 93467883945996) (lf 175926223028256) (lf 175926223028256)) (lf 140754200477928) (lf 963870384875814966)) (node (node (lf 11476967587) (lf 98963160858676) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 91269800181786) (lf 13893198023) (lf 13893198023)) (lf 3244321) (lf 136347495727115))) (node (node (node (lf 1138699) (lf 1116976278525444120) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 963875879816708160) (lf 4228259887) (lf 4228259887)) (lf 131407277777123) (lf 3441003)) (node (node (lf 12013756563) (lf 963856089278496796) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 131948912394340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 132507057856721) (lf 85771235917852)) (node (node (lf 2214846487) (lf 1116987273641721900) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 8781650055176219508748) (lf 6644359235) (lf 6644359235)) (lf 3187075) (lf 126450682773515)) (node (node (lf 11611185315) (lf 864791188845625398) (lf 11611185315) (lf 11611185315)) (node (lf 16174948497) (lf 122056528871456) (lf 16174948497) (lf 16174948497)) (lf 3178801) (lf 702645111196188696))) (node (node (node (lf 253969) (lf 8486276978811053899804) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 9150620994035402981440) (lf 16040452263) (lf 16040452263)) (lf 136905372803303) (lf 3375481)) (node (node (lf 100615582834835) (lf 810742494819418156) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814563866) (lf 93467615510536) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 811059) (lf 963864884028997639)) (node (node (lf 12819095703) (lf 9150404814656219037748) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 13556596756) (lf 44535120453641) (lf 44535120453641)) (lf 3227913) (lf 117656804573256)) (node (node (lf 11879637157) (lf 9150548930943806783542) (lf 11879637157) (lf 11879637157)) (node (lf 16577650839) (lf 114360350015526) (lf 16577650839) (lf 16577650839)) (lf 3522875) (lf 810731499703140376)))) (node (node (node (node (lf 1335431) (lf 963853888912834584) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 126450682888250) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967038111) (lf 130853695766576) (lf 14967038111) (lf 14967038111)) (lf 3260747)) (node (node (lf 2214731789) (lf 819740901202378780) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 1080990361923141704) (lf 12953460881) (lf 12953460881)) (lf 7584211023) (lf 117656804573195)) (node (node (lf 87971199107208) (lf 94564442914860) (lf 87971199107208) (lf 87971199107208)) (node (lf 4228309039) (lf 84671790792716) (lf 4228309039) (lf 4228309039)) (lf 16712130743) (lf 98965375451188)) (node (node (lf 725166411895472272) (lf 963869282746941492) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6376005711) (lf 111060741341206) (lf 6376005711) (lf 6376005711)) (lf 3162391) (lf 1080981565829988363))) (node (node (node (lf 1122439) (lf 83569595187224) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 136347495727162) (lf 97318390243469) (lf 97318390243469)) (node (lf 15436898466) (lf 122059750096976) (lf 15436898466) (lf 15436898466)) (lf 3375461)) (node (node (lf 11879587985) (lf 864776897476165660) (lf 11879587985) (lf 11879587985)) (node (lf 819754100241744018) (lf 7114358880) (lf 819754100241744018) (lf 819754100241744018)) (lf 131407076245678) (lf 1116976279532273688)) (node (node (lf 2214830101) (lf 94565114118188) (lf 2214830101) (lf 2214830101)) (node (lf 106115691421857) (lf 104463000387596) (lf 106115691421857) (lf 106115691421857)) (lf 17181802684) (lf 1035927978913873974)) (node (node (lf 12013854883) (lf 8855473082258443518004) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 108861986488346) (lf 16040714439) (lf 16040714439)) (lf 3211559) (lf 131948912394251))) (node (node (node (lf 614411) (lf 1116976278525476888) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8855401031261475225664) (lf 7449468971) (lf 7449468971)) (lf 131407277777095) (lf 3285391)) (node (node (lf 29138736029701) (lf 85769021292572) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015642742935) (lf 9150666050922397696102) (lf 105015642742935) (lf 105015642742935)) (lf 141303419314353) (lf 1080949679992307723)) (node (node (lf 4228112411) (lf 1116987273641754668) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 855768595756695572) (lf 47834058006599) (lf 47834058006599)) (lf 3260675) (lf 136348770959418)) (node (node (lf 1368103) (lf 8486367065097252634678) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 1044949473497317408) (lf 1761367) (lf 1761367)) (lf 3391797) (lf 8855139800492854706200))) (node (node (node (lf 1187975) (lf 6715425576528734748700) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 117654187327560) (lf 62126769446959) (lf 62126769446959)) (lf 136355549880550) (lf 3473785)) (node (node (lf 118209782210711) (lf 8486313016404165951532) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 111059801817096) (lf 12953559197) (lf 12953559197)) (lf 2023603) (lf 94564711235595)) (node (node (lf 53330676293663) (lf 98962757861428) (lf 53330676293663) (lf 53330676293663)) (node (lf 1663051) (lf 15972810772) (lf 1663051) (lf 1663051)) (lf 3178765) (lf 9060483144)) (node (node (lf 15637815463) (lf 1116992771199860790) (lf 15637815463) (lf 15637815463)) (node (lf 1761433) (lf 96768432144426) (lf 1761433) (lf 1761433)) (lf 3440961) (lf 810731502253277208))))) (node (node (node (node (node (lf 90117) (lf 9150395792063801491480) (lf 90117) (lf 90117)) (node (lf 15637815433) (lf 9150666024534118629430) (lf 15637815433) (lf 15637815433)) (node (lf 1818826) (lf 122057199960106) (lf 1818826) (lf 1818826)) (lf 3211591)) (node (node (lf 1433739) (lf 810733701544968220) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 1117010363385823304) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1630361895557480490) (lf 3416479)) (node (node (lf 7896026205551422750854) (lf 819749695013699628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 1044939576281907208) (lf 1564735) (lf 1564735)) (lf 8121147495) (lf 1116987274916986924)) (node (node (lf 53330676293649) (lf 864790090944610356) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027415693) (lf 7305631311597431685142) (lf 14027415693) (lf 14027415693)) (lf 3326221) (lf 126453166161992))) (node (node (node (lf 872488965) (lf 1080947480969297944) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 117654455763002) (lf 1417261) (lf 1417261)) (node (lf 6510223393) (lf 122058542137406) (lf 6510223393) (lf 6510223393)) (lf 3244369)) (node (node (lf 5435957257) (lf 85768349892636) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 117654455844950) (lf 1466419) (lf 1466419)) (lf 7449960527) (lf 83571943882776)) (node (node (lf 10671595675) (lf 864785691287486508) (lf 10671595675) (lf 10671595675)) (node (lf 105565935550622) (lf 7010483400919983849484) (lf 105565935550622) (lf 105565935550622)) (lf 2039929) (lf 98965375500340)) (node (node (lf 1335331) (lf 9150548929844295155764) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 7674737329858134196246) (lf 6375989319) (lf 6375989319)) (lf 3408153) (lf 131948912312331))) (node (node (node (lf 40133852274697) (lf 963853889584152600) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707655931444491223180) (lf 963875879145504832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1892455) (lf 15973810286) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 1812111379) (lf 85768618442780) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 1117019159478976608) (lf 103915996995749) (lf 103915996995749)) (lf 202317723467824) (lf 85770967138332)) (node (node (lf 87971467575436) (lf 963864885371519020) (lf 87971467575436) (lf 87971467575436)) (node (lf 141300197630113) (lf 7305766414088694906892) (lf 141300197630113) (lf 141300197630113)) (lf 210014103650366) (lf 9060286522)) (node (node (lf 1351717) (lf 100060390441014) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 90170691190816) (lf 62128917192783) (lf 62128917192783)) (lf 3195179) (lf 6346382606463792283672))) (node (node (node (lf 1155085) (lf 6715389547731715719196) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1080969471202164800) (lf 11879702695) (lf 11879702695)) (lf 131407143297191) (lf 3482023)) (node (node (lf 30238650343447) (lf 1080949679992897564) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161174) (lf 7305586267904576503816) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 8892402629997261095088) (lf 810742494416699403)) (node (node (lf 10805829787) (lf 9150666019036560490540) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 891800691847462932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3350935) (lf 105559559241739)) (node (node (lf 12282290339) (lf 100062269603894) (lf 12282290339) (lf 12282290339)) (node (lf 12618104422856248672278) (lf 114360215797796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3408183) (lf 774702703623634968)))) (node (node (node (node (lf 548871) (lf 7896026202248525037592) (lf 548871) (lf 548871)) (node (lf 127554490237064) (lf 105559827677242) (lf 127554490237064) (lf 127554490237064)) (node (lf 794653) (lf 1071984266072408106) (lf 794653) (lf 794653)) (lf 3342663)) (node (node (lf 1695879) (lf 9150395794262824747036) (lf 1695879) (lf 1695879)) (node (lf 16174686383) (lf 131948912312392) (lf 16174686383) (lf 16174686383)) (lf 1941677) (lf 3441023)) (node (node (lf 18143619768329) (lf 8486322023603420708908) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592315) (lf 9395404812) (lf 4362592315) (lf 4362592315)) (lf 974935) (lf 98965106786356)) (node (node (lf 88521357631641) (lf 963869282075738164) (lf 88521357631641) (lf 88521357631641)) (node (lf 1712269) (lf 8781370837496880168982) (lf 1712269) (lf 1712269)) (lf 3260687) (lf 136348770959432))) (node (node (node (lf 2483134469) (lf 864774697781821464) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 126450683084858) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181475939) (lf 114362497499206) (lf 7181475939) (lf 7181475939)) (lf 3424599)) (node (node (lf 9731940489) (lf 1080949679992553500) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 117654858530902) (lf 3959873587) (lf 3959873587)) (lf 110620845065368920025317422) (lf 963853892201398296)) (node (node (lf 1286173) (lf 8486367059599694495788) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7010510422517748121612) (lf 1581121) (lf 1581121)) (lf 3080313) (lf 100059450884107)) (node (node (lf 2886000675) (lf 1080962874132398132) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 87971265249306) (lf 14027448519) (lf 14027448519)) (lf 3277083) (lf 126453166162020))) (node (node (node (lf 9740205143287027277830) (lf 1035911484024815640) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1433647) (lf 105560230395968) (lf 1433647) (lf 1433647)) (node (lf 13208400242012121219110) (lf 8781587036667273412678) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383)) (node (node (lf 5570224147) (lf 963856088607408156) (lf 5570224147) (lf 5570224147)) (node (lf 12617949348) (lf 126450951569508) (lf 12617949348) (lf 12617949348)) (lf 132507192074417) (lf 85771235885084)) (node (node (lf 103364831715468) (lf 1035922479141093420) (lf 103364831715468) (lf 103364831715468)) (node (lf 1153027620231053472) (lf 8191246158425383026700) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 17248952513) (lf 9328918586)) (node (node (lf 55528894341157) (lf 1035927976698921014) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396716465226540187664) (lf 108862389141536) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3391789) (lf 7084252369413516525592))) (node (node (node (lf 11611021453) (lf 7895981168451274506268) (lf 11611021453) (lf 11611021453)) (node (lf 12819226795) (lf 1080969471202197568) (lf 12819226795) (lf 12819226795)) (lf 8781695141208057757862) (lf 3506547)) (node (node (lf 84023517438318590189256710) (lf 1080949679992946716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 91268592222216) (lf 34638576050203) (lf 34638576050203)) (lf 974947) (lf 94562832187399)) (node (node (lf 10671579287) (lf 819754094939258932) (lf 10671579287) (lf 10671579287)) (node (lf 126457663250566) (lf 11811553300) (lf 126457663250566) (lf 126457663250566)) (lf 3383707) (lf 1080969472745799744)) (node (node (lf 15503646887) (lf 963870382527004726) (lf 15503646887) (lf 15503646887)) (node (lf 14967038103) (lf 104464745218086) (lf 14967038103) (lf 14967038103)) (lf 3391803) (lf 774702705905336344)))) (node (node (node (node (lf 548899) (lf 8855256894083166552088) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 117653516124218) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376054863) (lf 114361021104176) (lf 6376054863) (lf 6376054863)) (lf 3162443)) (node (node (lf 7600842271574581133446) (lf 7896026204447548293148) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686381) (lf 131948912345160) (lf 16174686381) (lf 16174686381)) (lf 62129856929871) (lf 83571943604235)) (node (node (lf 10805780631) (lf 864785690750566444) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 7305586270103599759372) (lf 4228341815) (lf 4228341815)) (lf 7986667575) (lf 98965375418420)) (node (node (lf 106113677893785) (lf 98963160629300) (lf 106113677893785) (lf 106113677893785)) (node (lf 1695823) (lf 96767089967126) (lf 1695823) (lf 1695823)) (lf 3195157) (lf 1035945571368353878))) (node (node (node (lf 188423) (lf 8855301930079440338968) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 126450683117626) (lf 97318390292621) (lf 97318390292621)) (node (lf 6913024035) (lf 114362765934666) (lf 6913024035) (lf 6913024035)) (lf 3408225)) (node (node (lf 10805715081) (lf 864776896805077020) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 8855473100950141190230) (lf 12148170899) (lf 12148170899)) (lf 131957436235950) (lf 83571944275992)) (node (node (lf 15944730714125) (lf 94564443029548) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 7010528436916257636364) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 2105581) (lf 100064618610742)) (node (node (lf 12013838499) (lf 1080962874132430900) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 93468823470106) (lf 14966972619) (lf 14966972619)) (lf 3277089) (lf 136348770959460))) (node (node (node (lf 106507) (lf 1035911484024848408) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 963875880085143616) (lf 7449485359) (lf 7449485359)) (lf 128108608643271) (lf 3457387)) (node (node (lf 97866870866067) (lf 9150548916650155622428) (lf 97866870866067) (lf 97866870866067)) (node (lf 11437512784544503578646) (lf 136347495776356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 132507057856689) (lf 1035913683047514123)) (node (node (lf 4228128799) (lf 1035922479141126188) (lf 4228128799) (lf 4228128799)) (node (lf 5570650179) (lf 10066509844) (lf 5570650179) (lf 5570650179)) (lf 3195139) (lf 7114014731)) (node (node (lf 12148056227) (lf 7896071254737473241142) (lf 12148056227) (lf 12148056227)) (node (lf 131955422773392) (lf 15570567200) (lf 131955422773392) (lf 131955422773392)) (lf 3211569) (lf 702645111464624152))) (node (node (node (lf 385055) (lf 774704904928591900) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 1080969471202246720) (lf 16040583343) (lf 16040583343)) (lf 16175145191) (lf 3408249)) (node (node (lf 118209782161559) (lf 810742495758942252) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414162721943142426) (lf 96766150443016) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 679987) (lf 963864884028997643)) (node (node (lf 14966579351) (lf 864790088797077556) (lf 14966579351) (lf 14966579351)) (node (lf 180325276262470) (lf 13959299092) (lf 180325276262470) (lf 180325276262470)) (lf 3260681) (lf 117653516124171)) (node (node (lf 11208532105) (lf 100062269800502) (lf 11208532105) (lf 11208532105)) (node (lf 122609976533143) (lf 122056931524646) (lf 122609976533143) (lf 122609976533143)) (lf 3350935) (lf 7084360455804573614104)))) (node (node (node (node (lf 1204363) (lf 83569326637080) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 7114129466) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122609909481630) (lf 7453340386469849055280) (lf 122609909481630) (lf 122609909481630)) (lf 3293515)) (node (node (lf 3288473613) (lf 8855256896282189807644) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 1117019159478976584) (lf 16174817457) (lf 16174817457)) (lf 7584210991) (lf 774702701744422923)) (node (node (lf 1269787) (lf 94564711350316) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 7010456379322219577356) (lf 4228309023) (lf 4228309023)) (lf 16577781975) (lf 1035926877187244043)) (node (node (lf 864779649745649816) (lf 963869283015376948) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7449747535) (lf 114359276273686) (lf 7449747535) (lf 7449747535)) (lf 3211543) (lf 6711672843))) (node (node (node (lf 1237127) (lf 1035911484024619032) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 126450951569466) (lf 103915728511117) (lf 103915728511117)) (node (lf 23891583074) (lf 15570960464) (lf 23891583074) (lf 23891583074)) (lf 3391845)) (node (node (lf 14027071633) (lf 8855301932278463594524) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 131948912345184) (lf 1482805) (lf 1482805)) (lf 1974385) (lf 774704900767711243)) (node (node (lf 88521223397517) (lf 1080958476085690412) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 108861046964236) (lf 106115691323553) (lf 106115691323553)) (lf 7449862207) (lf 100062672109579)) (node (node (lf 15235080355) (lf 9150620987438333214772) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 111061009776666) (lf 16040845519) (lf 16040845519)) (lf 3227943) (lf 136347495776267))) (node (node (node (lf 1155211) (lf 8855473066865280729112) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 9150548936441364922432) (lf 4228243495) (lf 4228243495)) (lf 135805324288199) (lf 3309935)) (node (node (lf 29139004465157) (lf 1080949679992864796) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322647) (lf 1117024657037197418) (lf 135802505322647) (lf 135802505322647)) (lf 132506789224625) (lf 1116978477548142599)) (node (node (lf 6375596059) (lf 1035922479409578028) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 891797393312530452) (lf 56630151028807) (lf 56630151028807)) (lf 3285391) (lf 105562176553024)) (node (node (lf 30239724199971) (lf 864791191127326774) (lf 30239724199971) (lf 30239724199971)) (node (lf 52232641470487) (lf 91270471270436) (lf 52232641470487) (lf 52232641470487)) (lf 3424565) (lf 9150287705672744402968))) (node (node (node (lf 1302673) (lf 810733698726395932) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 117654455763016) (lf 62126769446957) (lf 62126769446957)) (lf 61030076604459) (lf 3506553)) (node (node (lf 6715326495144419672198) (lf 8855247897879028072492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058221) (lf 114358336749576) (lf 12685058221) (lf 12685058221)) (lf 1859763) (lf 1035922479140667403)) (node (node (lf 35736342732825) (lf 98963160514612) (lf 35736342732825) (lf 35736342732825)) (node (lf 1486230763019452426) (lf 127556100014100) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3195149) (lf 9328918600)) (node (node (lf 15637733513) (lf 100062672486454) (lf 15637733513) (lf 15637733513)) (node (lf 16711868569) (lf 104465013653546) (lf 16711868569) (lf 16711868569)) (lf 3473729) (lf 810731502521712664))))) (node (node (node (node (node (lf 155653) (lf 819738698957897752) (lf 155653) (lf 155653)) (node (lf 96768164659336) (lf 105557948629050) (lf 96768164659336) (lf 96768164659336)) (node (lf 1818778) (lf 15570649130) (lf 1818778) (lf 1818778)) (lf 3227975)) (node (node (lf 1695883) (lf 8486313007608072929308) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 6711672904) (lf 11879702701) (lf 11879702701)) (lf 13355938164155175485482) (lf 3359103)) (node (node (lf 1253401) (lf 7896026213243641315372) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 1044949471886704648) (lf 35738356244535) (lf 35738356244535)) (lf 8121147479) (lf 819754091852234763)) (node (node (lf 87045020344130017658339344) (lf 864790091213045812) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1941707) (lf 7453205264187376533526) (lf 1941707) (lf 1941707)) (lf 3162383) (lf 9060565064))) (node (node (node (lf 1409359877) (lf 1116976278525132824) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 1035945568885194810) (lf 26941055131685) (lf 26941055131685)) (node (lf 1585320401457250336) (lf 15570812990) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342673)) (node (node (lf 3288604689) (lf 85768618328092) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1035945568885276758) (lf 3691421747) (lf 3691421747)) (lf 7449960495) (lf 864774700399067160)) (node (node (lf 10537361555) (lf 7896071249239915102252) (lf 10537361555) (lf 10537361555)) (node (lf 105565935485086) (lf 7305631306099873546252) (lf 105565935485086) (lf 105565935485086)) (lf 25233924214) (lf 1080962874132037643)) (node (node (lf 2617548835) (lf 98962758172724) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 8191291199919214952470) (lf 7449731143) (lf 7449731143)) (lf 3162395) (lf 136348502524000))) (node (node (node (lf 9739988966106397196292) (lf 963853889852588056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488486540) (lf 105559559307328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61029808365639) (lf 1044943977952362558) (lf 61029808365639) (lf 61029808365639)) (lf 3359079)) (node (node (lf 3422724115) (lf 1035913683047874588) (lf 3422724115) (lf 3422724115)) (node (lf 103366241173668) (lf 131948912394336) (lf 103366241173668) (lf 103366241173668)) (lf 132507192107241) (lf 85765799510027)) (node (node (lf 103364831715482) (lf 8855401020266358947884) (lf 103364831715482) (lf 103364831715482)) (node (lf 869299194305052832) (lf 7453340366678639755276) (lf 869299194305052832) (lf 869299194305052832)) (lf 1720439936224313406) (lf 4832313355)) (node (node (lf 29140078338083) (lf 963870381587251254) (lf 29140078338083) (lf 29140078338083)) (node (lf 62128917192777) (lf 91270202834976) (lf 62128917192777) (lf 62128917192777)) (lf 3244331) (lf 6641530511643681980440))) (node (node (node (lf 80999653353768227677749252) (lf 774704901707366428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 1116998268757999680) (lf 12819243183) (lf 12819243183)) (lf 135805189808295) (lf 3359091)) (node (node (lf 47832447000599) (lf 1116978477548732444) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 84671522357256) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9445818464107209818288) (lf 819749693805658123)) (node (node (lf 10805829783) (lf 819754093060210740) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 11006148628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3449251) (lf 105559827677195)) (node (node (lf 15503515811) (lf 1035927976699035702) (lf 15503515811) (lf 15503515811)) (node (lf 12618104422856248573974) (lf 15570599972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3424567) (lf 774702705234247704)))) (node (node (node (node (lf 155659) (lf 819738701508034584) (lf 155659) (lf 155659)) (node (lf 127555161342088) (lf 1035933474257109050) (lf 127555161342088) (lf 127555161342088)) (node (lf 23354671132) (lf 104465416306736) (lf 23354671132) (lf 23354671132)) (lf 3408201)) (node (node (lf 1433759) (lf 819740897981153308) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 136347495694408) (lf 132504104607919) (lf 132504104607919)) (lf 1957999) (lf 3473791)) (node (node (lf 18143619751945) (lf 819749697295401004) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356211743) (lf 855760899175251980) (lf 35738356211743) (lf 35738356211743)) (lf 974903) (lf 98960878764043)) (node (node (lf 106113677910173) (lf 98962489540660) (lf 106113677910173) (lf 106113677910173)) (node (lf 15906513037) (lf 90170020102166) (lf 15906513037) (lf 15906513037)) (lf 3293455) (lf 117656804655190))) (node (node (node (lf 2483200005) (lf 864774698050256920) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458380) (lf 7114326074) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6778806339) (lf 122059079008326) (lf 6778806339) (lf 6778806339)) (lf 3490135)) (node (node (lf 10805715085) (lf 1116978477548388380) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 1080981565830103126) (lf 3691405347) (lf 3691405347)) (lf 132507192058063) (lf 83571944194072)) (node (node (lf 18143888236565) (lf 864785693569187884) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 7453232280287582666764) (lf 35738356162593) (lf 35738356162593)) (lf 16712130793) (lf 864791188308672523)) (node (node (lf 3422871587) (lf 1116991671688233012) (lf 3422871587) (lf 3422871587)) (node (lf 14966989007) (lf 7010483408616565243930) (lf 14966989007) (lf 14966989007)) (lf 3326235) (lf 131950455947364))) (node (node (node (lf 10268844169) (lf 83569998037016) (lf 10268844169) (lf 10268844169)) (node (lf 3288719403) (lf 1080969471201968192) (lf 3288719403) (lf 3288719403)) (node (lf 13208400238163494748198) (lf 1044957172628963398) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359083)) (node (node (lf 10403111059) (lf 963856088875843612) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1080990361923141732) (lf 1499191) (lf 1499191)) (lf 141303419363505) (lf 85770967482396)) (node (node (lf 1302559) (lf 94565114314796) (lf 1302559) (lf 1302559)) (node (lf 1153027620096835744) (lf 1044943974596919308) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 141303889133760) (lf 6711361547)) (node (node (lf 55528894275589) (lf 100062672142390) (lf 55528894275589) (lf 55528894275589)) (node (lf 101553901350691461298454544) (lf 111061412429856) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3457325) (lf 702645109585575960))) (node (node (node (lf 11611119757) (lf 774704904257503260) (lf 11611119757) (lf 11611119757)) (node (lf 16040452267) (lf 1116998268758032448) (lf 16040452267) (lf 16040452267)) (lf 9076843046387410583718) (lf 3539315)) (node (node (lf 84023517546408279781031942) (lf 1116978477548781596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 7010510420318724866056) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 974899) (lf 94567060275244)) (node (node (lf 12819095707) (lf 819754095341912116) (lf 12819095707) (lf 12819095707)) (node (lf 126458200121478) (lf 12751192084) (lf 126458200121478) (lf 126458200121478)) (lf 3178761) (lf 1116998268757737483)) (node (node (lf 127005338427555) (lf 8486466144289054965814) (lf 127005338427555) (lf 127005338427555)) (node (lf 16577650887) (lf 108862791794726) (lf 16577650887) (lf 16577650887)) (lf 3440955) (lf 8855211858086892765208)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774695634288664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 6443040826) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376054815) (lf 122057602613296) (lf 6376054815) (lf 6376054815)) (lf 3195211)) (node (node (lf 1187857) (lf 819740900531290140) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 136347495727176) (lf 132504104607917) (lf 132504104607917)) (lf 7584211047) (lf 100064618266635)) (node (node (lf 10268893321) (lf 94562832302124) (lf 10268893321) (lf 10268893321)) (node (lf 4228341807) (lf 8781325796003048243212) (lf 4228341807) (lf 4228341807)) (lf 16712130791) (lf 98962757812231)) (node (node (lf 106113677893777) (lf 1080962874132201524) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436465227) (lf 104463671476246) (lf 5436465227) (lf 5436465227)) (lf 3227925) (lf 117654858416139))) (node (node (node (lf 319495) (lf 9150449835259330035736) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 7114358842) (lf 103915460059301) (lf 103915460059301)) (node (lf 7181459523) (lf 15570911306) (lf 7181459523) (lf 7181459523)) (lf 3490145)) (node (node (lf 11879456905) (lf 864776897073512476) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 9150621006130030886998) (lf 12282388643) (lf 12282388643)) (lf 131957436039342) (lf 1080947482513244184)) (node (node (lf 1946378261) (lf 94564711465004) (lf 1946378261) (lf 1946378261)) (node (lf 175926222913568) (lf 96766418878476) (lf 175926222913568) (lf 175926222913568)) (lf 2105533) (lf 100064887046198)) (node (node (lf 15235063971) (lf 1116991671688265780) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 96767358402586) (lf 16040714443) (lf 16040714443)) (lf 3309861) (lf 126450951569419))) (node (node (node (lf 221195) (lf 83569998069784) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8486466149786613104704) (lf 3154468903) (lf 3154468903)) (lf 128108608643239) (lf 3539307)) (node (node (lf 29139004465171) (lf 85768618639388) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 1117024657037197412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 132507057660081) (lf 85769020735499)) (node (node (lf 6375612447) (lf 94565114347564) (lf 6375612447) (lf 6375612447)) (node (lf 47833655337027) (lf 765696601867108372) (lf 47833655337027) (lf 47833655337027)) (lf 3219847) (lf 131948912001035)) (node (node (lf 12148121765) (lf 864791190456238134) (lf 12148121765) (lf 12148121765)) (node (lf 5839151171) (lf 130852622024736) (lf 5839151171) (lf 5839151171)) (lf 3309873) (lf 8486204919017992585240))) (node (node (node (lf 81605370723245044590002182) (lf 8855211860285916020764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1116998268758081600) (lf 1450033) (lf 1450033)) (lf 16712016103) (lf 3424633)) (node (node (lf 100615985488019) (lf 810742497369554988) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 104462731952136) (lf 12953559221) (lf 12953559221)) (lf 1666396739890462770) (lf 94564442800135)) (node (node (lf 14966841503) (lf 98960878813236) (lf 14966841503) (lf 14966841503)) (node (lf 180324806475784) (lf 14898937876) (lf 180324806475784) (lf 180324806475784)) (lf 3293449) (lf 117657073008712)) (node (node (lf 15637733541) (lf 100062672453686) (lf 15637733541) (lf 15637733541)) (node (lf 1108007568553853078) (lf 15570616358) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375425) (lf 810731500642664472)))) (node (node (node (node (lf 1335435) (lf 83569595072536) (lf 1335435) (lf 1335435)) (node (lf 95669055742090) (lf 131948912115770) (lf 95669055742090) (lf 95669055742090)) (node (lf 6510338129) (lf 108864402407486) (lf 6510338129) (lf 6510338129)) (lf 3342667)) (node (node (lf 5435957261) (lf 9150404801462079504412) (lf 5435957261) (lf 5435957261)) (node (lf 16174686353) (lf 131948912394312) (lf 16174686353) (lf 16174686353)) (lf 7449960551) (lf 810731499300257799)) (node (node (lf 85231410240267290920763402) (lf 94565114003500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 7305604284502109274124) (lf 106115691372703) (lf 106115691372703)) (lf 16577781943) (lf 98963160465415)) (node (node (lf 864779649745649808) (lf 8486466143189543338036) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5302214727) (lf 122055857782806) (lf 5302214727) (lf 5302214727)) (lf 3227927) (lf 126452897726560))) (node (node (node (lf 1368199) (lf 83569997840408) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 1117019159478976570) (lf 103915460010125) (lf 103915460010125)) (node (lf 195719848542244) (lf 130855843250256) (lf 195719848542244) (lf 195719848542244)) (lf 3424613)) (node (node (lf 14027202705) (lf 9150449837458353291292) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 136347495727200) (lf 169328347856932) (lf 169328347856932)) (lf 62129856716849) (lf 810733698323546123)) (node (node (lf 103914654638235) (lf 1116987273641525292) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744817) (lf 111060070252556) (lf 141300197744817) (lf 141300197744817)) (lf 210014640652382) (lf 1080963975187660854)) (node (node (lf 12013887651) (lf 1080962874132480052) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 114359544709146) (lf 1712209) (lf 1712209)) (lf 3260711) (lf 136348770959466))) (node (node (node (lf 1269899) (lf 9150620972045170425880) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 105559827939392) (lf 7449468967) (lf 7449468967)) (lf 131407143526567) (lf 3375473)) (node (node (lf 10182728842672787832836) (lf 1116978477548699676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 76974940848136) (lf 135801968320663) (lf 135801968320663)) (lf 141303419117745) (lf 1116978478555529244)) (node (node (lf 4228112407) (lf 9150620983040286703660) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 765699900402040852) (lf 56630687899719) (lf 56630687899719)) (lf 3293443) (lf 105557948629003)) (node (node (lf 10846928735012479320070) (lf 9150449851752004452406) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834326425623) (lf 93469494558756) (lf 47834326425623) (lf 47834326425623)) (lf 3473717) (lf 6641602569237720039448))) (node (node (node (lf 1433745) (lf 7084360458003596869660) (lf 1433745) (lf 1433745)) (node (lf 62125695672337) (lf 1035945568885194824) (lf 62125695672337) (lf 62125695672337)) (lf 1630363545429098570) (lf 3539321)) (node (node (lf 7895918115861830975622) (lf 9150395803058917769260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058205) (lf 122054918258696) (lf 12685058205) (lf 12685058205)) (lf 16510632114) (lf 94565113888779)) (node (node (lf 53328528777241) (lf 1116991671687921716) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175328513094792527882) (lf 127557308121108) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3244301) (lf 9060515912)) (node (node (lf 11879620745) (lf 1080963973644058678) (lf 11879620745) (lf 11879620745)) (node (lf 2039961) (lf 108863060230186) (lf 2039961) (lf 2039961)) (lf 3522881) (lf 8486313005409049673752))))) (node (node (node (node (node (lf 286725) (lf 7084369463003828371480) (lf 286725) (lf 286725)) (node (lf 127555161342116) (lf 963875879145439290) (lf 127555161342116) (lf 127555161342116)) (node (lf 14899822746) (lf 130853293113386) (lf 14899822746) (lf 14899822746)) (lf 3260743)) (node (node (lf 1302663) (lf 810733701947621404) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 126450683084872) (lf 132503030849709) (lf 132503030849709)) (lf 1974509) (lf 3383707)) (node (node (lf 18143619768341) (lf 819749696624312364) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244527) (lf 1044957168468213768) (lf 35738356244527) (lf 35738356244527)) (lf 8121147447) (lf 98959939239947)) (node (node (lf 87046200935750735069642768) (lf 864790091615698996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663117) (lf 7674566193072293806102) (lf 1663117) (lf 1663117)) (lf 3211535) (lf 131950455947336))) (node (node (node (lf 2483101701) (lf 864774696171208728) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 1117010363385823290) (lf 26941055131661) (lf 26941055131661)) (node (lf 1859683) (lf 130854635290686) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 5436088337) (lf 1035913683047759900) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 1117010363385905238) (lf 3959857203) (lf 3959857203)) (lf 7449927759) (lf 864774695634010123)) (node (node (lf 10671579283) (lf 864785692898099244) (lf 10671579283) (lf 10671579283)) (node (lf 864796144030826654) (lf 90169349013516) (lf 864796144030826654) (lf 864796144030826654)) (lf 25233924214) (lf 1116991671687872523)) (node (node (lf 2885984291) (lf 1035926877187604532) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 1044949472826228758) (lf 7449862223) (lf 7449862223)) (lf 3195163) (lf 136348770959456))) (node (node (node (lf 79791760533807327459983364) (lf 8855401009271242670104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 105559827742784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029808136231) (lf 1044949475510583358) (lf 61029808136231) (lf 61029808136231)) (lf 3408231)) (node (node (lf 5570207763) (lf 85769021095964) (lf 5570207763) (lf 5570207763)) (node (lf 12617949362) (lf 136347495776352) (lf 12617949362) (lf 12617949362)) (lf 141303419363561) (lf 864776894657298443)) (node (node (lf 846764701413228684) (lf 9150548925446248644652) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620231151792) (lf 1044939576550342668) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 17249018097) (lf 9328721978)) (node (node (lf 55528894275619) (lf 100062001053750) (lf 55528894275619) (lf 55528894275619)) (node (lf 53331750363153) (lf 96767761055776) (lf 53331750363153) (lf 53331750363153)) (lf 3260715) (lf 6715317487938654404632))) (node (node (node (lf 9887580933094851559428) (lf 7084324429206577840156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040468655) (lf 1035933474257403968) (lf 16040468655) (lf 16040468655)) (lf 9076870068535266394310) (lf 3391859)) (node (node (lf 47832447049751) (lf 1035913683316555804) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220062870) (lf 87970057289736) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9445818464106941382832) (lf 94561892663307)) (node (node (lf 12819112095) (lf 7896026217641687826484) (lf 12819112095) (lf 12819112095)) (node (lf 127008023109831) (lf 11140382740) (lf 127008023109831) (lf 127008023109831)) (lf 3482023) (lf 1035933474257109003)) (node (node (lf 12282355879) (lf 100062672257078) (lf 12282355879) (lf 12282355879)) (node (lf 14967038151) (lf 93469628776486) (lf 14967038151) (lf 14967038151)) (lf 3522871) (lf 774702705502683160)))) (node (node (node (node (lf 548875) (lf 819738701776470040) (lf 548875) (lf 548875)) (node (lf 127555161325704) (lf 105560230330426) (lf 127555161325704) (lf 127555161325704)) (node (lf 1826911) (lf 108863462883376) (lf 1826911) (lf 1826911)) (lf 3457353)) (node (node (lf 1695903) (lf 7084369465202851627036) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 126450683117640) (lf 12953460909) (lf 12953460909)) (lf 62129856929895) (lf 3506559)) (node (node (lf 1261025489527685140) (lf 8855256905078282829868) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362592311) (lf 891789696731086860) (lf 4362592311) (lf 4362592311)) (lf 7986798679) (lf 98962489376775)) (node (node (lf 106113677910169) (lf 98962757976116) (lf 106113677910169) (lf 106113677910169)) (node (lf 1941645) (lf 91269531746326) (lf 1941645) (lf 1941645)) (lf 3326223) (lf 117657073123414))) (node (node (node (lf 1105927) (lf 8486367048604578218008) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 131948912312378) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7181492323) (lf 15570878534) (lf 7181492323) (lf 7181492323)) (lf 3178845)) (node (node (lf 11879456909) (lf 864776895194464284) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 1117010363385938006) (lf 12282405043) (lf 12282405043)) (lf 132507192058031) (lf 83571944226840)) (node (node (lf 18143888236557) (lf 9150449846254446313516) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 8191102043237306908684) (lf 175926223028272) (lf 175926223028272)) (lf 17249018089) (lf 100064618414134)) (node (node (lf 11208532131) (lf 1035926877187637300) (lf 11208532131) (lf 11208532131)) (node (lf 16040730831) (lf 7305631313796454940698) (lf 16040730831) (lf 16040730831)) (lf 3178785) (lf 131948912345099))) (node (node (node (lf 83572548509830) (lf 1080947480969609240) (lf 83572548509830) (lf 83572548509830)) (node (lf 3288719399) (lf 1116998268757803072) (lf 3288719399) (lf 3288719399)) (lf 108203214782563297027211302) (lf 3391851)) (node (node (lf 12013723795) (lf 8486466129995403804700) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1117019159478976612) (lf 34638307581975) (lf 34638307581975)) (lf 132507191877809) (lf 85768618082315)) (node (node (lf 2214846491) (lf 1080958476085887020) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 8781541968785162420236) (lf 5033746499) (lf 5033746499)) (lf 3162371) (lf 9328951354)) (node (node (lf 10773348923200854310916) (lf 1116992771199549494) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16174948559) (lf 114359947362336) (lf 16174948559) (lf 16174948559)) (lf 3522861) (lf 7895909108658213191704))) (node (node (node (lf 774704907479523466) (lf 774704904525938716) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226791) (lf 1035933474525855808) (lf 12819226791) (lf 12819226791)) (lf 9076870068535266164902) (lf 3252619)) (node (node (lf 87421443301523) (lf 9150666010240467468316) (lf 87421443301523) (lf 87421443301523)) (node (lf 1414164371814629402) (lf 6494019600652427411464) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 811091) (lf 94567328710700)) (node (node (lf 14966579355) (lf 8855256909476329340980) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575865442438) (lf 13288128532) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 3211529) (lf 117653516124167)) (node (node (lf 8486322024707295297670) (lf 963870382929657910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036119) (lf 111061815083046) (lf 14430036119) (lf 14430036119)) (lf 3473723) (lf 9150359763266782461976)))) (node (node (node (node (lf 1204359) (lf 83567716024344) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 6711476282) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14967038159) (lf 15570698288) (lf 14967038159) (lf 14967038159)) (lf 3244363)) (node (node (lf 1140957193) (lf 819740900799725596) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 126450951569480) (lf 132503030833297) (lf 132503030833297)) (lf 62129856897071) (lf 9060286475)) (node (node (lf 10805780617) (lf 963864884029112364) (lf 10805780617) (lf 10805780617)) (node (lf 4228341791) (lf 6272586616372495335436) (lf 4228341791) (lf 4228341791)) (lf 16712130775) (lf 98962757812235)) (node (node (lf 7084274890716363292816) (lf 1116991671688036404) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5436465223) (lf 108861718052886) (lf 5436465223) (lf 5436465223)) (lf 3277077) (lf 1080981567373705302))) (node (node (node (lf 581639) (lf 83569326751768) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 131948912345146) (lf 95119232770189) (lf 95119232770189)) (node (lf 15504007331) (lf 130855440597066) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 14026940553) (lf 8486367050803601473564) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 126450683117664) (lf 12282388627) (lf 12282388627)) (lf 1080995317645164718) (lf 1080947480969019403)) (node (node (lf 18143888187405) (lf 1035922479140896812) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 7305703363693911605260) (lf 106115691421873) (lf 106115691421873)) (lf 1941693) (lf 100062269456395)) (node (node (lf 11476983971) (lf 1035926877456089140) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 104463939911706) (lf 14966972615) (lf 14966972615)) (lf 3162407) (lf 1117019159478976523))) (node (node (node (lf 352267) (lf 1080947480969642008) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 963875880487796800) (lf 4228243499) (lf 4228243499)) (lf 135805726957799) (lf 3162479)) (node (node (lf 29139004497941) (lf 1035913683048071196) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 1117019159479009382) (lf 105015642841239) (lf 105015642841239)) (lf 141303419314385) (lf 1080949681536499740)) (node (node (lf 2080595991) (lf 1080958476085919788) (lf 2080595991) (lf 2080595991)) (node (lf 56629748359235) (lf 10334978068) (lf 56629748359235) (lf 56629748359235)) (lf 3227907) (lf 136347495383051)) (node (node (lf 98967590576290) (lf 864791190724673590) (lf 98967590576290) (lf 98967590576290)) (node (lf 5839151123) (lf 1044939577892519968) (lf 5839151123) (lf 5839151123)) (lf 3375413) (lf 702645111867277336))) (node (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 9150666030031676768320) (lf 35737416622125) (lf 35737416622125)) (lf 16712081641) (lf 3449251)) (node (node (lf 118209782145171) (lf 810742497637990444) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 108860778528776) (lf 12953559213) (lf 12953559213)) (lf 2023651) (lf 94564442800139)) (node (node (lf 1318945) (lf 98962489425972) (lf 1318945) (lf 1318945)) (node (lf 180325276262408) (lf 1900564) (lf 180325276262408) (lf 180325276262408)) (lf 3326217) (lf 6443040775)) (node (node (lf 11879637129) (lf 1080963973644025910) (lf 11879637129) (lf 11879637129)) (node (lf 2040023) (lf 130853024677926) (lf 2040023) (lf 2040023)) (lf 3408193) (lf 7896017195049270280216)))) (node (node (node (node (lf 1335443) (lf 1035911484024504344) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 136347495497786) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510338081) (lf 111063425695806) (lf 6510338081) (lf 6510338081)) (lf 3178833)) (node (node (lf 2214731785) (lf 864776894657544220) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 136347495776328) (lf 132504104607889) (lf 132504104607889)) (lf 61030076833871) (lf 810731499300257803)) (node (node (lf 10404098780955983101962) (lf 1080958476085575724) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144030826654) (lf 6272613637970259607564) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577650871) (lf 98965107064884)) (node (node (lf 864779649745617040) (lf 963869283418030132) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 6375989323) (lf 15570485270) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 126450683084811))) (node (node (node (lf 1630343) (lf 1080947480969412632) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 136347495776314) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 195719848542244) (lf 15571075166) (lf 195719848542244) (lf 195719848542244)) (lf 3457381)) (node (node (lf 1204243) (lf 963856087936204828) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 126450951569504) (lf 169328347856916) (lf 169328347856916)) (lf 202317723713616) (lf 810733704162213916)) (node (node (lf 103914386186381) (lf 963864884968865836) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744801) (lf 114358605185036) (lf 141300197744801) (lf 141300197744801)) (lf 210014640652350) (lf 105557411708939)) (node (node (lf 15235113123) (lf 1116991671688314932) (lf 15235113123) (lf 15235113123)) (node (lf 53331750412361) (lf 15570518042) (lf 53331750412361) (lf 53331750412361)) (lf 3309863) (lf 1117024658043895920))) (node (node (node (lf 1400971) (lf 1116976278525526040) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1035933474257371200) (lf 7449600047) (lf 7449600047)) (lf 127008828350631) (lf 3408241)) (node (node (lf 10182836929063844724740) (lf 1035913683048103964) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 855784546461073558) (lf 9126969352) (lf 855784546461073558) (lf 855784546461073558)) (lf 9445818464107210014928) (lf 1116978477548142603)) (node (node (lf 6375596055) (lf 1080958476085968940) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 10737680404) (lf 56630687948871) (lf 56630687948871)) (lf 3318163) (lf 105562444988480)) (node (node (lf 10847144907794593103878) (lf 963870381587365942) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232641372183) (lf 96768029491236) (lf 52232641372183) (lf 52232641372183)) (lf 3522869) (lf 6715389545532692463640))) (node (node (node (lf 1695889) (lf 7896017197248293535772) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 117654858416200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1630363545429098538) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 819749694074175532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12684992669) (lf 15570370568) (lf 12684992669) (lf 12684992669)) (lf 2023543) (lf 1116987273641295879)) (node (node (lf 53330676293661) (lf 864790089333997620) (lf 53330676293661) (lf 53330676293661)) (node (lf 1695947) (lf 7453178242589612261398) (lf 1695947) (lf 1695947)) (lf 3260685) (lf 9328951368)) (node (node (lf 15637815461) (lf 1116992771199893558) (lf 15637815461) (lf 15637815461)) (node (lf 16644751512) (lf 111062083518506) (lf 16644751512) (lf 16644751512)) (lf 3547567) (lf 810731502924365848))))))
set_option maxRecDepth 524288 in
private def p24243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103200ac561002915762ae80148ab3156400a45578aae00522a9c5530029153e2a780149a57027c0188d2a9abb00d46ae4cdf819200cc66f4d6f829e35ba648c05f1921322e02f8c8a9ae702ec63a41ef807a07ba110c05f0441086e02f821a843b017c10e421f80be087a07dc03b01f5040601d8100820700ec081404f8072013a07fc03b01fd03f601d80fc82530174094436d807e0db21b4c03f06d1314601e8c509ae309cc68a4d2b9a5601126b7c055018604b408e45938ade1a042c980dc8b9b198c2e64c5f8142317a6b6c2f7048133ae095819899930bec655c48b0481170e17b83468b5733ac2e1458382d206621b7c03f06dd0d2e2c185aa868b0d2c29a83448c3b17cc30e45a58cfe1692644ccc9042632222dfc015195616fa66cc32d19b135ae060810701d135a60b280929acf03c40694c6780be319a2c5c26d0971077e01a81de80eb162c03a4ce5813233926b2c3ad0125352e00a8d4b0af9358e446830f113d358614480929a8b0a2c04945978cb2165a2c2c0751a8a1612674c6010ad9157e01880590abe35322c3c07519d2161a6afc05b00c20e426aec2551991356e30186158d0218526a9c05f04c2024a14bc297012533a6340861506f5181603a8ce901d5162603a85850b1219fc337856d0c0a354c1b04d5985b20ca26abc61f0791355625e83ca9aa700240244d51865a22ba6a7c02300d135361ca8031069e0dc41b1458f8b1e01d26a5c66f0aad352603a85850cfe15b40244d478062042c0754d2f884234ba6a2c67f0c3e0f2a6a1c58500e916362c681de8ccf1a0c33384f49a7f00c469f4d41813e012e018804a9a7f009c0224d3d8062338a69dc32d050534e62ce85a88aab005403a85550aa5186602f86189a6f099c25c4d35807605cc1f580fc9a6706c4122460b8be6182a442c88500e934c62c380748ab70bac03a855b023931c603a8c71079134be03a83cd18e331c42c2426980be09a2696cd25066934ae68781849a5315c42be4d2784ca0c9210bc057042d17ae185832e8b931a242e3c6830bd5160e32c85c68b0318942f9858284731724318858080df016c057823900dd349633a85f884d306dc1348220995718c42ae45e9995617a233ac6770ce91a3e31686370d1d348e08382be9a430a9c15f45f58bea17a268cc1c31a3132ee65d82bc9a3f12545684d1d8a1610442a04d1b854e0af268cc2bd0bbe17fc33e8c589a2f0aac18982ee9a2b0ebc0494d13815616da686c2a71a19344610c80750aaa170a2ddc66f0b75343e2d885718cde15c262fc03518bd03b6019807519d203b2686c2bd19420bba685c6870bd13426029822b00d1341e04783289a0b32ec2934d038b8633ac1404c5f804a01122bdc6810af51a1662f82808ad715ac34285409a03317431c4cd389ea334c31c4cf380ae00d40d58cf3043233fe2dc86810b8533f601a8cf299cb053c097807500ce22162c2867f0af116de02d806e8ac721c444281cb11bd157e30580750ac6163a2a8c5b70b7e15442af856d0c12339267dc58900e93396672804899f301d41b1858919ef19bc3024cf58b7e18c43044cf38356077a678c0bb033d33be032827f19db15ec675c6810ba5339e67380748b3b19bc2ce4ce98b3a19bc2c44ce78b16320c07445d58abe1752672c00906c5166633f859899c70114330c0750cc215b2670c6590b553226644827e99bf055c0744cdd8cfe16da2d3c6810b4d18660d882208c0319fc300455b8b4e155634085868017047c2d385ab0aaa156c2c3861900ea002c1bd4cdb8b5e061a66cc18500ea19842d745bd865209941a6459f8b3e19642de4cd78b3219fc2b64cd58d02164a669c6870cc9332e02f8cca99a3157c2df4ccf8d12193e341864e999b029c0c2458d8b7e01d42af858c999709ac10e4cc983560772663c27f18bf01d42e886618cfe16122f3c07b00fa0ca22b3c5670cc10c8e2808c5e86430c8c04683208ad315a42f34ca1994217a20dcc1b9037613f2662ccb9195d330e2808cbf197332e434240f381e60b92660c5030a4932fe2808540993332642f44cbd8a520afc65dc6730bb31a0c2ec45658cea15942fc832e997315ac3388528996f0abc1634ca582ea32941924cb58a8e32ce23b85309963140429445f58ad617d2657c50d0a8132b60c08330995715ac2fa833099530cc41698ca78bea178634385e0994b024420d45db8bb60cc42b285f899471a14650c6870bad327e15282be989712541ae8c4a993b03941694c9b881621ba334c66909e932663438670992f15942f282d28c4f1a1c3134c95992613f214fc6770bb50a3614f828d0125131626285389927007c21c4c9184d2086a647c53d097e1a14343865c991b143418782d0991709ac10d4c898b6e19fc2e84c8780fe023c0cc4c858c0e320e32c859e9903114c22d84fc98ff06cc0da84fc98fb00fc1d8836898ef00e405d8c7698f70eec0494c79816600e463bc117009d068603c80870339066e0d0807b033531d61d683d298e702e41504c718cfe187a637c267096d31b61d5836b807e0daa635c039016e013a634c2f90a71319e136821c98cb149c21e8c638ce618ee341863a98c3122c29c4c5f8a4e14fc3388c5d8d0e1a1262dc5050a513166283852898af13b415e4c5584f6130a629c2ab060a0bb2628c1b704d207ba627c35d06e5) (q (ReplayFast.packedGroup 6 0x4ec2db44e389c614cc2734d9b86fe366a69cc157019204b40838d389c9f06046dacdb50a55393608d8379080d392e3398e498c7610ea723c51f09f93916215843a9c87100c6ed83f49c83059c6f04e3f88fa333c29e4dd9892210ac6ec847c9c7b124471dcdef085618e4322847c9c730bfc245806d048938de18783309c6b0d1c13a84c09c672f9c5f7847b17ed38c628a8e2f8a9214c2716c42b087a37566ea86429c5707541654e29980a2d041138c169c4f08ac5984e25881e018402e84069c4714542984e2181ca2e7270fc4c907a5387662e853e9c1f016c02e8e0e96af2d7c5ab812f1615386e21e8e198c7e177270bc2f700b6017c14a8b609c2b0a9406b82be9c27016c02e814896bb0a7c68d4b1f86260c8a58bc6730bb2346a584c21300be2c5c584812f02662d72584cb1700b6017c584812d163d3276109847e992f144c64e4ba980c20174204445188a213f25b0c48904892d5632685ee962f016c02f805d162e2ea409b8b549637016c02e8b0d961a2c6a591c5071c252c365868b6102662c8a5d6cc970d152c6e58d8bac9c270b4c29485690cf938461e983909c1f0be40c981469c1b064c1a44e0b80b601740a34b598036020407d83f90205194e329868a8ea30bdc3a84b1b96b204dc58d4b0d825a04bc58644ef89d613bc1f041bf837a06fc27e4e09806a06942a74e0781921812702c25b02c233ea701c16d02513806284853e9bff059c0494dfd817237ee0b480929bf30ee41b7431f86760c7a6fbcb4100522dda6fac42b18c937ce2208df198c6149a6f7c42b087d37b62608deb8ace19e26f4cdb518b136766ce8360847311ec6814217844e019411c821688c7118c0f7411d82ae032408e4ced805633b26f3ccd70af933ce679857c9bcb008c0334de39a5201926d0c0970046368409580669bc3017c13580928c0b00cc30245ab849a09fc2d5821699db08ac0348ced0501377e0b580cd020537761f383b706dd376e1d8836a9ba30abc17e82c6998b0a7c2fc47b7862633123dac06d02951ea613283288f3f10a421e479188961d9e31286388ea30a3c1a6471b8a9214e2369c4910a7d08be3698dd10f6e08bc3da85390f3e15243b387511ba21edc02a805706160bc42f886911a3a0fdc3c846fb8a8e35fa117c05500a6015c17f82fd0df61c6c3a882a705e617bc2e6822f03961ea26ecc43b0c7a19426ebc5470a7137562ef82bc9ba337446e9c673196137462e3863b0f52015402b875105e613c421d4dcf86160bc26e6c51f07e9372e28f82e29b93152c14d84e09b8f0a9418782d29b8b0bd429c4dc3855e0b226e0c2f5058d1b4e369840b0f3d36fe2f6829f1a4136f624884809b77152c14d834c9b7309ac1924db78ce614a214bc54b0a710a1e14382969b6b3494198422d84f608b26d9c5cd0bdd173e2e7822e9b630a9c1794daf8362086a6d6c05900ae369a3dac53700b2014c02b848b0df61ed43d4842b090619542e7822f0386072c165871a9b5719d43284da9851e0d1a6d3c42b0905369602c83a10c6d368e02d80ad0125368605d819c99d30d8c67480489acb05a405d8d649b3f16642bc4d9d99d2011a6cdc417080536660b580cd0251365e03f807d0969365606881289b27057416780e887e70fcc6bd4d03844a069c6814d9182ce067a6c7c1750835363603681469b1710e427e455b811a067a1a1c23b0a71095e02b82570ab50d061a183410a710b1615782c49b130e6431b4d87807605c404946818d02011a266c2670542121c26685389b0b2be41018c349ad30a3c68944dd807635a226ac4dd09aa14e26c1c097004601126c0c4db07a535fe24385389afb05d463d4d7182e200ec6b84c7b84e631ea687cd0f030d35ee1db83689af3169408f4d778d0201126bac2a705d915661d5836889af03ac641855889a3135c26885389ad701f403d832499b718dc66d4d3981d634e408f4d4f81ba165c2ac4d4798fe075a6a1c571009134ee11185b7048704ac06e423f848614dc11f4d03849a340c10c462f84e60c9211ec0ad047a05060a085b68c5b18b43174cf586560c7a679c571008933be01285938b26011266bc59501b9322666b80448d0f17f4198468382b618da334c09b005608ac33446818ade19fe2bd80668cef03f4173c51f05c10b7e16f84f905cd19be0f0866d99ea0d8a335c0351911002e02c800a8cd3014c677458d806a16322afc39d0abd154601b85508ccb094469d466382a235aa32dc1511a8d19660298d4e8caf0954679404980620122022c0310089011e0188046823b015408e41dd806a0772034c05300d1086602b8218823f015408f4363806e0d8a032c05300c90df602c837c86c300dc1b04365806e0d920f0c03503c103ae01980ea81d300cc074437b80b20dea033c05300cd194e33b86688c9319dc324462b8cee18aa2f2c6770bc918f633b863c8b971a0c2e545578cde155a2cac66f0b2918de33f8d428a9f19fc2a746138cfe195a2ffc67f0c2517f62ff85fc8be317fc2f845df8bfe177a2e7c5ff0b9d18d631b86348c5b18dc31646118c6e1842326c6630ca5192e331864a8c1f198c307463f8cc618fa2b0c6870ac11916343864c8c4b1a1c32245f38be61892318c6310cb516d631885b48b6719642d945538d02154a27ac66d09e918be33584f48ac3199427a440d8c5e) (ReplayFast.packedGroup 6 0x380c5724aef849e2bba735cdeb097d2bbe12a8aee9a1f042c68780449cc306940ee4e5f8426314a72dc49508911a6624a830f1c01186e72f80390c36022c03c803f007a00ec56f8b6f16a62d9c1d1815f07be2ddc72d8b5f07a639bc26d810507f21a645b54e5b807a2d9c01d8b5300722b7c0458079005e05dc08581190d26396c6c08b6a9cbf00fc01c8d3b95be34ec5b74699874600bc0af83df0d32396e050824f0c6e18142b68005008916360d5858c8583072c1608e079c32110267ec25519f934162838d05193d33de277844896f32f3c1b88bca8f3b00fc01c8af68c37186c01f8b6e8c372ddc67b861b1a76022c03c803d07a6387c5bc8b67088e11cc3ce4d3b86e22dca67bc03915bd339629285610ce100363038cf7190633ec00680ea975f01546724b6986f618542dc46b988161b72318ce75052e067a237c5d9058111ae23784f708d5186e121808b011201e401f803d00322dcc5b78b6707a612ec5bb83811c3e2dc45bc839d069e0974223861b08f608845b443c789a213541064243807e00545b7803f002a00e457b803b172e00f45f683c7078a021c084802501822ebc2b6856f0aea16642bd8cd50baa364c60e8e07167634ec35c8119048618c235cc015007200fc57b803b172e042435c4d3b807600fc5cb80c100722bdc0128109007a2fb403c8c0f049e34ec1404e07807200fc57b8025010e00640338659025604dc1118bcb191618c45fe8227181d2ebe01c803f15ee009401d8b9702120112592c1371bcd2c760958592910b22145d781331649221609b812d163913ce2158e4a87c313cc27683e08f7f392c29546b98d421abe35c852b0ce618ec35746b38a0214f2357c6af087610ac35947ad834a396a00ac3710072005457f4761861632fa36bc34f06f51aae0ab8e06860f0c1c17646a38bb20af21dfc42908750d460e58440802b0dc41df83c7010e01e401e803b007200bc00b8aeb15c22b7c3cb86ab002a152c35184870a720bdc17c85b702522b7457280290266019c0ab8884802b0dc401c87970d5600ec5708adf01820efc1e286a1005e1efc295867308f21eb431d84430dae0ffc1ec843b088206a41a8802d002a182c1b246d7807600e408c819308161b5a355c03900762b8456f80c115fa00f457583bf078e0f14350802f19d21aac3df87610d6a14ac08c867d02ee17f4198815d059e096c67346ab99d200f401c8aeb0d4600e401d8ae115be030404380791cbe0f641fc86ab033e05445734e5f8116021c20d4de79bce019a3cbc03900a6016456e838715f11aae302869907f21a4a351c25d049e2c042658af28d43021c03c86a50d461a8473083f707fa067c3cb86ed1d0611c4355479787fa397c3cb46298c7618a23b5ce8b0e651d863b083c50ed5398673083fd0d5139863518ce9810e01e4082819f0dd92e262ed8d208d430fdc3504b0780722bfa350c6a1160e2e2467480e51cd61cba674cb070ee12e2658380870d4601e43508105033e398404580870076106c5c440078026001c6744b07810e1a94045841b160d1a8e35185490d4a0ff435487971d01313617b829506991e5e23b8e830d511bb601d80391cf51a8e01d8c4d0a5a00f437682e505460b7c18186a50116021c1fb841b0d461de43b887431a3a1a243c6c5c705de1ce608d84048d471a8c01c837115f91bb635287390dda0dc401f803b0e7b2e5c0848b6e8ddb0fdc2a4872f0ee203943be878d05f214e439e870b0076398c2458b8d03961bb23c6c779020a021c03c803b03321b240be8b808e7b022401d8019059607543a186ed04361e141098b908e730fdc39c872f1d121dc239cc3f7189a1a9401f80390f1a0f143cb8e890e7a11c439c835d15ed1e5e23b87968f1b1ccc744878c9d170f1439e4e89807600e40728ae0989b3134742c5191c5d31362a48e811d092c1e01f8039160e3132740c6a5007214c474086a3160f0dc45834e8786e230b2742c72f1d0a00ec7178e8117393a1607287710a2e38ba741c6ad078a1ad26eacdd50f3d3a0604580870a2e106a73fc5091cdb125464746a58116021c73686a49cf739e473d8adf007600e473ec10715c139ee01d8e7900722b9a73cce79021604345a94e7996be04245c04c2382122e6a352c6a5020a022c03c803b18720f4c73885470a7239d46118b9d1cef042c5e84e75810e01e4739c19f05f20662738c08b00f2121c1e94e6f810e01e40cf819905f2022c26883d2984700e457e46b195fa2e740848b748d4b0fdc0458087007a106c5f986a10d4a021c045841b007e30e470f8c2d088e3102352c6a10116021c03c83fd0d6211c41e983f7083630e2350c3fd0d411a8e01f8c2c8d43022c04480871cd61a843528e2f0a2e106c1948c2306261a8a352c6a10116022404386a5064e0c3c6118e6d87ee106a735c089010e00f401d82df0a3238bc1924e69861e32bc733c32f1ccb17f43484e638032122c0eb47b585fe1ed2730c7790d5206043ad4e5f807e00ec01c8b9715ee042c5e546ab8d621aa41ae86aa9c3f022c03c8e1e9cbb15cc303837106c200240234e5b849e16322a8c55103bd32a60ab8159195139660d28e5784ba077a6a1c3c91a86188a72ac0ab009d394e1dc836a9ab309bc6ac4e5180fe01f425c463181720cec0ce461b86fa12ac318861a842f093410b44e7815a))) (q (ReplayFast.packedGroup 6 0x1542309c51f0a3a0db22dac49509222a5a16ec02305b9134e01c80ab18f512ce0d2825b03b912c627e84ab886e008204cc501013111ee2a584e4878f116472941b7836e324216ec0971bc60112141c06100760b740dc8020835f06bc0f7424389620244259423d892a14fc34585e50c920b44278844a847710a43cf84950f2108c628181a18852392c2934187888e395a0a0c1531985037e09b8b4c813332e429e407582a20294302401780a6016459640158c36005437681050072090c01d801715c20dc406f8c22802f0054674803d0072005430d810915d6041437680df15f601d457481a50132005430d81090f2e030437681050486021c03c8039005e06640958017071e0e1456e8af9013a019c1a78d4a81bf022c04380791ce218c41e94075802a33a400a861b02122c1c01c807515ba02741218099007a2bac060808900320cac00b848b070a086c57c81ff15e22bbc1a781a115e6089c2e9827e802f005437681051cea0a5c01e8039002a186c0848aeb0dda041401d8e750a720cfc00b4075807a00e400a861b02122bac3768105010e01e401d8074813300f401c80150c36042457586ed020a021c03c803b005200b456e8ae900eb08f41c5838f0a722bec0cf833f0a96005e16f8af5059e1daa00ac2430c3600ec01c80df15c2030404c8afb072e2c1c00a815f07be061c57981410072037c30d803b15c2030404c8afb04860e5c00a815f07be061c57980750b36335400b803900762b84060803d15d6021c03c80dd025606740cc833b07f20b7c57a82cf0e61061e01c803b15c200f4575824f01521e5c302401581be00e4121809915f600f401d80150d421e940c3873303b70b7c1818cc2830f1a843d2803900762b8401e8aeb059e330a03ac0df0072090c04c8afb0c3600ec57080c1007a2bac6c98695002a1a8466187a4802f037c01c809915f62c1c12183970c3600ec57080c1007a2bac0448087005e0464573869302a2029c74680170b3a364c33180eb15ea0b341aa818700ea16cc67a8188830f1a4c01c803b15c2030401e8aeb005e093c0ed8af30aae050601681ff15d1005e01c803b15c2054401e8aeb005e005c2d88cfb030e096c095812d1cde2bd204cc61b007200ec06f8ae1018200f45758243011601e4017838b15ba00a41c08af9073a0d3c1e9809915ce06842cd814102ae2b9473d83c68343014c01e803915d6022401780190af6154c74481a515e22ba410d8223046201a404d8af28283037c01c861b00762b8412180c10116021c07583d907be106c57e40998052014c06081511d0202642be85790b3a155c31b81db01d1037e121837101be025c0a08c3b07162d020a0c0df0142025c12183710282304c1c58b348283022c03c8d8101be027c04b824306e201e401f8b3f16f2068426984d90a7208ec0a041a1807e090c1b880df012e2cfc04f8b79011201e41c78341054201b40d041cf8b6a073a06fc61b004a011412183710c360094044803d007600bc00c856f0af6037c5fa8b9f187603041c0838b186a2d041a780691d12088c10d8c0481bf15bc14180df0c36090c1b8857b004a021c00b8387167e019c095813302522ef206fc61b04860dc401d8b9b018200f45f8856f19aa15b4012802f186601641a78e091d122f8c60080dd01be04ac15d8e8b1cc60e42141c2830ade15ec2b686130c360094121808b011201e401e803b00320e2c3528b8f16220f4c70f83810976136c5d0806917322e4c1d2844704a612ac23d822304362e42352c56f19aa022c03c83d309b6134430d80c1004a00f401c801901ba037c09582bb03420bdc2eac1d704090a0e2ea80390c3600ec08c86930ada16642b7824306e2009401e802f179e2e6c5f8866302a20304075835506b20a0c2a945d58072186c01d81190ade15ec1218371004a0e2c35685d5081e1a9435746ad97023a0458845d58072186c01d81190d2615b42cc8243018217545e8869582be0f7c07545d58c3603042b685990ade0094121803d005e196c331815106aa0f7c1ac855317e60a0e0ed8636848700fc617879d007e186c0128b1300762e5c08482831856028c060803d17da00e40178019048630b40af83990baa1a54607824f18be15b431b805700a62ff459d8205046e322a34ac79d0c3600ec01f8b97021203040128b13050630ac0518243185a057c1cc85d5010e01e419d8b1d0339175601d803f172e00f45f6802f05be307412d82cf0d2a339a2bacd250a55090e3ce861b007600fc5cb8109004a2c4c1418c2b081e090c356808b010e0fe420d4283807e022c043807907160f4c70f8b3b0976136c6188097008a303c129856f0aea15ec2ea8283065636825a6c22b00c92cde0af80e8962700fc5e58b4d0f3a027c30d8025007e00ec5898e8d166e2e5a5d1c1511a552c4e5a68b130f3a186c01d803f17460304086809f19dd2d3600b812b010e186c094812d007e2ee259bc1511a1d2c4e045807907a61e7430d803f007a0e2c5a68bed09b612ec086809f004a0224043803f007600bc022856d0ade15d42cc857b0baa3a045898b370cc619941278283059a33d45a14b4d87161e7430d810d013e009401f8b4d19e63a02746c42104853a0609b8e809d1701e411b85b69d13015c0d585529d0302640334e7b810e005c09e8128964b00a404c8b249cdf) (q (ReplayFast.packedGroup 6 0x33407d4f979f1e09cc6834f95818203aa7c9c26b04413e067c088fc9f230b94170817101f9176e2ed82bc9e9b142c7a64efd9dfa10227c7c27309710486090814502ca034a6e3c50d1b8d3e3618583308cef19dc16f4f8b96f22b9a729cc6d1ca6138a091c12308093e261098ca09ed314747bc84fc93bb3da44ee4f878616270a7c2ca310822289a7c1c025008d3e064be8213137d3dfe1f48c7e9efb0ac415980209ef30ad47bc4f57807a02247ab4f7b87e213f27bcc2b700413dde25c84e28a8714f42a18509147a0c2c53849dd94220c4c4ee4f75861615042e482f08317062c20d4f73947e127451e418b8246062c0a24f718a3e3dbe15b84fc81e7147c0794f6d80da0e424e2c30b061e27127b5c30b05d93da6187830b139d3d9e2f2868a9ecb14647b04f398a023ce27b1c07f011e067a7b0c2b705c1343e0c88d0e9943346c1858ca09ebf0a9c15289c69ebb067c0a14f5b962e32c27acc30b16393d5e01d8087064a0b7a7aac491191d3d4e18186d29ea30c3c1914e079c0e0af27a7cddf02891a8e0e586a285bb08ac16e4f4d8a122ad27a5c37909053d264ae81cb13753d1e1c781489e8b078c1724f43885611f27a0c04f04193cfe187832e9867123c6194f3d92c6072c4e04c7b8c7631ea79dc27b1ccd3ce6285850d13e13cde732853e9e6b0c3c3438d428ad7103c2b54f338532024a798c54b051a0d32797c51b096111b621b846c8d1f1a3c1f14e958a963a52796cd1d0ceb19d43454f2b84f6315421183349e5318f414f8f27857a13c421f4e1d83a60082631c52b18c637ba692c3311a4a316a238c51508e238ba32ece1d0cb93a4e18784911d253c4e0e58f129e4b046c0a24f2388ee38ba790c6110c813c7e6808dee9e3b1ab46518e8a965b2cb478dc42b08fd3c660e58e2c9e2f3c3c1974f15998a0afa2d1c5d90b453c4e1528dd4842f06ac10b4f1180fe106a787c5670bf53c362488dec9e17104462f4f098922350a783c50914f93c1613d84c09e073ba46f58cc088db07942364f0183020cd211ec50d04793bfe152850705a13bf61d9841a9c23016c0308077010a384277dc0150d513be61e883909def03f416f4ef5885e123c23f49678a0e14144b34e0b80ee02040cf8e0a9de705140a480ad033d3bc6130821a9ddf12443594eed82ee0d12775c5011cd9352e28e8d4a9a330a9468c4e679cce14fa6f6cded19613ba624a84be9dcf11b42348ee587720da2735ce6b19613b8e20880989dc311d42984edf88ea38c276ec27b078a154276dc23112b53b661e28ed78a1212542088c8e9dab072c769c5010d4732c4632867309e21a8a768c40b13513b3e20588ec9d9b0c3c68e4ecb881624ca648c0d702f63242764c51d1d8f10dc27e4ec58c7a10fa761c64908913b065328ebf881622f275ec1810fb53aee2178e9a9d73146c27e41c183ca10dc0e04eb7935a3ad6205888a8f5b02943d64eb3866239946574eb1861e31646f18671083e31746574eaf8a3a12c2756c17f1c6d3aae23b829b040d333e24e8e89199e380223dc48908f515962b285269be337c47224e8f84ea3a3a754ce89199e3a92753c19302953a9624e85090a79315e14f8c569d4702b42db4ea1882214f274fc51905c13a6e1ae8e9b0a513a7631286709d3719e432584489d3310a42818c649d2f0a742744e9585360d1a749ce671a8534de69b84e89d2314741724cbb99763162659c54719653a3e0bb83349a8b0a746a24cb38a3232ca746c1cb1d170a9415e4e89885e127423e4e81802a1cba737c2a51cdd39ee1d386849ceb09d41204c91861e3242737c1c305791a1e343869099770a9465d4e6384e6139272ecd21057e0a944e44e5b82fe05ec4244c0185ee3002237c46f0a51395e31e8dee9c9701840104ae595ca22d23ebc17f0fad387e33a85ec9c130bdc38d4e05860a37a23c4c0150f111d6e00a875a9bc70c3c6f44da184d6364e0b683249b03046c6d84d598b9215026a5c1eb05c134b669685289a871434187853e9a1f062c0494d0982360522672c42f0a063392650cca11ae933d61858cb1193235d2679cca30a7d33be24a832299d30c3c4b64cd581760f4a65cccbb0a5532462ed8c9e99170ed425a46758cea14aa63dc65f097d317e28484950a79313608b8198960f070c5834a998922127454c4ac18922127456045758aea0cd2237c46f0ce516160548584986b36c46508d1a98670d742244485885e12742424c2389220262607c30b147130061478248977316d454e4b4d89220c8a596c64d0d1a14fa58ec4951c012c4e0b1809288f70a5423d4b0784ea0922579c49501312bc61858d0c8e1700543854aef8a02319230cc61904912b960be882c8d93005436447b7878a130a3d2c16303390a4614882488f3b028c6a142578a1a1eda0acc15904ad037e05280de8f2f142472d47918146397210bc09b042d1dae01a8e048abf028c2af44d380b6134a3a6c02b1a111cce01a8e888e4b05a420d4665814a1992386c0291d011aee2a58c4c8d5f05c46ac446384e2118a356c30f195d196604b86588b9f014c02b86d50d76173c36746a58d261d32003c447000d1a4e02a80571b6119561db83e706d1173e6d681cb0b9e1952331c7110e1a121c39283c50e2e1c846d6864f0cbe18c624884be8c37197c2604551898637ac2954007800e) (ReplayFast.packedGroup 6 0x100a805c2ab05dd40260b781288b5705cc08041a7834e08942d5500797da0b3c60e48d791ae1f540c088b6a00b1fe420887f69de73bcc0b2814482d703340b54fd98166067a7a9c10100f6013a6b6c3b106dd20a620887cf905206040bf87ce905320a40be88b085ab00cc01a82d4989b395410246cb891235b2351c59d0aae0f547ca465382e2040230dc19305f236ea2a2c503093a14f223dc6530a81113e36584be87b722cc227853707b61a8c2a288dd0c3611ec46d461b853611dc6dd8e95041e059c0598c4c88f7235c29b8533092a11ec13a828f10da235446c8f530c3511ee1a38303163a1a3423d88d48a8b22cc22783db11aa121c46d85230a891a8e22784871166113c1ed86a29d573aac3694f538c9e3c6c10988a28d47236c76f88d50a8b237428085370a6632c43388c5d0a8a21b414783471ea623622a2c8dd196219cc2e385010d4622042a288a3112a3b0e1898d17198638be08d88cb881e10121edc8b3038623541ed88d71dbe23742808c65085623621edc5370a6614242148e3511b60a6c46c849d1d320d1c46e83031d8611dc65988811c5e225428b82a511960f6c15e4e35892a1e7c680863b0606197c71a4ec38a6e11dc71784f9058d3aae1818fd89c8308446ba4cc9860607641704b1f8c961a322a2c2f5058911ee214863f0875113e45985450ce619e4338863b0c96159c62e847b1dbe152446b850911aa10a458f844f11b6125458e879f09820c0c13a834705ee4012227cedf11ae152414d84771d56138471781d9091a145c22788c106ba232a58fc5450ce6235476f88d70c76070c3cf447b91aa22cc46e8501199221b4351888105ea11ec4518b1f196e225223dc47b11b6124446c4cc9916611ec46d85450cf20bdc14788d909223f722e1c1610632331a23dc5450ce617642e1886d1992220423d81c3200d11ee46e85c310da0bdc14d87791802090403582f70a961aec1a383031c820c8c1e7848d08f5332617b829b0a9607546ce8cc9068e0b140b3826b0651170e46e854b0a021a8c6e288808ac30a6c2a585c28a8b158446d8cb111ba3b7c46b88d5085212542a2827509821b2e724865e8a8b32c446e8edf11ae23542148ec30a8a4014365843d05ea190c45188810bbe346a802c86d03962204801c2f5059515862b08477200915862a2829b1d8621b465888dd2006083c6898fb28a8b402480588db200a0a6c2a588d7038611dc6598e2f09c2225428b848d1196235428484290d960bd44518881054e0c4c68d83db8bae31742f085610a8a0f6c169500ba012235c0e18495196223742a488d50f3e3404321863b0606177c32f84c104ea0d1c17a88a31a362202804cedf2009401e68d88a29d870bdc14788d51d86070c80286cb8d961de476f854911ae0d1c1a6830302ce340446d847709d213841398d149a032c74680879e9d87235414782f70492090465888dd1dbe152446b8347069a14242148303015a059c0cc83fb1196400c23b88db11822c7424a835d1d861a2a801cedf2005401665888dca0073a1462882068393072468d500183260d12663c0a90732331a7eec42b0c7e19347ee843c9fff342c177418b8a6a0fe40c54bad8a1a2eb46574ffd82c604a26a4c0311a913fee1ce834f06c10cfe061814f023d0ce619f83390a713fe67fd85f69fdf00ec01c8ff88d433f9c350877918b619c462e808b010e106c7f7877918b619c462e8015007a00ec68e830305be1cba7f7c03d08223fbc68e4ff38a162eb468e4fef9fe62fca7f6ce651f190f8e06083d707c539de5ce8e7715f93fae6138447183919b61d281a50cd93f9e00a877083b73fbc0ed84ff0a5219cc2e380151fd6046c7f38e8083b73fb47f7803d0076076a7fdc5c71fed3fe60c981189fd7022c7f58087083610127fbc2a705dd3fb63bc8feb1fd93fd620e84be9fe700ec1678b9c9fe3046c68b4fed802a3fb27f7cfeb0d431de400a87890d423fb620887709fd73fac28b87889fd7146c00a8781002a08c43be4fe98a9635fa7f3cd170e851de600a87789fcb13046f5cdeb0a4d3f8e27d84f705c93f8615385609fbf0aac18282d09fbb3c6c0e1821104813f6e244854b052a13827ecc275068d3f5e0df82208b7f06942df84b28477142411d40df8052037a3c8c3970f21196e083865a9fab0bf41654d9d85ea36ea269c17509a51d3604d874c99cf00cc6734ca9829e32a2335c2150cd50036019800c8cdb111c33681868cb705447ca400582161e441b88c830cb600440028d9c8d570154355428d851a3cc429b84e49a2b02ec68a4fd385fe31827e8c1c308810cce13d83329f9f035c65e4fcd84ce37f278acf151f1934de69b84de9f970c2c7334fc981ee0b927aec05d00b601dc0408f5c9f8f03c41724fc5854e0c2c2ed4ee78a3a07ac7734fc3861625d27e0cc7904153efe2d3856e9e9b14047a64fbd88c213f27ddc30b10093ee60ba83249f6f01f42ad4c9d893a10bc64e4cf3861633cc68d4fb58426373a7d9cbe5168208a46024e7d9cf22b9c73e8ade9f63084408d82f09f5f0ef46274fad844a0cba7d5c2251ae9389e0b38d6b033d2fe629a814a97bb2fe47138bdc9f5314d427048ff861e0c2c47f4fa786160bba7d2cf791c8d3e8e1d6841a9f4304942024f9f84c208727cec21305d905ae0b580fc9f3706c410f4f9982d6)))) (q (q (ReplayFast.packedGroup 6 0x26fa696c1811a5a39fa674ccb312da33a47594e7f830232c404c867b091a18d427183bd0849323e2338473191e11dc4df4c8f936e3304339863b077e26c2233c9bd1cfe26dc4cf89a913260f14647848d137a26a44c983c50e3e1c8c205888707f21ffc2338475137e330c65883030cf219ec2b386350986109413a817703020d144c350cba19625ea233c3f90a360f9c236846b004207ac828812508cd39fe4d48e7f21a30f144c950cf8556325a732c50b061617ac7328540a19b109c21d50cb862625b2864c3bb09693cce1448f32a18f1254284865ca18b125432e50c3860a402c0968de89bff0ebc6ff4d2d84ea34b26dac30b1b694306138820ca17f072c6ea50bda17a2b6424e8adaa17b124424a8ad6899f0ebc267466f874a111c33750bb885e1274225414182aa050285cc419024542de2148c5f163e1e5a63dc49118f6391232ec65d097d113e24a844e9a23015c68850b58172067a859c1d904ea081a087c0e5021d42c65e28b8f02162baa765c20504de07ba434cecb10d1329e65382d0a15f0c4c49050938606424a856c2ab0ccd410621486890d1618ec32490409e4f072c31d85d91e4d3e9e1858cb1198619f420f8fa6a1570c2c7a58cc29f4f17f47c64d39975a1a2434885d90b8e17f469c8d209e97103c20f84050236411a69ccf8d1a723e9a5aecb5d0ca113c62788f4aa153267c4c3897b214f0c2c68e501597b62f841678b8c9e630fac0b54d9784e605d480a90ad05f242a4853805d07763cc46cb50a9a15a42a4181848d215542a676f90a8a15b09cc7dc50ab86461e22854c3bb1f1d00161cb8004a14f05d41398d7d00ba405680a83249747042c5d1505187d616aa703c54720a113d6214850f09e933de1538e068c4b143c313862519ed429628784ef0899018e031822717b9408e23a9022a147124478d50a1942a0604502509f80ee02040ce509d84263bd284dc47f16aa0bb2757c2af1d5d168e17b84890a71043e06b810f0b46327a4e9c9c513a5426629c83410a99425e0b7840899473a2c6518d42a12b152c244829509d1424e10882ec9e2f05ec6da4f0f85fe0512079c2af01e50b1678b84c083ab0bec0ea82c4866709ec1998f0f098137ee03083b31bf542462998537068d423e5cd8b7302122bea846c2f90295372e643841a9a9707e41a242e39a960b8c17c908c85c70b8c6cc8dca85c705ac1ff851905c542368468e9508f142362a48e851d3e422e0fc83468d0b014c12682270d09113e214844e8b1b09542c65089817a31d2843c5011be10bae08d82eb08120de46675085814a1a121a5d0191a2e08641a5811ea107084c80c4f4f9e9e046235cc6b90ef13db62458f6c89ef13ec27b82e0a0f70e640b086369bff09cc6ff4ce185f20a5a403c0a520f519a6403830f062620522d6c1370cd115fe06082cf0b7d00261cc809d023e16b4670861d0afe0dec00480669b13029c6c4508185ea32da83fc62307910a061268280a0fb0dc4024507b84a633ea146c54b051941e605d84c9075e0f4a83bc11301f9119e23380d288cb0b3c0ee445f88be119427e4fbd88ba3ef22cfc1550b3d41d61cd825f19f541ce0898cf0801b00341b05071888612da267c4cf07a536fe0518d489a5f05c408144dd817213722c2c4bd0b09303e06784fc8b3f0e6469740138022004c075859f03bd2d5e0a982510c6d0126051804885030894140458d80ae163222bcdbf1fed114622b8450941b28345ab49d9981e29b24e5c9dd120208c4489c91313ae0c4c5054913861e0c2c4e4490193b20c3c18589ca87db0fb427e48ff91fe24041898912a0df06bc107506d93aa0c4c504506b8182339a834d055048d419e0b680d2a0cb18140068fbb80220d82403cfbb100d418e4b48907039627ca830cd230661417e185830f138d3e1e1878f869e0f142c783505d86161d1a82dc1eb04192d8600e81d720aa2d8264ccc591932314a82ac01d20a92d8617f8b60a0b302a40d3505785fa384a587cb0f0d59415614981d6a0a7016c02f85330a6a091a828c29309c1119e27c84fb08cd2d8602d805f16c13c560848b6c910b0a9c78a412f910a04ba6e2c54b1b89413e0418081064936a617b8da8a09b376c6368390a09707ac1498473040d3f560ea8fd4a09312246eb5009881240242014f3787220de46ec42bf83261ed2154c30b1e6e3e3206ac2a901aa0afa823c30b1ff33fe47c650458466344a821cd290cb141063cf844b03860764102503f8182057c07541ad834a06b415e4cd399a610ea81ec24f03bd40ee2b7857b0e1940e61cb83c8a06f05747ca50359006072c42c5033861e2eb2818c0af029534562578d14a05f1474174502d854e084c1794f1f9e3e1b4a815cbf5173e0b3c6124e75860a314c19782111ce940a613a8fdca04f0f9c63e5025814234fa7e6c3bb1f99408e28c8530a0433de47574ae3806200cc01b8ae28cd30cb412886688d1f142c3478540a0330c4c15582ec9633069c78d4a0d941a406458c501f8b7215ec3a64a0d826e2c624ecca0d06262762003c3a5000d407604b8048a03709b41104b6387560dba5adc1eb040d2c3e7328e36825f2c3c5b1812f16b52c66590812d163140660998baa9bd737ac2615017819203aa80ac2f9028d404e0df821a84ff089c126827ea0230d3c1ce8362a01f008c023500d86f2) (q (ReplayFast.packedGroup 6 0xbfc1fb82870a3e0a7c2378dff0816223a20bc2f705f60bfc1fb82870a3e0a7c22f841713aa282222fc2f705f60bfc1fb82870a3e387c14f4417882e228c6ff8894882f3d7c82f8417138e32441fc881a882f105c69088850bae04c47ff4417827204d4823429f853e26b446e8a6513f23244727429f9d6a3afc1ec840b08be3d2c4564287853e0fdc17b82ff050e105c760445f915a222c69c889c882f0bec17f83f7191e1014207840917520f6466c83f90d72105c4d688dd10a2035c45b441786f2102c44588ed1a723aa444e88e90fae392c7bc80d2850f105c14382f705fe117c237c40b113d117e20b8287053e0bdc17f8cd908161b24202840f175237fc4478f791f4a213406984aa882f0a1c28082f705fe0bec4598a0919d2260a143c29f080a103c17d8287082e33b44bb4417850e0bfc17d8fa7081621ea143c29f080a106420b840f08120de417f8ba908be102c85586c3114e22a404c848d092222ac239828688bf0a7c202840f19da0a7c202840f08be417c661445f853e101420782ff08120de45168ea91456228c28083f91036035c04c846f0922070c8258a2e853f046c22f840f053e140417b82ff05f621f4205867511022824674c2a707f23f3c415467585ee0bec33a8ce8910314047218e071be228b243ec87d1102228c4598e438ec21724669487d8a0221f445a8df1117121f643e887b133e0fe43e2487d8a0242ac4528df111510a7e17f811b07ee0bdc17d83f9191e3b0475b830b1fee411c2f6829f1a4204e475e88dc88bf0bfc6cc8e4310fa0fd401f8ba91ef2117a710c40b1149323e518840b115921f617f811b07ee0bec6478eb710fa387e4b48dff12ed21f617f82fb05ee21f2647c2f705fe0fdc7108e1f14722af46478f4b14d9387e70f8e079452381c52e4e219c4239dc73f8e9ba10e28b273fce0713ab37fc4ea4e7794ca28c446e904702f6393e1fc88509c430f642058e1f115a227445e8f4b1a71387e2058e1f0a0e14a433985c70816345c758889e9c3f2234703888e9c1b0c14805487d881621ec7d3887c850f14d429b8286992b317470041299b2a325409448a791523aa445348b782f62212143c28709c1213645c884d116d381e70f8cd29bff14341898cc30a52103c33984050b8e3fc269cc305055634e4356445f88be0b926f0cb6d1792041c5ca4ddf81822c926e5c1f904d208fa426c49d013111960d2901f08c9119e2338a6111b205ec4264d2f909e20cc0bf87d89a5b070c5784cef825a3e32676c30b198533a64bb8761130533661f58d990809323e4728abd14da323c4ff4cd386163fda62dc4f91fad312e0678d2e98930fe463e8369076e100a5d2c3131a3926fe1898cae937b10ac66949b781e240824d8c0bb1bfd26a628490ba933f06046da499388ee381a232c25b08c9261e2858ea084ff026c13f46d7873a1b5a267c0bd099d168e2a585a292f70594839496d82ca41da443c1b503ad1b2e04b900e852b0a5436546b38046407219fc12d067d150e35985429063141474d47ff813633b23ebc2b51d911c8e63e855907211c86837820c8e3f055c80b468f82da378219bc337067a14e2337c25d0cdd119e233817d030222e2233c7d710610b8e078811882831a3c3ff82e3028226fc4d48cb10ce23174233468f85c605044df89a9130e0604295867d0bfa3e344bd42e38282261c4d483fd0ffe06041fb872083db1044647414183da267c4d4841105c626fc66190cb19d226f417189bf135207b44cf8411013212544db850b02821c7c391840b110e3e8481042e387fa1ffc0f6899f0a1626a420881410e3e1c8c08289b112da3a145d289930d1e0c0c2028f7905c5264e07081ed133e142c4d48411028233a44de8993078a100c1bf8c4b18712e9608281ed133e142c4d48411028233a44de8403080a0dfc0b5836913260f146258ba507ba3122625c3d3016e02ec73b49b183da267c28589a90822050416684051bbe38820f6c1ed07ee26fc76888870e3e1c8c4d88cb10ce6171c4bd8fa1080a046c68b896d1ef23cba38ec2f9053206541a641ed936e0fdc4df8ed1110e33a44de871f0e4626c467783031b36048c0f68f33068907b61fb81ed137d12660728498836306c480d41ed83da1c744de49b1881e14040a0471d99d2261c4d4897b19620c2c3388e4f18ba1ffc233c3f9215107b64d4840b110e1c742078405027a100c1c28539136231e4391871f1f4200841bf812308ce12ec29190990a9a140478181951be626dc04981c303da081238ec4671352102c443871f0e4614047758141136e3e84255897b1ed2095c4b64467a1a226a20a0c46702821c744de8ce913521ffc1ec898703021c864c389a912f63fb4854471d88ce05041ec83ff132626a41e287ff07b21c7420d83bb076e0eb462589b71dbe261c7b18181179d1c764c989a9078a12ec03d816902ea31d45e789a9030205f44c388870a920be41a4449b82d2372a24cc31305563fca0a0c9931a5a26f4082846713521c74390814107fa26fa0a0c3c51e5a316c04c867b0932126c20586350aa21094052814119b135fe17f90489a5b119c4d48ed1110e0ff44bd89bf1e5a0c0c18589870a960be47064467933e119c1fc87fe991f05fc587446788ce323c674c54b1352102c6bf82f9110d323e64784671352261c0c08d2d19d2) (ReplayFast.packedGroup 6 0x376464b4739862631746858739195d3a060728ff29bb3178c5d685c70e73103c39c900a9ab339c450f8aa113d22a54189850d1bb235642044dd986f2376454f4e7f9ce2293c17e8a1f13d20c4c28685e902ee052c0a283871ab3046c2018d17081e35622f4cb0f1c5e17a273bc1771e1d39ce10990a29ce339cc6ff8e709ce739c4739908713cd39ce6ff89e29ce3285c8438a1a8b1b195c77f425786260aac2808f5118b2381433986710cfa095c0aa85c70bc217f41d3901905a217ac052858c810f12440434e639f0e27447c383131409395e0df821e915f102c4574e4f881620da725c2131e35043e0be810e9c8703945cf46458c72191478d4e3f88162a32715c8af0816291270fc89108162782450c8a10816285270ec2131b4d381e06980209bfb27545464dfb82ca04026e2c2a71e3136ae74581c31ac5368e33e81c30bfa358a6bec1cb19ed359672b85ec9ac71ed474783269ac3318c0a04d538372081268acd15132d022617f80889a8b082c1038d39816a013a692c16b1de534560e5893c981f0a6460749d58816232200ac01513a926c600a89b08d1f00543474d0f802a351267cc0151bf512ae00a84aa99d300547974ce3802a3aba619c0151ed1303e00a8d609713005468a428d802a0a324c9c0151f991e2600a8d0e8f0f0054725477d802a3df23bcc0151ef11d0e00a8e1c896300542584731802a354a397c0151bf91c2e00a8da28ddb00546b246cd802a35f2049c0150125008600a80208d6b07fc27246a982f6035c5c446a19dbe2a3a34bc21104ea38e22c4c2ab1c1a0c145918ca906620324098811f0b4a10321e1c2f90df5076e6598902817b32cc4e1408b89163822044c48b00da091a043c5672052130203cc06d029100fe2448992807702bc15040398cbe3c12017cc0f01f90056017801507ee3f9a017c3d90d4100662178c32802b1e2400c808905361b3413a80150d6a1aa47418550802b005400c8089005e0cec376402f807600e4017803d913e2e52017c789007600f416f872f0a0e0064044829b0f0e022c05e8275007e00e40178b97171e2b845cd825b0146001c7f2402f8d9a1de401d803d05be1cbc1ff83d90d2e0064044829b0f0e022c05e803f007200bc80380e3059e2bac5f880a30786162418887428033006404387888033022417a80190112022c03c83d31ce20a5a043c03d0072005438582050e86070c7ad4019807e00f401d80390f121a841fc877d03b60fd41028731010e01e400c8e730332075c0368f6d080205223bec08905ea0b2c0e19081002a1cbc3be85071be5329e5738afd08422bea62dc4871b892dfe011879c964f016402a8b7e96370c147d68c528f0b0bfc12047718a061dc23c0c293064d1dc62478fe48eb709d4193c2ff00da122c124407180e2011a044c75b01121e2400a803d00760c9c16f83030e6205dc3c083f90ee11e06398808700f2067a3b8cd250ee11cc601d80390e610c9e00a872f01121e243ad803b00720c9c0bb8731823239f477d4327802a38143a140899eae022423b8e8101121d6c01c850d002a1e1c3be83271a861a342b384c104ea11d48208780864f12443c240898112021c19380150e5e00f401d902a8d9b0fe435046b985ea37048018ba9196e0acc0e183fd07f238747f787790d721cc42928b1b0d991cc628285070e612c6e339863b08811b3620586cc84d709ac62d4b17891a328a249c493078212fa589cab9042628a2560c2690481275602e8b12936f26dc59f80a9166926de04d809d182516065a0813717a50e561fc804e801f0894593400da0ca003c0064069872a0f242c08068916f00dc1d28cf887370e6c25e83cc9167149c339864f1fca089423f48a79576104455645fb86ba04ba12ac1ab04aa086219fc33f1f7e17ea44fcf1515e9223e17d8e2a911b2b045624885836e332c170468380aa1a0a440c16d1b2921f6050803104a60e9467146df80f6023c1e946dd962e149236dccc11b563bd220cc12708321012343c39b0b0917ee012809f021a011227ac057049a33ea05ec0bd07a511363438b1c847f16dc1c8418385fe0a1c46982f7117a22b446e81830d22429a0c1c2ff03060bdc45e85fd06620c2c45641ad856e359a0c1c2ff050e234c0c188e90a1e08fc2fc86490bee17642fe82f7117a23740c082fb111622b415386db0dbe2324472835d085213d422683d507ae348468d81ad005a353a0c1c23f0bf60bfc46e82fb111622b4472888111de22140e68182847f0bfc46e887d11020bfc17d888b05ee22f445688e511de06043ed88850386073436e832f030617bc11f46dd8dba1b841818305113a07ac7bc89b7205d08fe13a832d1fee35d408d821108120e1c11f418385fe0bdc45e828711a6159c3078181030605e436d86df0846130c464827906e60ddc1ac8ce2910b0a9c71688ec91030bfc47288dd0dba1b8414388d30a6a14dc239829309c213a424684ad095e0f44285841111da024c2158e3f06f2425c201487d85fe23a417f88dd050e234c464842311ca10a46278f21087521ee6538330909b102c3fc46c984220bc22f4c3050bd23832361c305195919d602d823e88df0c941328e6288bf2c6c370441781ee034a14fcd6306160c4c447428785ee0bfc1fb82fb050e147c14f841708be102c7d38eb11119117e20b82f705f6))) (q (q (ReplayFast.packedGroup 6 0x69e35c85070a4a19f42fe86730bb2069c45a84f3050a220c3fd817b1c6d0a1624582870a463a2c0e18291009e066c3e98bd3066a313413a851b050a3f5c1204c4d989a11e245ac1a70a0e149433e85fd0ce6176427988b511d61fea45ac8eb134a060434bce0512f113ce2838df0834f141c29286730c76069c2798e45105913ce28385250ce6176427989851c2a22d20d3c6b90d2e141c29286730bb218ec70586b9050e0c9c0d382751be23c3453541a78526122423981a68d2f0a1c28385250ce6176431d8e5b1bd21a5c7228a669cb73134705c1c31bde3af44c24de99c8a29aa626c293091231326e0c26303dd21e643c840b12d1367672289d69b1339143b84d1593de255224fc8b1081629421afc42f093e0d7c2244a5f82fa297a628c40b15491dc649f8e5f14451a5e36d86970ee13136120824918a23132625c5250cfa17f433985d9111e04866d5814081ff03fc08080cf02412d5e20589f491b71f9c72f881c917722ec0c088da95cb0d7461747d38fa6396c5728a5c969b121c77c439b81520e6a002c09f00091a8e2a48da88d0b0b5c62540cb81961a8a2bfc0350afd16fe01a85be8137026c342468784a61a1a031c27500c52b160528b56958305546c4400982b60022003c25d000d0066287801893df2c6c51a48ffa10e0502475cd6303863af2216c42d08751f4e45a87d30302235246cc63b1c89225e40780d7112d23460278284919722644688ecd11b10a160f4828504090a46245806b052108861248247050a0882163d01b08d5021e65880870cf1063e447818e834f2b0472a8248831f063c840818f034e232c157851d03d60b84172817108e60c946938ea8831f069c16388eb08e60bd40c78e9491d7069c163847308860fe45d485010a4a19cc31d8fcf11d623fc7b848eb8a021494338832113de23ac39c9087141d27be28085250ce2317477589131f4a3b347d548ff8efa3f4416448eb861e3092163c1a7058e0bd46ce8e9502ce3a5414d84731e290b1e16386b98a460ffa163cba91c16069c28d8d9b19b21df4243847309fa10dc1638e07004214d40938d0f09d23aa477f42cb9f3e081a159c9131bd1069e0d386b90596232c0d3c2cb21020b2c157851d03d60b8418181a7056632dc68a82fd0a021494339863b219a29ac42b8f1711c50b2e5d481a70a02149433985c70596102c7e788ab11d6226c84188748597253c56289f7210628ba0d3c1a705961ae4465c51d03d60abc170904f19c50b2e0d39081055e14740f582e105ca0c0c159816b1196330a159c2af0a3a07ac17082e502e20c946e1808304af0abc28e81eb05ca03dc3a141a788860acc16586b9034e1404292867d0bfa19c462e8257139a27d44ed90a713dd0b2e29182b307fd09f645c840b14c1095e12b8a6114ae2e94507425784ae3ac479f8918834f32c4339864f0a022d342488f0d122623fc78d827d1bea09ec10981a68567402c5d4901d05ea370415982caa03b407429586730c7643343be8eb8a03b244c5a68f689c170bf47058fcea02f1df4164500f881621ca62ac5070a4a19e42b38f3318aa0f1451442cb8e860b2a805d0571f9d218e431840b120d3cfe13d8f3e9d570c2c5a647358922197c3448eab09811b06360840b0e69401e7b386d2a00712444c34eeb9dd62a8a7ffc84908161f4a7a8c8a5081628a27a7c2f903263d3a3dcc49d1ea11ebe3dc8dad0f5d3fce080865302ca0d227f8c40b109d3fbe441840b13493f9e407830f10593af668d8e8b13910cfe5db8af517920cfc5b64ac195820822138c7390bad06be14d820f041a06bc138826f1d793f6e0a081cb1976346c4e64fcf85fa3f363be82c69cdf39bc1934fc79dde3abc6de4fbf95a227f44ab8a371e6629aa7d6ce55041137a66f48fa4933f275c4f9880f133e27227d5c92914d229745298a0b1a3a17248414de99bd2095c0c0881c9f5324a4534821314153e9652e825714513df64948a692106282a7bcc8b51d6223527b8c897081627ca7b4cab9081623827abc4e103e2137c2ac846a9e97049c2044f2f861e3d447978cc29e67084c64c4f2f894a316433e85fd1ea20e9c6f18f3f1e4305548424f1586523aa603e81e91e81063e1908d9d031e0ca42578ea886cf12b41b3846a9c9b01fc15047898f12052a240c213205a39342404f11881e3e82787ceaf1d113c164bb830b13053c0e07b82e88c5f235c0bd817f109505b60b6862e9ca73f6c84a89b10ac131b66ed8c6d1ca60a74149823e9dff0f441e780929df701fc047819c9deb32c433e85fd0ce6171c1858f5b1f5617aa779cc931ee13bae20588cc9da3102c4414ec98816233a753c2f91d4d3b0e555893f144640b44cd4ebf831a0d2275ec54b2122138275ac07b1e213ace29b8fa89af735ec2354eaf881e4032671c51d03d6338c750c2b71f8d331668d8cc50bd539fe18583229ab33cb45294d159ede3e424f4c1c301111d6e0e1875a93ab3a846fe8d591bfe3a8454689d51d422a345278a1f13d22a5473f89970bd2107c7348f1d04ea070c1938d149d53121c6e44ea1942a3a8465886730b8e3b0c4504ea1942a387a747c5bb19f9285650a8d591bff0be47f44a159d1e37fc7318e8f140a28547968a1307f2205c8508de89d1f398c4e189d113c2267c796880907f2277a741c2131659376607282ab0626) (ReplayFast.packedGroup 6 0xfdc21c836d09fa04bc1fe84ff0a5a066c46a819b088218e462e8bd708ce1b4c2a0853f083e2232199c80705f627340e982f5019214dc70882c303860bf43a1833307fe244c703811b115a17b42f8863d0d2211047a88eeb13fe2e9455e48ad819222b42058951146227e48418ac6915b23b445688bd1f6a21da489c0ef1b322192199c0c913ba0c841fc8cd90336378419944c79472084c4ac412f853e398c4898901098e1e7c1fb83fd0c8224b40cd86690c220d741ba8e791f320404097807b0b6d273640382c90a6e38443be47679df6335221ec42908921d9c21e49c59ec61c924cfcb1f1639259e03e807f096d131e489896713b9131626384c492cf14046f9492d93a60c4c4e28a0691d72c0c6238371188923961078dc104151ad635a84de88bf427c22f48db998622ca0bdc17d02f6299246ac7d317912146428817f1069232e5618411156922e61908c25116b03244ee48b38fb6102c428410b821619a2199c6690192217c3f787db10c2214441a849102fe0cca43ec0911c9921e6046807b054121ce317882e90cb3bf42024863957a102c472410b95fe2f4c0858b9e90630f1421242f585ea201e5d48fcc87db01dc0408198879f114c1f6427389d213841e883cf04e635c483380928f73143432e46fd82ce0ca235dc6fd0d751da63b48aea8e2b11c423b87148ee32a645dc476997da0dc45f847159d0a06ba37ece171ca51be604b809f16411b0e72787cc8d8301f404681988d7300940118b0a8d2f3b2c1a3465d8922197232bc1a5203e40f22e2c3df186116a657f8c3b06e230ba2c4c4791885141e0488d068a0b05d46c78091065113ce7438c3889273b3c563440d990e33521afc5151dc10cd674e8526860f140424888b285ab10342ff837a82431224090427d864e02241308fd684333a247578ea48393049401041aba14e28ca0d3c5051d7504c610a830682430a4c0f584731f5a0922065ccd319de3482064c0c910c60324065900b1ee21b042158aef0efa070c16440cb82620324090852b0ce61b0c09581050196171c2ec88d912d624244e48e5d205a072410980c31aea037418488da82630324090852b0ce618ec35c83350a5619f42fe86730bb204c428283f91ac6259c4f581c31da504c66f881a6819718ec6ce40c986be09f40d580cb1ed2141c293867d0bfa19c42f086730b8e219415583051c1a314c7ef833105a632a409880c910e6047c58d85a91d323a3a065d00b024204140d5827d06be050465d85070a4e19f42fe86730b8e345428385270ce6171c33885e1054a32f465d802d05aa3b540e386fd123a0c147068c531fbe15941698ca9049a086432b85c50852032c7f0435f835629841af840b11710d7e0d58a6906be1da47e7435f835609f44968ed5028109f644781ab06be048413e849302820a9428385270ce6171c65e90c30f71124e1fc85070a4e19c462e88ca86bf06ac2838c4b035629840d5835f14e6141c29286730bb23f545258141078a37ac13a8e6e86bf06ac7ea87811a320502123c05f00b6091a0d5c1ab07f20482186c48900be016c8348244835722d40d5830d09e6223c7a88f3319362522186d00b035713cc45a81ab061a141c29386710bc219e42b3864b0ce6171c7df87711ce2124c62a80190df2252447b891b078a0a9465d8e051fbe154407387ac861b22d4279830d134a3b443da81770d2d0c3645a8121035613cc08288791ce2141c29386730bb2327c65d802d054a19f42fe86710bc219e42b3860f0b8e3bac073830d0b123d42186c40b11c61b3c1e2855106e612fc43e837681cf0c3407382d2835706ac45a90871fde141c29386730bb2327c1af88d50272378a1afc40b1ef106ae45a85070e2a149c33985c70a4628543388c5d0c76362427988eb0356110c7668fa483570484082835f1e6606ac47b435f8a0e149c3388c5d1d9a28a20d5ccbb0a0e149c33985d9193e00b433885e1054a0b5433c864b0b8e1a4c79983051c1a381464c8fdf12a62c8c65481ab085e20c4672835f0196201a475c5070a4e19f42fe8913065d1c5625d82230e2a070c3c047158a0e32ec6fa87170e2a3cba46dcd790b211ede13a87b6916b141c29286730c7622d47228a5c916b13cc4898d5890f3141c293867d0bfa19cc2ec8daa8db31e8c20586d8850b05ec45d412182420a14431c9db13ea3e9c4e646c39ee2218c76a88788d7339147b8451b8426127478d4335a10e275a142c121210e267a0d3c8eb12d506861288cc68243069c0d083352016146c0d081a70a0e149433985c70242063c1428e0d1c0a046c73b41218342069c28385250cfa17f433985d9024106860d3827d034e0684534892d0a0e149433985d90d863f6a0d0c1a70a0e1ae4534818f034229ba398c63b077d1ae60d38141034e1ae414385070a4a19cc2ec8a0f1a36070c1938089052242e46cd873090cb22a43dcc40b14591b0e0c78a6f046229a228dc507034e149433e85fd0ce6171c2ec8141054a0af428d86c31d1a27ba361c94d0fd61b0c48e451b828224b47468a68866b119c6f14285946a08c451d41a7850a069a159c40b10c90a161428c590ce618ec72287b905650a16283888f0509069e0d383350a0e149433e85fd0ce6171c84388db0a3628a44898cac8a373ccc1828cad12910cd628382858a4a19cc2e384f31ef9)) (q (ReplayFast.packedGroup 6 0x236e59d8add06e22cfa453c031006e2bda1d2c3a7074a30b243cc87911de0c5c1ff804f00f635ac4534879862e23bc1ff89130a321e2443c82ff1a4a0b7c7f18f6f194a110243cccb311b621e2489c31711de244c1ff4879840a21e469388a6922714641d782df05ca22046528404921b05746a444f389e62bf2480c53517f205240b18fd891df0ffc28c81eb03c610e43bc84fc85973e6c16547b78a0212547f2431da06a1fba18bc12907fd095e1bc8e3a825314643c48549062e146476f8257063a04a2171c2e3004118be3db862e91db058c85a48998a3e2262472ca8506ba2ada20bc2b7082d1076774841d18bd120665886730c9e171c6118491081e1202317ccb10cf618d4661862f1061236e28c83f70f12075a46ac6911a3922b6205811e9153267c4d44899856e3f2207cc0f902d23732094c12910c9095e1fb88990a321e247428edf08720ebc12b82df08be352a44cc54911320be4742908b114d0d3629985370699126e7a6854088bf126c22f48a79eca3bda18bc8990392219218ac315062e331a44cc2f9063a3afa17dc1cb05f5223e1e28c7a875f05ac1d7464791b2191a446c411216d2146105811505bd201e0f58e908fb70a84639903080bf017c02d82448973023404784b88f871f5c01040f181e206b43d281188ceb017c33a4789803e0ad40f18f908efb090413482048e87171c2f047219ab64042359cd290d651b8608b87b48db7191406446b595fe09545a04645803a16322fdc6d311b21a222dec5bd0691163632285fb0b1a122c2808341064e070c6f946458bf61ed42c6c52b0ce618ec72281411e4e24742c6890c8c7b0e3c75345e19e4a3fda2c6ccb10ce2178433985c70a020c4c6f882310b1a35d22fdc5011be232c433885fb16ae102c39c8a2c8c5f0c0c77645fb996219c445487391131167e3cf8c950c7115fe339867d0bb2171c2fe80ca8a870a6c2398b5a8a43384c3c444df803a351a263c02d0afd12b6053859e88cf0cac31741f583ea372a22fc16308090d4670c835088bb2ea461944418f0e100a034c09d00d110f617c81930699095e12b84fc86cf0d1408882de84af36544324255a086360a0eac92d1cc60d7448041d3983a30841b88af4830f069480f8186832f357467f825481e719146f7406f98fe362a00ec36707ee0bd40e9836700de0abc0f58e9101f203cc0ea801d1ba2370c12b80770dc21c0c3ac87bd032e2c221b3c1d305ea01bc157851d03d60b848278ce3055e3a4428e82e102e208fe0b5886483a708fc0378519196632dc29b8e1103a50d7e77f84e884e721dc2058950847f08fc1af806e847f09cc03781d5047e0ffa139c06f04e60d7e28f82af06bd09ce03781d51b863e6c0e1801d217a090c17a847918160ccc7a682730c7231742a1853f081e0d9c8068e3a883301dc02743af880a05cc43242fb86ba10f20e9c2af1b86074c17d436794ea0c2c51f435f9b86074c6c54333898e2b4a0f8c1f111dd09ce21f8def08522b5a00ec88f0039063e013907c803b063c03782af04e60ccc00e84391c8d0cce6e18ef30e8509ce29183ff00de0ccc11fcba91b8632dc29a8dd1090e0abc17a874301e2359c11f83d10f4a04640f981fd040209cc16f423f890e1ad4728823f0f4a0ed408c82011a6d0cfe6c98fb9080908ee6808cc904750cce0c7833303a6070c0378dd105ea0abc6c584ff0a3e149433986710c7631742208f511ed20cfc5358a671f521b6a19fc7611d56229a199cdc300dd0bee27e8c9300410b265198eab15990b1e7f887d885871f9420587c28563417c836417b82f60ac40c088dc856320d40bd88bc853f4164260422184d20b1a0f8c40b159106762458220825f217c2488860821721443ed40ef9bf22d8c26f40839f3e3aca037c06f07fa201c29b833305ea0bf429a80ef02160b2410081fd09c213a41d7819d025e020c25c412f80de201c1fc819d0a6e03bc17a82fd02160b2410081c305f6344c391810506421d0c05f8117025e10620cec8070a6e14d419980ef05ea0bf408582c9040207f4274838109c20c8425780c913ba117c3a18f4b1dfd042e190819d0ef903be17a880700de0fe417e80ef0a42042c3be835e824f23341ae88de82172d6484f811881df201c29b806f07f20ccc17a832105fa14d423980c913ba117c3be82c90e863d5c2568fbd041a343c07780d3824e034a037c33303e20bd4403832105fa14d429b833f08ee32d428b82c318da066c1b38ba9056201bc3a1810b053e0c840cd80bf08332dec5a38b2517ad0a7e0cd84671bc1042e14f8e631202042c4968f990bf50d7e27e82c9036a10e219fc2f5100e0ccc0f8832105f60bf429a853703360d7c1618c6d0562070c097833e86bf0d7c027820100ee405a1afc2f5100e07c44e582fd03360c8419fc33f1396236c207840306f203241af42b185920ac4472433f9bc23e6419f436789c24304390419d8192017402d807701022774370819d16190d7e42f8ccf10b907c61998473100e14d429b81f1058731ac74b804e83e3201c17a82fd06420ccc064853506be277422f83ff08e614dc31e81d30586008475c841903e2138422e820c83e311cc0f883671a1d18f6403853506be0bd417e83210192277422f901688cf3e64828840486670bd440382fb05fa14d44e681c303a60b0c199835f0642) (ReplayFast.packedGroup 6 0x37fc56c8acf1536223c56b41e191d2102c56141df803a26ea0c5cc410b8a2e8208ec4890f0901ce4c189ab04f623d2003c1930536001c8448073023a07fc0fc82031f162f0c57381df17890476039819317a501ce00e829b051e064c8448073040607dc0fe82f9022a04741a488510a9230ec81589eb17c901ce039811d8c7a0cda039c29b000e4224082812b065601cc1c983b707760474018809f0316054c0c28d2b0b5e000c31b825f0095062e08e8073076e0a6c003908908a6308208ecaf500e60edc19589ef000e0a6c84483bb0316029c082812b02a633342d788a716022be408e8da483170a6c8448afa823b097412f8aed03f223aa025cc3d16020dc4618400785320a6c63a804b000e064c573820317a5012e003804b023a195457b411d8096080c61783b7023a05d47078c0e823b0edc039c19305f2062a025c04b000e0414095828905360cac1a790c90232404403986070c1216cc668811d199a054c0a888d715e9046608c820303ee07f45f28bf50cda310a08ccb01088e2bfc0fc8aea80e70a6c144804b21920d3c003810502560cac80886070c1216cc6688073023a33340a888d702322b8208ecafb187a07dc0fe8bf11cb22f8a039c105059a01cc6668afb187a07dc3378bf080e70b34039815103c2047446bc20313bd047657082d915d504661f58f4e8097001c4f78d84800f27bc0c9810502560a64144832b008204644fa804b0ae616cc46b818502a6053c08e8bbb183e01746c386cd076e30dc1f58c29000e3d3c16c8bee823b04140c9811d13ea012c2b985b3065604ac46b818502a615b42ff8cdd02320a3c36b804107d63d3c166841b076e307416c8ccb17da35745fe48d7820a064c08e89f5009615bc2bd812b1bca235c50983bb181e016c5904a1383262f5246bc12b020a064c08e89f5009615bc2bd8de511ae2f2c59083b700b6303a46bc193000e2f140fc8bd28233064c0208118823b27bc0c9810502560cac047814d02ea05bc0b9865513ea012c2b985b3030a2f24195804b0ae616cc0c2856d0c0215c40188289053604745c28b27170e2e0c83a901120e22e2a08ec32b009615cc2d981850ada16942cc857117962f345d588d719be0c4408e49f5813e028c5e749ef83260be403083b3181e05d40c5c18b069127ae831858d078a27744f1458d940616344fe49df822a2e7a4cac0210ef23d124c5c47916ed24ee0e190b284f32a4c13c8aa10a0237c454e493187f2004a41fc3030d4509e613c83fd107d09e613c893114390b4628682d11ece32ba498c93112760a9c5498f19153924c6545808b149a06043b988bf87ee004a3b9cfed214d09e600e8994802709e40098a7a8e670c4c84d401394261ccc00981cb1f1229fa009c01314fa284c39988bf15021dcc49848bf861610a458e8e490d111dce3b78773002629f47838a130e661dd45418cb3091200fc4ef848d1946350c0e186890d22171c2fe89db1cea0bfc45f4775861636d467a8ed50646330c2b280a502aa096424a8e7a8e67284c15380131e0e29f43b9876f14861ccc54185271eb63b543398679038624c42e3856705ee0c545408e9521260a5218acaf3092a12fc19183151bd91cce50982a7002629f46ea81cb011624c2255cd1b0bba18fc3cf446988ee36ec08b81ae82c311dc35d40399e4e00e2009c16100263b7c521401382c21dd400989df003a1cca009c4ab150229ec234848d08861dcc3b7801304f300744c540139a861a442fe868b0bca1a242ec830f19460a9464f8dc7065e0cc40e381cd191a348c0a8865b018209e42cd80130aa505862558a8113d6088c234848d0ee61dbc54185011bda0c8c04c852704a2058433c8567097e27d466344ab93d629ec234848d14fe27bc541850109560c8c29381c30ce6193c78d8211052a290c4fac30b142527be4f58a79081635fc45f49eb94f611a42468931003a262c0e589eb13be328c52186451dbe2a0a4f5c931003a262c53d87751daa2a0c399c3fd10f112ae6318a7e88d311a45418a7f210e29ea234ca7f003a262c22187751dbe290c53d842b13de2a0424884ab0386073423489df054a14341878f0913d62cb43448cfd0bb2193c33385b9193e3d0c1a980c70e6511a628a847503d621e41058469022a3f8a255cedf1486145423a801d13161dd465189df03d621e42348ea1095527be53d8edf003a262c01f8931039624c45218a7f1f12284a4f5c50d200e0b424eec9650396240a4edc5fd0bbe17c406549d7949e0c2c50f49d39f8625fa4e6c0c1166d272e35c8046933f10447324971a15e2442069c0f501a5235e01b8059073a33ea45dc24f1cc1119e08288d708ce297a142c8bb02fa0a145314913929205fc49447bf8db6198628e8208899f3b4c6b042098db6082421387be841311cc0f584691dce0fe4619801d090e01dc6af8b61009e133c10444cb839600744b8445b8fde084c412445386e230721dcc4591bf1077e5e780a3034a0f1c5ea825d0772110c229845b03be33742b68d3f020a244c1f7802f011e0da21dccbcf0146070c01880411bba376c5e88bcd073201641dc836d07de2e04489815f0cc10ee60ec820504ba2f541dc84cb18dd244e05180411cfa34fa2adc5990c020f7c1d18fbb0d2912de7b189670ab612da477c80d061e20aa3e7c7cf108523b60a588ed0291))))) (q (q (q (ReplayFast.packedGroup 6 0xae0018bc504362e3c0a88041032200c40c780b117e2025432a8bed072e02e40578be9005615c427a8be7037a01a402c805517de2ec4068878680d3063c0208003178a19545f680b9015e2fa4018821b171e05440588bf1072e02540c8802b0ae213d45f3806904d62faa034c04100062f1432a8bed017202bc5f480b117e20e5c0c88031158a15b4034421b808206440188003178a00340c7801701622fc404a807b0d0a033c0818beb056a2d9c0128655008e2fb42b68397017202bc3c38be9032b2fbc02c8ac48323000c006818f09f613e403d8105005e42c2001c07b00fa01fc3858b2901662bac03b872f17d2063c00182230456089c5ed8be70366086a056c18f09f201f41118227015900360588bf1001a0e5c32a8bec815b404c5f3406995d600ae00b8d40801b0f640c780b117e202b41f383eb17da2e3c11b800d15d601a43c88bc519061c7c5d8888103220654713400d846e2fb40c780170162025403f807b00fa02d40598be9178a05440068253049a2fdc5f3802b037a086c6dc9095096908de17280b3046e2f12172caeb036304245b340ad97d601dc03f807d03622f143978be904a202b459480b315d6008c0298017012a0fac4868b8e83632fac1ec8017012a054c0d88aeb016a2fa412883e707d62fb45c7800d046f041c5b341b1816201a45f840ad81622fc405580ad15d62f14034c3e700d22fb20c7c001002e3ad41f483eb05ca0fdc4ea40b996522bac0588bf1072e005c04a839b0c460f24058842317e101a61ec83eb000a2e3a019c303065a2b141a2875c800300045f9807b00fa01fc0588bf108422f143858b2901722fa42c5807b00fa01fc0588bf108422f143858b2901662bac001c0170d661962000cbf300022fb40018b2900662f1405980688067014c01b80b117e20e6400b8095046e063c0588bf107320ee457580b517d209345f380330c4215ec3a681b117b5063e5fb818f17d202e45e280b515d60ee60588bf10732005c04a907f0737005c2b8885c846f2b046ab418f80a600dc0588bf10732005c04a8253097a0e6c25686210c3e2f142bd863720f61a0c059815f17d62ec45758b8f00462142001c00117da00dc5f9801701622fc405780ad17d22f141c38bef00b2000c5fb8253097a12b2001cbf317de01640568bc502aa02bc5f480ab15d600dc0588bf1002e063c5f3824d0abe000c256418f97de02ac57580b117e20ee40c782371f35063e575818f17b50ee60588bf10732005c04a856d0aee18042f98d4d079a000e22184bb12cd00065f9800101622fc41cc80330c4215ec0018be9015e02e41dc8b288007094c00143b98f0a2f12001cbf5078e2fda000c0b117e22fcc1cc8001165202ac056803315d600c45e280b117e20e6400b80950c3e000c341810521622ec41f7816a8067005c0588bf1012a0f22001c0310c46187c2b88ac10006011a000c0b117e22fcc1cc8017012a014c0008b8f0066057c638400181622fc45f98399002e00045e280b316fe2baa034caeb004602c45f88399002e1e72000c05301622fc45f98399002e01f41dc83d9079e2b04018800115d602d45f48c7d17de01a42c5c223045611661138bdb1b5e2f9a1e7c01701622fc404a8d5687732fcc0aa805301622fc41cc8017012a31c400b83ef0edd005e5fa866f01622fc403f83cf077211641f783e70d92376c5c78bf3016a02ac059801700662fa45948bc510e615e4560824d0b162f9a1e7c66f00fe232c1b58369079e2fcc5fb807b00fa01dc3bc832911af14ec5f548cb8caa19be0588bf1012a1da45f680b5015602cc01b839717d22ca45e28bf500a621cc2bc857b00562fdc1298d311582053c0a88bf308a32ec45c781151e6100ae05a8be9006e02c45f8839701562ca443985790bfe00ac36b8bee805702d45f480b3178a02ac5948053158a2fac2288be7005619ba228c26b08a23942015c02b00a602c45f8824d175e2b045d8888f88022fca439c74d0cdf08045ed40b1816202dc5948aeb0cde360c05d8bc501622ca481d8b668cdf02dc05d866e90bb19b43654851819a019c0958e028f0b1c345b346c986d61da2337cbc515d619b60868b668cbb01b479b83bd18f5020e633808289d7065400a42ed84261244176909b0be213ac34886d28c7b12447fa8eee8c1314442e2c42b1c921cd20a4c149042236022d9c2ff196236d418586730cfa05dc2e385fd1b1a0cbc13a811b0d9238e22bac2a70a56368c65c45518aa2108c2ba42eb854e0c2c24e842f1c02426c34485c705d6334a276c68902ee1d0a24dc491064e38e40e1821121462cb462b865088cf10ac59684ed2135114e18581e0866f14341898e8285cf3c3c2a2429f870e1022142c2851a5d0a66233887283ff1de417341df83be28f20f0c06d05fe07fa0efc1df03c229c415d833704ea0a7c6508211053238e44ae821315ad0a7e0f08a710616114c6ba85f10b8e17dc14f8ac288a7070c19b8211044a257404482bb05310cde15d81e114e20c2c1978cc50bee171c6ba821103860a640448f49159d0a7e0f08a710d22429c55a830b195a0fe442e429983c229c418589bb11d21aa44ed885d0d220fe4465849a84bf0c2c03681ff83fe17dc2e38d091fed07fe7c685eb02ee09d46c68327023634b20fec6d30d1a159c5968f1f053e19720f0cac303c2) (q (ReplayFast.packedGroup 6 0xfbc2ac400b97e600145f7805916ce002432a8bed006e0e741a780ad00162fc40118769014e2ca40c48bf51caa080c100811517d22f6c5c7802d018202c45f584d317ee094c67380750aaa144c1ee82ad035211ea058c0a7000a2fbc02c80b1078a00ce3328ac50ba1002e5f983ad00020f4c0028bef0caa2fb41a7839d16ce0e2c59481370e1a15e42ff837d001600cc027400b800a2fd426d84c909a2002c71982351f3502b65f98b67001202b45758025013e011c2b7857b01720e2c05f40b980122d9c5f980ad15d6009404f80470aee17cc2b685a50b3200145f7865517da0e7401b805917e2008c59480c5171e03040a880e90c6e02e40b7817517622fac1888d6e818b2fcc0118b2900b62fc40b180130caa2fb40028bef073a0d3c0048b67015a2bac012809f008e15b430083630a1e15dc2f9803700b200040b980b9029e054c5d88beb019a1b345fb84450042068c2a780c5018e18b41f140b980b600145f7839d069e18041b1803700b2000431b824b01260eec5fb8497079502b60b1865517da2d9c0208189019e2fc4056812d176205bc0028bef08360eec36b81190e4102b6067802316522fc40538189000a2fbc32a8bed073a00dc0bb805901722ec40b7811f07762fdc05682530b09047e02d80a7000a2fbc1a7839d006e016400080930496161a05cc001009e04545f88b67171e0304020800517de0e7401b8145023e04642698beb017205648228be6823f404430185a7023d051608d8bf1008200145f7834f00b23db40a282f9031e2fdc08c88b70496096410e8be6831f134c5f582df1cc504660028bef069e00dc02c8bf702321a1c5f4402396ce04dc01140cf8002013c08a838b019e2ca20c4c14f02a211420b1c65517da00145f78b6707b20fac7fd8b8f190a196a057caeb015b2fa41018bf4800b2d9c00483871652001463e8bed07022fc4011809d026e04cc5e28bb118f22bac3b489cb0ada01845c7855b111d0186066896c80670454067402380662d9c01180c1171e000408a804e80672bac5b38bf1013a00a40048d7680472fc404e8b67005200246f3401798920ffa008cb6700120f641f7903f171d002e5758bdb00120b745f4400587b22d9c00480050016409c1f78bf3171e057c7ca859b190615ec2b986cb15d631e40564005815e00140118aea800b058c0088005178900465b38137002d00161ec8bed02c602740048b670052011c2bb85f3072e15b43008361002200145c7811300650016004879119060e5c0308b670002001481b8695178a2fac5f98cf90d9a09945fb8d5517d1008e1c38b2902c62fb41cb83d90002013c5b3800918f204545e28b8f0e1a0544011857882c70ef41ec8b6700021da41c38c79009e2ca45e281150e1a2e3c2be859d0cb5002e8138c7d00022fcc0b183950015058e63e83d907620e041c38bf1165202741cc814d07de2e3a0a6c05316ce002400080c102be18147ca824b0b3600542bd80ad8e1a2f12005caeb18fa0f645b3802500122ec41c0838717e202b4594809d171e04cc0058066819f2d9c09b802900122e3c0608cd7019d04062a380eb88e6388a067cb670afa1c3205fc70d165102c65b380090b5a0cb45948189070e06542d740af87022fc2056c3ef0ed100ae5fb825317d1008e300859906c200440754017814e002401186808017367c38f4009802e2bac0158bc5000204140048bf1015a06640b3819b0d82002c59486df090e15841a08be9015e19643a68458815f00ac5e28001020a00245f880ad0332059c5f5819b002e2bac36f848706822fa4128858317e605340058b29012e00c402985790c6e0e9c5fa907917ed02b60158bc500122fc400b8aeb16ce04245c7897b05f202b47f48cd4815b00245f883ad0752100a034c3170201002e0048bf100562f140058c7715d5002e0048bf107062fbc1c6802b178a01a409d8bb116ce030c095810502122e3c4bd80bf016a0ce41a08bf317d62fa41cf82510142002a034c02b178a04140008199015a2bac0158bc502ca06c45c74009815e01a45f68037001200ac5e28105000206640cd814d02c605a40b3832b17622fcc5f580550162344c6b4822303422fa2058c02b178a000408280af033205941728b8e815f01a45f6839700120ef40158bc5020a000409d8b67176202bc5758769021200945c78165033e02fc05840b582ca02d205fc02b178a04140b2815b17e602d61f5823e81632bac02a838f06720d045f58be904a236fa057c009015b041472a40698012041472a8aeb00562f145b38109171e0fbc006836d009b32045fa400980122e3c00b82e48013005c5758009077a1da40158bc516520414019404998f22f12019c165000200ca004c02b178a01245b38b29020a05ac5d8813302ca03f405f83f318fa2fcc0048bee80932ca41de802b178a0414000804f15d60fbc3b481650067008c024856f0af602746758066805719b45758017820a000e027800180060002006c0cf07de25b2001c18f001a000c5e280af002e02c45f8809500562bac05a80ab17d22ca4029865517da00dc1cb8069009a2d9c01480ad00ca15e4019863717d6094c6cb8bf6809b000c5e2802b15d602ac5948069016a00340c7801701721a145c78237009a1f3205ccbe9178a2fac1a28d50815f054c0a88beb0d0a2e3a034c13716cd) (ReplayFast.packedGroup 6 0x44e00e8a85131e09e450b82a70616102c46181e1126a0bb45484111860636a206cc0d9019b021c05189ab02c201ca051c141010e01cc051808b1359028e4d28073010e0bdc05140af82122e9a043c141015e26ac24880730916260c4d280cd050e021c1fb89ac815f02bc06cc0d9135902be0578101134d02be0398111015e26b4658867d0bfa19c462e898304461c3c3888f05064632fc25384a900e23e3479085ea822302bc4d68cb10ce2317408840af934a02bc4d580ff02233c1458e40ff8e621a22057c47707ee26344cc835d088602ba075c511092a0442039c0eb1356050406c89ad01fe25a403980ff12d2269407589ab11ea05044d3848f066e01c2088c30f1e7503fe06c89ad07fa1c4c05a40739dbe01cc749898281d703ac4d380d9020226b2075c071028203644d688f51966000c4b440e986260bb206cc141210e2692067ce73028103364cc850b019a033c23e83790806103c29e868911b22692067c50b065619343468f050a7d033621589a4818b14d43ed40bf9ce6072c5ae4071945201c474d8a308173146411d407187fa0074038874b016b0fdc43c407187fa00744bb83f700e1024e1df863b0cbe18e462e8495163a113c62f86990b861302038c81b012601c2057c36d185d01c608280b5015e271c51080e5020a16ac5ca831b06320ac405c82f9069206343928fa3076e0ecc5cd8b97173201c463c84430abe2b8205cc549056102be51089c701ca041405785350a9228241588c91172a03fc45140af9442271c0728105015e02d645180d7016902be51083af080a100c5ca8b9d18fa0ac429d818b05f20ed41a3834904ce13aa049cf5f1036271c51080e50e960c0c3298c970bc6176470a88a30a0a179c28383210a920be420281230d1e024c3d485bd16a62e441378b93027603640008217162101c62a4881b138e288451580e50e9602d406b88a305f203fc1a38349068201c44c98ba1092a02bc5174071972a2e7429d80af174201c463740b59036271c51080e516a602c62d58f99080902be2448a29123228b40578f5f1e3102be5148a2d0856122448c81cb15de32cc51840ad861629da053c961091e258a038c3b50805011e038891080470074006401788161f22008c5010a4a19c462e86790ace18f2006c01110021fd43fc800d0fee40142858047028100361fb800c802300340a087fb002e1bea006c8030ff6148c00885230db600343fe81410856008c4008aef0386150a011c0230fba0bdc0a080a38916021a011c5230446008a008c011100500360a0880301461fcc24e800c8147200c66086790ace19cc32781410856140c63281c306561a7c34e8023093a088c23f8211052a200418a87f08047200c3ee80230fe6191465886730c76193c0a0842b1bde070c18388010a861fc428d87fc8047008c401409785ea0502048c01d132d023e2c08b76811312740a0407592420c2c4974071899627fa030c48b0cb9013624881fc809300744b74047878a3d52018c141210e26ca015c4911cd5005e015849d0ffa00c440187bf002d00c629a80ea8057005c29a82f91fa61fcc3ee87f104260c2c23340238656004606482cd0282140465886730cf219c431d864f0c9631743fd8def085600443fe849d1352380475284491d1212cc1d1834f16d100460a080110fba32c4339863b0ff637bc21583071002032428e87fb0412005e42687c48023088c658867d0bfa19c462e850102821fcc34f869d0fe20c2c6da8e7f0ec217ac369815509461294842400d9cfe1fc2005c8d306ba2322004c2ff00da052404440058a060cd42254003885e127410982ab0e650006001800107b20da4772836d00162f14002800d0099001600183b717e6011c57583d90ab22fc40518bf707262d9c012800517de01640048b8f02be00445f482531a79004600183b717e62e3c0af804715d6028c5fb808f012200c40058bc5000a2fbc02c8b67001200442b685710b3241d44e68beb059a0c7a008c04715d6028c5b3802500120112000c0170002011c5758bf101462d9c0128003001219545f98c890021005e0018bf506da11d400b4001800600040118b8e8003000c1c58b29075600145f78bf5078e2fdc1d0804715d600ac0008bf28057011c575809716ce0094004815f029a3e545d8859b026619fa001c00300162f14015816517ea044c678907917ee0e2405a833911ae2fca001c00300162f1463c876880072fc400180a3015202ba001c00b178a00ac0048b67000a2fbc0248bed1ff6182c2bb8f8315d60444001404987b2002c5e2802b02ca0184432402b8056011e005804880572e3c5f6800517de2d9c0048aeb004a011c01580711ff500ae0238b6715d600945c780c1000a2fbc5f6834f073a00dc0058bc500b200243b48bf520f22fdc0008bf302be1a5426b859b0b42068c30a860b06fa0d9471984a10c0a028404b8be9165208cc778400196ce03040058bc5000a2fbc02c8009000235cc1c5838909a200ac59480970c0a1aac0ae8bb117d604f419c87a4808f2bac5c78bed00162f141ec83df17e605a40238fa30ed1011e5b38025000a2fbc5f68009014e2fc40518075008d029e5f6800517de00241c586d71652185c2b886ca80e3181c3058c830aee01c47ca400b8016103c00284028057136c264802a80eb15b42ff86d68047))) (q (ReplayFast.packedGroup 6 0x2e943ca40e38a92038a0b8c05900ae03343d0869316aa36f20b1c3fd07ee014418b40fb81f6058c00e805900ae05c406680710f421a4c2f7864d090a04041174171881605842e786bc82c71b6407dc54905f214e41e1875505ea198c34985ef0c9a1eba07cc01d0e4e1eec3ab86930bde19346d687b081c7198c634817a816f00744c040b3803a3b5447f409b806218f40a0407b9bfe01ec082809b016e02cc07183ed08e63bcc360851f190e0dac07c81990e1602ec2438391067207fc141899481c704141ff407b820a37fc05986c1013602dc03d847305360ffc7f482f701c608140f7801f03723ff41f4840481c7075c00f8f7f1ffa1012059c07b016e11cc14d854b0ea20d140828e7d01660b6416b82db00de0812059c17101f6007c35785d480f702dc082847305361064635804f00f601fc05983451f1e0a3205bcba902c61aec05b85430a3a075c3bc8ec6816f058c14d854b020a02dc2708ea9031502de0b1829b031a152c08284af031613a405b8f41031a041435d818905360cac0f98e5501c506360b1829b0a96083482d81e503d22ea40c58dc909d21184231818d1d2a0d145c486ed05f2059408283f508bd063635789b11cf9062e1a686fd2121058e35d829b02c6083c0d7820d03c6075a0b1c29b020a013c03e807f016e3dda071cc171682301413f85d30af61d345f2409b853604146598471196a11dc0b08517035e3d4c0c58e43020a39540c4809b1c52250204dc013020a3d4c72a836d0312063448b81630626026c6188f971839026e37884bb06b6305c5a08c05173e038c04d418d9caa38a20c5ce5506da06240c6818b1c5224120c6ce551c52242a0c5ce55031238a45728902831306dc165417b88161af20a4c14901b101e6143817b00f102ae63c804f0156052a0bdc17b051e01b4245805d050e017c0e4417b87f20a1c245806d0f6a23b47db86191c7105ce63c908e80bf34cc124405b80be05cc02d851f00dd017e0f58899050e122c02d8ce91abe017c26a8e1082e70fe40bd817302ff07ac6a2417b891605cc143824700b6391c22a851f113212c20b9c3f700b6147c143848b1c8e318421c81bf037609040b9833d09ed016e15a82b702f6016c010417b856a0abc143819d09161de4708905500bd05d652789d7132e2a340c085da82e70a4c2a6410b82f6042a0b7c3511d19058e24e894282bf093c3ff415981ca000a0aac01d1339054e059804e829f0074018414d803a04f20a4cd2100e1048668d8070823b37bc0a04017903a005c05f801d1dbe003440a8121104632cc40282a5023a1f8478c8820823b02fc40e8017003a003476f88150242208c65988050a1a19a40388293007e12344108ca3165a070c108840b023a1f22090c071023e1f84038840b0f920184410411f9e4e17dc32f8f2a802f207c0a481211046121c2848071017e005c1fb8dd7023e000c40c82ff103a003417d87e08293207c24e8820824301c405f812108220fdc40c412180e2000c28483c51cd9047e17e8dd6817f20940388821016b374c31d8e451ba602d43f380bf091220747ff85b319c220b205fccb10cf219c42b38c5d0c7a374c31d8e4510ad02d605f840b044632c433c86710ace317431e811f016a1f643b087cb18b63ffc793800c823f32c433c8567017e19c462e863d0c9e171c84388571bfe047c41640bf8816193c05f8cb10cf219c42b38c5d0f9218f44118219103e198440e40bf8db6207205ac5011b6e103c327840b05861f24201821306f2369c7ff4023803a02d2001c83d0046044400180bf0656152476f816105ee1a8c147883b04861dc413c83031832142445490c7165a02a40fe86090cd502fe01180bf0d86209c090830b102d048600e800d0222209c09082790922000c73382750935031e248830f1e120a9428686890d22176432786670bfa327c23e8353018e0cc409c8d4e824304840e18827003a00340018111004632cc149803f10121234187850d1a862cb43448691042217642fe811d193e0cc409c87cc8243209c001801d001a008c0908279196600fc58b88088243209c00e800d0046124440b8cf3017f142c45f40038222007400687e30396000c4138f89102d000e00e800d0222000c13c80bf102d000e0118edf107632cc4048003102d008e011814904f21b0c4208111196210ac36d8aef1daa19e40e187e305fe122414981211fba127441d4149908232c433c86710ace317431e8836828b06043b940d181a20ae209ec0311381009e0138d3c81cf144c073411f99da0c2c1098fb5081e3e7408d84f1080d04665468a1f1192293c0bf877282270be438d4111942e04640898111148e0c2c08f8a950a02149c7ad8cf50aca15fc0e1821104ea0894461811d1269047e0888a47022632cc4f1813d15090446089811f02c2047c089854b152a14042938f5b022219cc0e185c71c820a5208fc113126a047c54a89d50a02149c7ad86730386193c2a18a8f193a2a4208fc935023e278c54880030d41047e6598113950a044c1fb8a950a0209e4293867118ba19e42b3863d1521044e13c80130a16044c54a85270ce2317454290031521044e08f89e30226291c3bf812987fa04a208fca85142e0c4c1668e71152a044c52382f5131e0a9408f413d803a263c152830f023f0fdc0098e8107fa20e208cc01d131d) (q (ReplayFast.packedGroup 6 0x38d40b38329038609bc63c8204839f013429b853303d218240e741e99dbe02420e7c2ab01d224da026c1290a6e01340dfc27905ea024476f807b08d2000a026c111025206fc17a832b01223b7c4f289910a1a0a9478c804d107e24da0dfc5370a6614242e24195815219aa094c48b01220fdc0ca86ef025106560488e8508ea0fdc7838111032a16d417a85370a6606fc71a81cb028225d439a864f1c9506fe04881111d0a11d417a8a97143237144c84195812232cc13c409182220244295867d0bfa19cc00e819504f206fc24588d9099e2a240e1840b118e01b46b18c01149506fe295867118ba19e42b380b3127218f44994195812202cc24381bf10d21efc6708194837f02442958673003a133c0e188d91512102c3c088c6833b0afc02c4195803a044404886eb11e624dc0ce89230a02065208cc30b0bc102460488a1f054e38fc4648119037e293c13c830b03c224f41768a9e837f37f450f82f5132e06fc49e811904f204440e58d1b0bba19347398a9e837f1e2c03c82bf062e27520bac079002504660488119127a04440e58dfd0576287c1538d1b0bae31745468dff149e05d48538931011904660df8013023200744cb8a1f09120bfc12f8297149d04662d18118837f016c4ea41b981b235d40384163886610c40e7816280c728e40e5897c801f2f74031800f166902be0578b048363102c06c41a99392385445241a19a3632ec4e4419f800e10f2040c081010a106a090c12101b1055655481b103be14ac33985d9003a26740aa81a9052606840cf832683532acc552801d133a06a452a81b103be3b4c0e181550aa2102c13a8327119d06c61fe81b1003a1e4c43c41b1954a27b436d81df0352295400e899d02aa06c45588f091566102c6bf88ce836306a452a81550d121a442ec85fd1b563ab4467415582aa06c455441a9955200744ce81a9036325045588dc5144906a655881a902c22acc5548aa500c23b220d4caa903be0554059894105ee0a3c512852b0ce6171c05989411eb6070c655848b042209246d8811b053d067e0e1819e83433144467419f9a3628920c4c509092a10a431f864b0f3e22ec2254005892a10a4166852b000a2bcc3db8e99064619e445d864b0ace16ec3cb8ee9072e02a40c4419d922a007450f81111daa25d2063c31312e900ee01d80c6806700ec0194199807641aa0cac03b0ee9009e01d8026832300ec66d418f80761eb20c6c03b098d062e01d85be831300ec3b541858076154a0bdc03b0a9d05c601d858e82c700ec2ae413f8076155a076c03b01d904be02d83fe820705c46ba40fb8396386c74540f3890e0d7a031cbdd00c608a45ef406580760544060865b0c0a166c2ce857b0b62019413b8184811b023441a80f31bfe22ca079c8b310b204bc430885f003a018418e845b01e5024e01d809281c7097c00b408d817e0074006808d0fde0c747c4885e811b22cc185801d03c2003202bc4ed0551015629b838f029500ee02a852b00750156339801d0c9e171c02a8dad00ad016602d831680af0504349875280ab1a9438b40538bea17aa028c3010a7100ee01d805108161e82028c03b01c60144205805500ae01c46e7876280a300ec2f7864d1b5a102c3cd403b80761b5402885ef0c9a36b436740518076038c02a80570d8a373c363403b80761d5c071803b0eda007439380510e02015402b8693186a171c0e185f71ac5014601d805500ae00743938757186a072c3d8403b81c6014401d808d00aa01640298b3d177604fc65b817a80a300ec28c808d00a20164029805701f60c0c0818b3d17fe04ec0db8bcd05c20cb40de8ef11821040e02a8059177503ee02a80591776016402b80fb1b422ffa07dc059183d00ee046805100aa01640298057064203ec08186e70e560c3c5e08c09168a04fc37d875504f6306c130803a8207014404680fb0642015402c80571b9e0c2c2f88c090d2203e42a084ff1cad03ee02a873f0e5a0c4c68b85f10d2232bc07cc40f0805023602a808d081e040c07c873f0e5a345c2e489be81f30074081808d081e015402b80fb0e0e03e438240fb80a20234207810301f60c84200805502c61cac1878bb682c7015402b8f75186a14340e5873681f7015402b80fb0dcd040e046840f00a2015400e817b02061b9c3718163208d05ee02886e90e7e1c2402a8057186a072c3b2410380a2040c659818a820701440bd81b7011a100402a81890bee1a2465981030eaa09ec19783031d3e2ed40de8ef082070c2c85381028313015402980570b96171c1168dcf19661d520bdc08d080206220b1c05500ae1bdc37486e703023dd434d850b07f61bca081c05500ae0bc42e385f70bde1734029822d1f1a0cbc0c0879907f60632046c08d070e05ea046c40500a2014c0db8c671b42087404681251cae145c28c8515020635b4117838702c6063c29d8b2b088e2d0a0c7cb49169e2c541ef892c831b1a6c353827b0d6d062e02a805300ae1d8c03886f70f46373c6d9822c8313015c02a8bb282f7014c02b8b3080a301b417f805109160fdc0b483fd024a0084476805e82d3051c202816910c905c62f888d482c72cbc5a88447169503ee37280f98a1a3dd2071c0f9003a03ec071807107ee1d243a28ed91dbe08ba071c0fb02c605c407186930bde17c4348864d07ee016402b8dbd0e76) (ReplayFast.packedGroup 6 0x26d408d8a391ff206041fc88588227109c27e40839472046c846814b14da0bf417f89b512b2020c56a827b00a7014c669408382960bfc84682fd12b226d45368a39023627645788cd30b8e17dc1978275044a08ac4ec8a6d14722b4c17581df08e63acc041816d1665044608d80e7853e050a071ca01062628fa064c8cd11263c4c43540bf9f42110205bc0b70192296452980bf01c6072c4928d7f093d038e0718a528193294c00e8981019224940e580e3940e0a9c7168a568193294c528840b1162018452b40bf94b614ac3398a530c76391452b40a392b6257c00289548057032432280a3196219cc2ec802b1a4234144e4402b996219cc051802b0c8a038c17a85d9017e37fc29586790ce2159c62e864501ce03fe0388a370c7a28d2073c6450a461ce4484858d090227ea05fc0bf0ce232c205fc523017e1ce444b40bf835202fa071c5010c8a038c07385290ce21ce47a840e78c8a3dc2071cea707f2064c1c38403000e14141a2402b8c8a00ac4f98cb101ce19c2015c0e30c8a168c001840b11c60f1401588e081cf1ce403840e3814619141478327038632c433985d90341033603c83fe8147191417a8003019a26cc05183c500560502066c2f50c8a168c4b588f7028232c433985c7210625e2063c1471f62091205ec491028102e6152830f0bb5025e17f80e281233b6400140898b8e1764004cd1b0386002202bccb10cfa17f43388c5d0ce6171c6698cf51b6a1d842f58e7f02b6096405283a71a21013665886730b8e3c94816403f956e02cc4a5403b84a61ffa01cca41092228fa009c49d1a3d000e04b8013007e00e400e803b12fe013400181810ee625d201dc01d007600e40f48990807300ec04480390122015c52483f707fa1e0c18b408980ae00e404880891d0a0ff43af8022811311d4048405780ae024401c83fd0e8e008a02bc0390122015c0e1808907fa11d40bf408980ae04440e5803f007624dc185840b03c2231202bcd1b0bb217dc01c8091007e0ff40018cad20ba008a01fc77b007202441fe80228073024401f8edf007229144578111007200744bf89d1140a024439c83fd0bae000c7468dd902ea248a01cc0910072015c04488c1003a033464880b8811302441fb80390122015c00e80cd054a022409587770026031c05e8110818f0c3c2f185f70d12323464b80e7065e1ab46a1825d014a104c0c840bd8072024402b801d019a02240bb85d90b8e3a3449982ff023201c2044c05700720c3c04883310bee17e42ec85e5003a03346e3811101223a34499807907fa05640094057807201340018181161e104404b8012807301344f08003030200e44f08e1f00f2004c3b989c2807300e413c890304f60074088896513ba33144e14039807200744b240398072240c4f3811103963e244e1403993c2024401c840b11220bfc6eb403f80762a1c4f28091012e004c1fe80030932286201dc03f011200ec01c8091003a23cc4b28cb304f20444704897f13a6015a01fc03f011200744ba403f86260aac044803b0a12024408880bd012e004c00e83fd11e6000c01f80e5091a0b4c7b38e00817b0c4c01d8279047a00d4049409787ee0242044c03b0122022404b811107fa000c45f842906260a9428490cf01ca178c2b48bad0bb2171c8568691082a3a2c70a8d7507ae38040e38259093a0d2a04bc03b122a022401d809681730ff40014097812e09e43a080930221025e04883fd02c200fc0018a05091a428479a40898122022413c80bd0076022413c80970122142465983fd02c200fc00189d11cc612341548e010d5205dc344889105fe1d0a04bc1db0121022601d8089012e248c43480390226024204bc03b0112245418580570221022601c8089012e0bfc29c40979c3e016c00988a10122022c04b4089812215240448e1f00b6004c45080979c5612542848129055223042118ed6811302442a4853502220184525825f1435015e21484951c02113416290c70d161a340528189084619242e087970be640e201dc03b011209e402b8091022242fc0e582a3054e02e44e1403b803a022413c84950a1202444ba809707ee004c01d8f0b01b100ee344864f213a00ea04bc27b1f95022602b8091003a32cc4b28089054e270a044c091196600741fe800300f62744111811113ba259415e85d718ba0fdc00989e11f0e347202bc057022200740448279092a3c4c06380ff1c01022600e809107fa000c03d8f1312fd015e00e8111085203ec0448111085203ec00e830f0a12350c733859f0d1208942e3901912e901361fe80908077025c5254039891604440268039003a25fc4ba88f3061600ec13c827b065e17dc32780ce807300e4088403b8a6e1bec04840398916013401c892314963c641538a048073024429b80390df609e201cc48b00721bac49c842b0922015c48182a50075015e24580390a660244811893700ae21a2094cf5913b61a4202bc5090072122c49c84910a6e245418580571eb100e601c81cb04f633142488a1a80773c241878ca302521a2434881cd038e17642fe9061007504a67848f671b8d0136245804d05ea050409480911dbe013408889e712723c4c54b404d825214dc0df8111009a04a417a81cf12ca059c6e2890282cf04a404881671dbe27920e7c48b039d059e04881290a6e14cc351828f0ea2)))) (q (q (ReplayFast.packedGroup 6 0x31fc13e84050236019c295867118ba19cc327821900220014295867d0bfa19cc2e385d9003a29a40a08ab912aa215468d8db1044a3c02018c03100b3016421b80be80b3117401540318a5619c462e8011000a00c402c4067805600143d58779159600744d780130a5619cc2e3840500de28cc08d827d205a254a018c02b0a5619e43078003189e0ef429183d906da0d746178479090e357c3bc83750082004c7d084fd0806048c037802103760dfc6878204802700ac29586710006001427f851f0a3a00c40338013091a020c0d3835d1572104431240678a5619c462e8011000a103c6528059005614ac33886270cf2192c001835d214a0f940ec80e105bd00c6008800514a60554555849d010d004e015851d0a5619c462e86790c1e000c008800500260ef462780588027019c0188013090e00ac28f86130a3a000c00e80051abe02cc43c84f3185a1b84101835d043a02a45658a33042a300a059c013090e357c033802b0a3e184c28e824b051602a601582cd0006004400e800510f230542798c41185a30e408280a918f204541d2835d16ea2f445ce819914ce05e455b40678026121c015851f0c2613e41668003025600747128fa10806048c0108381070e0dfc0d181e31a1e139429a80b3049621e400089b703ba2fe42dc81170af6236c69d802900cd02ce01581e300220cfc2908676806300ac3098031091a00ac28f8003002200140418c2f06ba294c043ce7f1445020e015851d0a3e00140aa8ee3156d00c600880050056184c28e851f0a5619c462e803102aa016653381ab156d00c6015851f1886000c0028c2f06ba1274555401380561474121852308f20014621801300610136008801d000a26147d38978807f0044291854c806300440028acb0592299a008c011010e0074002807b0c36020a008c00500b200ac0438ba90a5619c462e86790ace19cc32780a3007e07ac00080b30fae0044568800300423c443174011805614ac0028059003a021c17c8ba90ce6171c008803112ae013481681930236008420b8316816714ac33985c70bb20b3400e8005024201cc0a48abb12922ae418382a7005a40b47ce8435019500fe00280b31576252455c909d007d02ce00280b31596107456840b3800a18f41738acc814714ac3388c5d0cf2159c00280fe810f01642958673010e026e00e85c70bb20014205807300e2052409a8f69205a2522043c01d005614ac33980870ce2317432785d9000a3da444188a51a360b9c0e1854311bd021e002809b010e3d4204dc52b0ce2317433c856700b2007404d8072810f016429586730b8e176400282a71a423da4043840b026a252458982f2810f14ac3388c5d0cf2159c195800507b618f4471405980560bdc147801d0a5619cc2e380590166070c051848b19561df4108826906ce0c0c6ba80870371028e02c805b051e0074002899b01460362059c0590a5619cc2ec805b051e00740028121010e346c4cd80a39e5a0c0c8008ed0810f016402d828f000a288c79683032002388202cc05b003a001404381c300b21d3c7ad8718810f0a3c33a83168107212405a885480af03a47fb4005a10e1b6c29586730bb2015c002863b0b8e19f42fe8ed3010608c4043851d11ce102c55f40838012070c193828f1ac6283a02bc52b0ce618ec00e8e450281001602b8005210e02cc00e807b0fd6253430d900e800b14ac339863b1c8a020c4af80830146001448e40a38a5619e42b3863101ce001600280570c8a14ac33985d91a3607340418d210b8e18ec166842d01f2033c05140f98a5619cc327849118463abc7a140e780ae020c29586730c9e18ec195891d1bde428c82c8f0c819f07ac00081971b6235d4065c0c30315001602b8645003a020c00288f903d6000447881410c8a14ac33c85670ce6193c166832b0c62428c0ca8f0c810714ac3398f270106032c00e80bc819714ac3398f27029d020e29586731e4e148c0a68057003a14ac33c8567098212fc05486731e4e193c31d832b028204747258b1880af0074065805701063b54018827b1e1a0502065c0cb0a5619cc327808300ae007401880cf12e5032e76a805780ae1b6c29586730c7608c4495851d010f2ea43bc81130875015e041852b0ce2317406586790ace015c038863d1239015e041852b0ce2317433980cb0bb20074280830b1f4e1b4c04386f500ae0482065c94f1f4e247a041c0cb0106039c05980f91f4e219a07cc0cb0816020a073c0cb010602cc15940cb81661efc6e9863b1c8a3b6a041c52b0ce61764059886d124e01c433e85fd0b8e007406580d880af071c02b400790c600744da800714da28e44ec81e112b2001c5368083003a26d418582a715a63e742e385f71f1a05dc08c80e681072abc51c850b000e29b400e89b506160a9c04185410d121a442e385fd05de03a619881770221020e00e89b5054e001c536830b081e1e34207800714da0c2c2fb833102ee101420183870105001e00e82f91fd203341998ad301d2064c51c89b5054e256456a849105da0c0c1a2800705123e7c6018c07191603e2066c2bf019903a651c8959136a1ecc1538dff15aa03a456982ed06060c5c28f8d9b09be395c0a190b9181d050e007834509ce0a7a074cdff13fe2b544da82a712b203a4569412988ae348408d85d70ad6101208ccabd14da) (q (ReplayFast.packedGroup 6 0x2cc00e802b083e110c0bc830509160a9478e86ad1cd20b443468275031e001c2518fdc80ff07ac28e8ea10f85017e0b7806680af0a9c152804a802701ec046400f80da0bfc1868dff00f2001c0028489001e004c02b88b500e2034c02f809a802701b403c82ff000e015c03880d311b21a244c3801301f1017e68e868b0d2217f41978b071e51015e036807905fe114c06c80cb0616267c3b990a704ea05dc34485c7018d003e6ff80790856028c05e80bf016e104400788b501121a24752811b00da01e417f801382d21f5c0e4400f9a3a040c345821113d23b12003c007001e0bfc0098099003a050412f805e800f003c03f80050026026402f830b003a05040e58f290bda17e402b4005800a001a01cc0050071018e0028062824700147c240a7800a029a046c005011902b600280ac808f0014023410b800a042a090c00503e101d6002807480170014005411d800a25c208dc00503bd04660028f80822f001479e4115800a3ada089c005191d0446002827281ff001476040f9800a3dca07ac005030503ce00290bc81e3001439440e9800a1bfa073c0050f4d038e00287c081c300144f840d3800a289a067c005154d032e00289a2817f001450840bd800a299205ac00514ed02ce00288dc8153001443b40a3800a262204dc00512f902660028a74811f00144b14087800a2542041c005125d01fe002896080d700143814067800a27e202fc005147d01460028920809b0014520404b800a273a020c0050eb100fe0028a028077001445e4033800a251a018c00511f900ae002888a803f001444e4013801e03340078005002637fc56d4013800a00740a08961000e28fc15387bd00260c0c07190bf03be14740f582e11ec20ad40104013800a00740a08961000e072c68081df000a1ef400f8193002628040f5831711321f0a00fc00505f200740a08961000e072c51f8f251a19004e002801d0282258400381cb147e00461388d1a801f00142494009817a04f2002c009007e00cc243801f002200740078005040a012c1054005801e004c015804d0a5619e430780030066121c00281eb03c60fe401882e2801f013408a800900562ea43bc880707f2007c6898041002600ec29586790c1e000c008800506ea049c5068913011e007c0048d13007e00ac00881fb04060b7c6d0800e802731e4004803f0066121c00f8011003a017c00982050097136402840138066017c2398009007e00ac02683f9090e007c75187230a5619e430780030022007400281e303ce07e40188021002606b41e88b4d080213cc18084c5067e012c29d81d280bf002401f804d003e3a8c0828fc10d6a06dc7d9403b80662f4c23983f906da00fc5e1800917a6000c01984bb003e00ec7c58d1303f6080c02f403b807e2f0c5e980330976132426d838b17aa2f1c01d8b20809b00240018033090e007c00880050fa6066c5e9847300ce2b9c0268b7906d6413403f85b6809b001400480110fa6066c0198bd3003e00740264067801200fc5e98bc3006612ec00f8d131a7207ec02fcb21178e01660af8000809b0c04268403f800a070c00f8009003a14ac33985d91a8e04847a884ff08161b74441403381460014295867118ba19cc3278009003e026c470886f11c6084c7e3401f8012007c0e1852b0ce6176400e80050066220c68d88a48067007429586730bb2102c090401f805614ac33c860f00b6000c24580050066007c018c78f1abe3ebc3d5401f8056148c097802b00b600cc1b68223007e007c0fb81f90061007e015803f000a002402d803306da000c291801f08f2262c1078c2f18f2049c09c8bd2803f00ac0f180210ef2079c00f804d01a603ca026c02b03f6004c03581f4807f00ac019801f0a5619e4307800309160044291803f040e081423c8041022a0b7c1bb83bd08de12e4272403f8056122c004805b00660db400f8003000a148c1498479185e3f041a181270b02262a019c02b17521de4019802b03d6147402d80111f223a4417080f51ad6234419240338056412c0f5851d09163a8470887c2803f00ac8298779003e14740f584b11d4200ac291812e803f007c01f4031800604142d4838b0d69007e0159053001214d4148852b0cf2183c02d800309160044002852309760a4c1248cab07fe0e1c1c58013008231e408a837506ee00dc093801f17a60e5c2718c1716ee04b41368033177e364c612401f805600240fd82df1f26007c80440138012004410281e301e20082004c013005614ac3388c5d000600440028031081e0164004805f17521de40268a0b1dba28dc2a28099146612340f58473096235ec0928416809b004c02c8009005614ac02f8ba90ef213f421386730c9e171c109848306f2102408d8db10099017e00880050012007452e80d9162633d403840098022001400e800914ba03644a4857500e1002629586730b8e1764008801d000a017c0338985001224a2033c05f0062103c676405f800a246c17f8e130062103c295867b0c6a000c002805f146e20c40bb87b480bf01b424582ff00f20a4c02f81c902d101660088005003a29a40a0805912aa15d451a4059800a00740a0801114d23bd451a40318062004c29586730b8e00740028405017e046c63f827d1d86100c1bc805900ce14ac339864f000a020c7448a34810701641fc8013017e) (ReplayFast.packedGroup 6 0x137a008c00300260ff417c85491c260c5c7f9871d009e0e2423a836d0a5a0bd400c8e7d0022423c1c7802115ba2b7c57b809d072e00b402384df03a20344037402d8006030429681c3004e0cec0fc889f000206340ae825b059e02640764027800615246a986968043000c2a48f4718d100665708b9f0023000c009847506da00ac1c4908e801f212c20881548017007c617400988ea000a003c4770007002c0018007003a006400480130146032c04d80d90232429c20886890d16171c31583e11ed5001e7ea8010800b03042c940038012008415d8005000e000c00780610159000e002842b05760064009800301a6014403181231c5a10fc31483e080070c2c153842b002637140748033010e0234716850b005a1dcc081847b038e0734052842307ae0f5400181850ba60a02010c009017e0a9c00980b70032001405e8411004e020c0e582bd0bba175c31f862709de10fa00cc00b00320084013c2bb00123f4c007854c8043001400580190012009c0e58031017e004c0698067023601040918f1d00961f5c01083ff024a06b2018c027003200140e582a70071009e004800b003204ac0098075010601440198027010d00b67328e2f00a5009e01b8773133e429c081814502f2029434485d90b8e346c6908ff7005a030c06e80890b2a13d200cc019003a00440184019803a026c00480a30616004c0658005006e03643b9899f1a3a02940bc82770d12022404c81710c9e18741bd806a80070a9c71680131c8a18e432086430c76342c30885fd0cbe04c400180b3098602241ff8105004e0c240bc83308013002c00e80590032029c00280070012015c026808f007e045c07f405780ae004c002842b02563ce421d89bd0c72342c07083d518f6017c039807f03960b5471e4059819a002a00cc0790916029c02c80e30031016605380790026001403b8317003a02140388059000d02160398085081e0e1420140858a66002c0cf8389187101de0098077010a3894073808107a601cc61c4079814e384403c819d001501e60538e11003301e40f5851d0026006418b8ea100421de463f81c0814f121c670800a80f3029c03c803b014f090c0798588811b021c208803280f3023430d800a80d73874003405981b23714043404795d22e340848b64805701ec39e401f803e2bfa009c3f7014e0fe41fb808d008e004c01d88b900560fdc100804709be023401d8013116a0c841f8803c808f00741fc802b03ae06cc0da83f7011a001400980591d7211e47bf8f7b08060e04054402b87ee029c1fb802b008e004c00e80590009017e0478073010d016602f80730169011e1fc83f701ea004c1fb84bb005622d41908c2517c211cc612808d008601ac72a820303f62ce402c8c0c80873d8c0a98af500f60dac60e402b803a0fdc005802b07ee004c03c83f90086011c1c58381211a35cc201404780260fe41fb802b00f2010c023406b97922bd40868b6c808f001445a832117c2011c05781168087023425d848707a2013c67088b5064230945f08af509b613240218c0d040a309c23981b702362fec11c8ccf1a0500e67168006805700e400e83f7000a004c5f1806b00f20be40238fe9022e03c4610802b023903c618180af8f72001a015c1cb005500e600983f70071017e06c805f010d02a65d38b7d015e041c63c8bd8814f01e4005405b967e2ef40998b7280730c8445a8c20803322140de821e802700741fb800b00320fdc009800501b235f4038401387ee00e4002801907f2023428f801300b63d740e587791e5217e427e8427087e190c2ef8d1b017e06041988303014e02a417481e30042049470340a981ee34d4201800701f2095a053c51f03d63c0c258405b800a147c078809b0ef2028c0c08f8d0bee13f431d90cc80330fdc02d806b0072021c1fc808d000a001c21580190026020c6568e490bed01ae1fb800a8073042c02d80050a3e0fe400e808d007200c4035808700e602a402881110c1a18cc32f80b3097e1de427e84270876190c2ef8d21021a10942078fa1014e12c408d41118c76391400340a9881602a201cc01d00b6002400281cb1e4e197c002810b19ee01c40398039097d042e02d8005003a02d609e811719ee0132056c04d015a007405a81e10279038607080332106034a07fcd65210503d601d808c819f2e6c0838bce818f055455b89af10a6299c20882a501ca40ca00fc07b18750026004801e80070dcc00140b386ee000a050c357000502661aa800281130d64001407f8782000a03dc3710005010e021800280e70f14001406786ba000a01dc01d00f5009e0508026802300ec09e82230022002a01dc007000a0184005402b8012088c00fc13d000e04640398003078a12fc32f864f21460012009c61b00250066181807505f23a52008c00f0061002e0898005003a0454008801f0016006408881cb1e5212ac328811b0a3a351c0158543024239cc003402b81fe042c7e24019800a0044097801e801700140898011003e007408a8ba900fe046c1fc84ab06da072c088802b0b46006423c800b185d00ae08980ff05d6001a008c01d022a00ec2868313002204840948007039604442d180ff05d617a408d8139005500ee00383130a1a17ea00fc01f00cd006608d81210006102c06780070c8e006200fc40b003d00ae07a803b000a))) (q (q (ReplayFast.packedGroup 6 0x7e009836f0042001c7bb829d009e007c03240238042011400980158036017c05d8015080900060108e7d18d600045cf8bd3020e2dda000c0130006008473e836d1caa001c0fd8203040200040118033004e2f1c5908bc3009e061c4b38bd48067008472a8b1117262e34027818712ce2e82013c005072e041c0a8801300420db40278b6b16ca01a44b385e71fd6063a011cb971796041c5b740118076001c244801080130a941878f1d1cd224ec1684003807e002401385350a6600cc0098021000601b439180630442016c71c40038042004c01f8009004e14d4001804b009e011c01180350082098c1b4846a809700fc0048027004214d4001807d0156015c023c009003a083410781e503ad00ce0288009000600cc00280590dbe004c0108fa317a6011c61f403380e60084019804b17a50146010800916ee002400e80d9007e009c029880d01ae22545cf810915fe39540284053801201ac0298037806e3092035c009003a036428682a500262e7c0728107007202e418781c310f607646a240699caa2c2c100820303f62d945b58465000101960278af6801f179c0074063807e0024236400b8016031a021c00b0085018600581d480bf002c7db405b801623b202cc00b0ecd000e080800280af002c0624055801612da029c00b11dd01460058900809b002c7f3404b80160a12024c00b0cd1011e0058828808b002c7b140418016133201fc515000500ee2a380028073002c05b403780160c8201ac00b054100ce005819a8063002c416402f801620ca016c00b105500a6005882e804f14c400140258a5e000a011c00b10f9006e00589c4801f002c6c8400580060ff4001800b005a009c615801316e6006c007852d00462bec01280051ec6066c7db812b0062019c4258029177a030c06e85910b2e16942b9802f1736055c456402f8016066c7ae8fb71ec6006c00e802e8063002c0cd8f5d02563edc7b18b73004a004c00e801b00522ef406180dd0b22165c2cc85730e3e2e6c017c16509ba34940178c1305fe221c8128be2805304ac009801b02d604ec00a8b9b167e02540608de6800b002c01680271856004c00d8bcf000a04ac3e78067053100160118afb179e027c5b98025003600145de80c30b25001600d8013179e008c57d809f16e600940b580051735008e001800f005a009c615803700262dcc20c8e550402080c63c8b3f03f62f8c6098bcf0052008c00080df1ea6069432b857d17360284060813e801f00b40138c2b00262dcc00d801f1caa013c63c8d39167e025475a8bcf182600a409b8c39080a0e8c007816b00ce01945cd402d801230ea013c01306d9006e013908f0026000c0168bcf02ca041407e8dfb0036008a016c02715f604345b9402798f2009c0678b72804f000c1fb8003020a10640118f5280430ff40014019861e019c34c849501d608f4344868b194600d42ec8649193e03543cb80db0852058a00bc5090a160552008c003020203bc617400b8016004c00880170b6e0e1c75a8402802f022c00140118006152400882f718c1004600183fd002231ac0098559114e002c17a832b002e0e2420686df070238440348e7d001a006429684df00422b9c5af8b8117962f0c5908bcd0d7203046c18255069e15b40e2817a804339f40108adf15ba377c57040218d721be4022856d0ade17fc2bd802116de1b5c5b840218e1a2cec36b8b3c80332ddc6fb8aff17a62e7c2c08ba2802f1c5400140118006002c17a83fd002e00640088cb300721fb447d80d710e900460018edf07fa00843f684770536138c0088e51009d008600582f5002600ec4878945129e23ec08788748033000c00b8edf0032000c00583fd0586000c00582f507fa004c010894911ee2424437810f127d008601086f51296024c483402180e62dcc0188dfb20a23d4c5e7810d194d006600180171dbe002c1fe832b00720b0c01380d707b621bc4388073089d005e001800b05ea0ff400980190a321e2465981d700720084016800d002e35f47ff40218066008416340398006004c76f836d07fa2dcc5b7831700f6106456f403391c622246be88aa805b000c0098edf06da002c17a832b004e00b4019807307b500ce001800b07fa004c5b98be3062e035c0e586d0804f000c00582f507fa004c06c807300620c5c0b5805b0d7d0066001801900760bd40098edf06da002c1fe8027006600e44448049137226840be806701ca2f2c6fd8b96807300e44fe88e3021e2ab201cc16f0582035c44d403381b227dc0b78aba80632dcc0b980ce804f000c00c80270a5a0bd40098edf06da002c195802d07b601cc61584df17c6158c03380c910fd00b60d880d716e62dbc160807311ca2a8a013c03b05ea002c1958b77004e00c406b802d01b100c61ed802d80e630ea013c02111c6226c0b788888043035c0d840198006002c1fe82f5001a3b7c7ff80190faa3c4c3e34019881605bc406401180063b7c23b81ae8017000c17c871b0006004471883fd0a921c74027838900260db40054011800614b4791800308ea004c1b6852d05f2384c17a83fd0a921c7418b804f1fe62b8c008800d0032009c14781f900aa0cec010802d0062212442b885301222112018c1cb0fda024c3f4402d8fbe072c40740218006152480a880f102638d4408401980060be4296854918c2) (ReplayFast.packedGroup 3 0x4312007c06703da104444687d91cd23c743ad87ec8013204c405800f101d001e00280010042004c001800700220024409880b001f2044007880c802300e4014802f005a003e033888c80130c3c01b4007803a0084000800d00260022002c01d004200040068013000e0014004c845101e00c44248411001100160038005003a0084000800d0026000c007884b10862034214806701f600443f2400f8026003c5e9841f187d003e6ee8505185e01846124005802600840008015000a000c0078049008500560228014800300840018001001e008c0028013004201141b7801b00be00ac00f805518f21ac401e853b1601)) (q (ReplayFast.packedGroup 2 0x840018001003a101402e88788007000400e808110f1000600980210162000c00e8013004200040068005000e0094004800f0016055442d8029109607b408f87d51fa61fa2007c009001e215c424804d00e6431a007c017002210a407d800f109e210c3f28019012e1f42007c42901f60c3c007884700e6) (ReplayFast.packedGroup 0 0x26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24243 : (runProg 6 (evenMask 217) (s24243,get4 s24243 0) p24243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h84 h92 h93 h102 h106 h108 h109 h112 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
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
  have u98 := (R (R (R u106 (R (R Z2187 u74 74) u105 105) 106) u110 110) u122 122)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have good : Claims4 f s24243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4796,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1012 84),(R Z5504 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u109 Z2336 109),(R (R Z7647 u28 28) u92 92),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3642⟩,⟨⟨(R u71 Z324 71),(R Z4945 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),(R Z5677 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2743 u54 54) u61 61),Z3868⟩,⟨⟨Z544,Z5209,Z544,Z544⟩,⟨(R Z1547 u93 93),(R (R Z6847 u28 28) u92 92),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u63 (R u57 Z3019 57) 63),Z4247⟩,⟨⟨Z777,Z5343,Z777,Z777⟩,⟨(R u102 (R u98 Z1951 98) 102),(R (R Z7192 u28 28) u92 92),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,Z3378,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4822 u93 93) u117 117),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5552 u93 93) u112 112),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2463,(R (R Z7736 u28 28) u92 92),Z2463,Z2463⟩,Z3690⟩,⟨⟨(R u7 Z340 7),(R (R Z4967 u93 93) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,(R Z5705 u100 100),Z1232,Z1232⟩,Z2838,Z3990⟩,⟨⟨Z626,(R Z5233 u93 93),Z626,Z626⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6936 u28 28) u92 92),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R Z3069 u127 127),(R Z4299 u117 117)⟩,⟨⟨(R Z810 u112 112),Z5387,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u7 Z1993 7),(R (R Z7256 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3430,(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4847 u100 100),Z141,Z141⟩,⟨Z1124,(R Z5584 u93 93),Z1124,Z1124⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z7767 u28 28) u92 92),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R u1 Z389 1),(R (R Z4995 u100 100) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5844 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4064⟩,⟨⟨Z692,Z5280,Z692,Z692⟩,⟨Z1646,(R (R (R Z6999 u28 28) u52 52) u92 92),Z1646,Z1646⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4373 u93 93) u100 100)⟩,⟨⟨Z859,Z5415,Z859,Z859⟩,⟨Z2036,Z7364,Z2036,Z2036⟩,Z3506,Z4724⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4901,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5634 u112 112) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2657,Z3829⟩,⟨⟨Z493,(R (R Z5043 u114 114) u117 117),Z493,Z493⟩,⟨(R Z1389 u92 92),(R (R Z6754 u28 28) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2926,Z4116⟩,⟨⟨(R u7 Z725 7),(R Z5308 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z7073 u74 74),Z1787,Z1787⟩,Z3327,(R Z4442 u112 112)⟩,⟨⟨(R Z942 u20 20),(R (R Z5447 u100 100) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2210 u44 44),(R (R Z7522 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3572,(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4801 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1019 84),(R (R Z5514 u93 93) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z7654,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R u71 Z328 71),Z4949,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u126 Z2813 126),Z3882⟩,⟨⟨Z548,(R Z5216 u114 114),Z548,Z548⟩,⟨Z1556,(R Z6889 u74 74),Z1556,Z1556⟩,(R u63 (R u57 Z3029 57) 63),Z4263⟩,⟨⟨Z783,Z5350,Z783,Z783⟩,⟨(R u102 (R u98 Z1962 98) 102),Z7199,(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,Z3385,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R (R Z5566 u93 93) u112 112) u114 114),Z1082,Z1082⟩,⟨(R u57 Z2509 57),(R (R Z7748 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩,⟨⟨(R u7 Z344 7),(R (R Z4975 u93 93) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R Z5802 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u63 Z2843 63),(R Z4002 u100 100)⟩,⟨⟨(R Z646 u93 93),(R Z5241 u114 114),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6961 u28 28) u92 92),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4308⟩,⟨⟨(R u1 Z821 1),(R (R Z5399 u112 112) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u71 Z2007 71),Z7295,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3445,(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4883 u112 112) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1128,(R Z5593 u100 100),Z1128,Z1128⟩,⟨(R Z2634 u52 52),Z7824,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787⟩,⟨⟨(R u1 Z398 1),(R Z5000 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z5850 u112 112),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,Z2910,(R Z4074 u100 100)⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R (R Z5292 u112 112) u114 114),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R Z1655 u92 92),Z7008,(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u126 Z3303 126),(R Z4387 u93 93)⟩,⟨⟨Z881,(R (R Z5425 u93 93) u114 114),Z881,Z881⟩,⟨(R Z2052 u38 38),(R (R Z7444 u28 28) u92 92),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3524,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4925 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1167 71),(R (R Z5639 u114 114) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2661,Z3837⟩,⟨⟨Z514,Z5049,Z514,Z514⟩,⟨Z1393,(R (R Z6796 u28 28) u92 92),Z1393,Z1393⟩,Z2930,Z4203⟩,⟨⟨(R u71 Z740 71),(R Z5320 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R (R Z7108 u28 28) u74 74) u92 92),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z3339,(R Z4456 u117 117)⟩,⟨⟨(R u84 Z950 84),(R Z5452 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2221 108),(R (R Z7578 u28 28) u92 92),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3589,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5519 u93 93),Z1023,Z1023⟩,⟨(R u63 Z2407 63),(R (R Z7691 u28 28) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3658⟩,⟨⟨(R u71 Z332 71),(R Z4954 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u63 Z2827 63),Z3886⟩,⟨⟨Z577,Z5220,Z577,Z577⟩,⟨Z1564,(R (R Z6907 u28 28) u92 92),Z1564,Z1564⟩,(R u57 Z3033 57),(R Z4287 u112 112)⟩,⟨⟨Z795,(R Z5358 u100 100),Z795,Z795⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z7228 u28 28) u92 92),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3412,Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5570 u93 93) u112 112),Z1103,Z1103⟩,⟨(R u57 Z2521 57),(R (R Z7753 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3756⟩,⟨⟨(R u71 Z364 71),Z4982,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R Z5807 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2872 u117 117) u127 127),Z4030⟩,⟨⟨(R u46 Z656 46),(R Z5249 u100 100),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6972 u28 28) u92 92),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z3119 u92 92) u122 122),Z4334⟩,⟨⟨(R u65 Z843 65),(R (R Z5404 u114 114) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),(R (R Z7322 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3471,(R Z4687 u114 114)⟩⟩,⟨⟨⟨Z194,(R Z4887 u112 112),Z194,Z194⟩,⟨(R u7 Z1137 7),(R Z5618 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2640,Z3805⟩,⟨⟨(R u65 Z430 65),(R Z5025 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R (R Z5857 u114 114) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2916,(R Z4100 u114 114)⟩,⟨⟨(R u7 Z710 7),(R Z5296 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),Z7035,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3318,(R Z4403 u93 93)⟩,⟨⟨(R u84 Z891 84),(R Z5431 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z2072 102),(R (R Z7450 u28 28) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3545,(R Z4744 u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4932,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5645,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2697,Z3858⟩,⟨⟨Z522,(R Z5194 u93 93),Z522,Z522⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6819 u28 28) u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z2946 57),Z4217⟩,⟨⟨(R u71 Z748 71),Z5325,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R (R (R Z7131 u28 28) u74 74) u92 92),Z1825,Z1825⟩,Z3353,(R Z4478 u100 100)⟩,⟨⟨(R u84 Z997 84),Z5479,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z2225 108),(R (R Z7592 u28 28) u92 92),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3596,(R Z4785 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4817 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R (R Z5527 u93 93) u100 100),Z1046,Z1046⟩,⟨(R u109 Z2440 109),(R (R Z7696 u28 28) u92 92),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3666⟩,⟨⟨(R u7 Z336 7),(R Z4962 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),(R Z5699 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u63 Z2833 63),Z3939⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R Z5228 u93 93) u112 112),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u63 Z1571 63),(R (R Z6922 u28 28) u92 92),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u121 Z3048 121),(R Z4292 u114 114)⟩,⟨⟨(R Z806 u112 112),(R Z5383 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u7 Z1986 7),(R (R Z7251 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3422,Z4611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4843 u100 100) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R Z5575 u93 93) u114 114),Z1114,Z1114⟩,⟨(R (R (R Z2556 u97 97) u114 114) u117 117),(R (R Z7760 u28 28) u92 92),(R (R (R Z2556 u97 97) u114 114) u117 117),(R (R (R Z2556 u97 97) u114 114) u117 117)⟩,Z3775⟩,⟨⟨(R u71 Z368 71),(R Z4987 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u93 93),(R (R (R Z5839 u112 112) u114 114) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R (R Z2877 u117 117) u127 127),Z4042⟩,⟨⟨(R u46 Z665 46),(R (R Z5254 u100 100) u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1635,(R (R Z6992 u28 28) u92 92),Z1635,Z1635⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4350⟩,⟨⟨(R u65 Z851 65),Z5409,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),(R (R Z7355 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3500,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4892 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5622,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2645,Z3823⟩,⟨⟨Z454,(R (R Z5038 u112 112) u117 117),Z454,Z454⟩,⟨Z1384,Z5866,Z1384,Z1384⟩,Z2922,Z4111⟩,⟨⟨(R u7 Z719 7),(R Z5301 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1770,(R Z7059 u74 74),Z1770,Z1770⟩,Z3323,(R Z4416 u93 93)⟩,⟨⟨Z917,Z5438,Z917,Z917⟩,⟨Z2189,(R Z7481 u52 52),Z2189,Z2189⟩,Z3564,Z4748⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4937,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,(R (R Z5673 u100 100) u112 112),Z1191,Z1191⟩,(R (R Z2713 u100 100) u114 114),Z3862⟩,⟨⟨Z538,Z5203,Z538,Z538⟩,⟨(R u126 Z1542 126),(R (R Z6842 u28 28) u92 92),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2957 121),(R Z4231 u114 114)⟩,⟨⟨Z768,(R (R Z5334 u93 93) u114 114),Z768,Z768⟩,⟨Z1871,(R (R (R Z7136 u28 28) u74 74) u92 92),Z1871,Z1871⟩,Z3372,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u84 Z1003 84),(R Z5492 u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z7633 u28 28) u92 92),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3616,(R Z4792 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4797,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1015 84),Z5506,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z7649 u28 28) u92 92),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R u71 Z325 71),(R Z4946 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),(R Z5678 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2744 u54 54) u61 61),Z3875⟩,⟨⟨Z545,(R Z5210 u100 100),Z545,Z545⟩,⟨Z1553,(R Z6854 u52 52),Z1553,Z1553⟩,(R u57 Z3020 57),Z4248⟩,⟨⟨Z778,(R Z5345 u112 112),Z778,Z778⟩,⟨(R u102 Z1954 102),Z7195,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3380,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4823 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5553 u93 93) u114 114),Z1076,Z1076⟩,⟨(R u46 Z2469 46),(R (R Z7738 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3691⟩,⟨⟨(R u7 Z341 7),(R (R Z4972 u93 93) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R (R Z5796 u112 112) u114 114),Z1235,Z1235⟩,(R u63 Z2839 63),(R Z3994 u93 93)⟩,⟨⟨(R u109 Z629 109),(R Z5235 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6937,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z3071,(R Z4300 u117 117)⟩,⟨⟨Z811,Z5388,Z811,Z811⟩,⟨(R u7 Z1995 7),Z7273,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3433,(R Z4663 u112 112)⟩⟩,⟨⟨⟨Z159,(R Z4869 u112 112),Z159,Z159⟩,⟨Z1125,(R Z5589 u100 100),Z1125,Z1125⟩,⟨Z2613,(R (R (R Z7768 u28 28) u52 52) u92 92),Z2613,Z2613⟩,Z3783⟩,⟨⟨(R u1 Z392 1),(R (R Z4996 u100 100) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,(R Z5845 u112 112),Z1319,Z1319⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4066 u93 93)⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z5281 u117 117),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1652,Z7002,Z1652,Z1652⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z864,(R (R Z5419 u93 93) u100 100),Z864,Z864⟩,⟨Z2038,(R (R Z7401 u28 28) u92 92),Z2038,Z2038⟩,Z3519,Z4734⟩⟩,⟨⟨⟨Z247,Z4922,Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z5635 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2658,Z3830⟩,⟨⟨Z499,(R Z5044 u114 114),Z499,Z499⟩,⟨(R Z1390 u92 92),Z6757,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2927,Z4191⟩,⟨⟨(R u71 Z733 71),Z5310,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z7075 u74 74),Z1788,Z1788⟩,Z3328,(R Z4443 u112 112)⟩,⟨⟨(R u84 Z945 84),(R (R Z5448 u100 100) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2212 u44 44),(R (R Z7526 u28 28) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3574,(R Z4772 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4804,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5515 u93 93) u114 114),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7687 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3651⟩,⟨⟨(R u71 Z329 71),Z4950,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1215 84),(R (R Z5690 u100 100) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u126 (R u102 Z2818 102) 126),Z3883⟩,⟨⟨Z551,Z5217,Z551,Z551⟩,⟨(R u63 Z1557 63),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4266 u100 100)⟩,⟨⟨Z785,(R Z5354 u100 100),Z785,Z785⟩,⟨(R u102 (R u98 Z1963 98) 102),Z7201,(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,Z3386,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4831 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5567 u93 93) u112 112),Z1088,Z1088⟩,⟨(R u57 Z2512 57),(R (R Z7749 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩,⟨⟨(R u71 Z361 71),(R Z4976 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5803 u114 114) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2848,Z4014⟩,⟨⟨Z652,Z5242,Z652,Z652⟩,⟨Z1606,Z6962,Z1606,Z1606⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4315 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5400 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),(R (R Z7297 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3446,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4884 u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1129,(R (R Z5594 u100 100) u117 117),Z1129,Z1129⟩,⟨(R Z2635 u52 52),Z7826,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789⟩,⟨⟨(R u1 Z402 1),(R Z5022 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R Z5853 u114 114) u117 117),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,Z2911,(R Z4096 u112 112)⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z5293 u112 112),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R Z1657 u92 92),Z7019,(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u126 Z3305 126),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨Z882,(R Z5426 u93 93),Z882,Z882⟩,⟨(R Z2053 u38 38),(R (R Z7446 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3528,Z4738⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4928,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1169 71),(R Z5640 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2662,Z3840⟩,⟨⟨Z515,(R Z5051 u117 117),Z515,Z515⟩,⟨Z1461,(R (R Z6808 u28 28) u92 92),Z1461,Z1461⟩,(R u57 Z2939 57),(R Z4205 u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5321 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R (R Z7118 u28 28) u74 74) u92 92),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z3341,Z4458⟩,⟨⟨(R u84 Z952 84),(R Z5475 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2222 108),(R (R Z7588 u28 28) u92 92),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3591,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4810,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z5523 u93 93) u100 100),Z1032,Z1032⟩,⟨(R u63 Z2418 63),(R (R Z7692 u28 28) u92 92),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3661⟩,⟨⟨(R u71 Z333 71),Z4957,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1221 84),(R (R Z5695 u100 100) u114 114),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2828,Z3895⟩,⟨⟨(R u108 Z579 108),(R Z5222 u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u63 Z1566 63),Z6910,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z3034 57),(R Z4288 u112 112)⟩,⟨⟨Z796,(R (R Z5359 u100 100) u117 117),Z796,Z796⟩,⟨Z1977,(R (R Z7238 u28 28) u92 92),Z1977,Z1977⟩,Z3413,Z4604⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5572 u93 93) u114 114),Z1105,Z1105⟩,⟨(R u57 Z2522 57),(R (R Z7754 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3759⟩,⟨⟨(R u71 Z365 71),(R Z4984 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),Z5808,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2873 u117 117) u127 127),(R Z4034 u117 117)⟩,⟨⟨Z657,(R (R Z5251 u100 100) u112 112),Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),Z6973,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u126 Z3201 126),(R Z4342 u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z5405 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),(R (R Z7333 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3472,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4889 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5619 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2642,Z3806⟩,⟨⟨(R (R Z436 u74 74) u105 105),Z5027,(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,⟨(R Z1364 u28 28),(R (R Z5858 u114 114) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2917,Z4103⟩,⟨⟨(R u7 Z713 7),(R Z5298 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1677 1),(R (R (R Z7043 u28 28) u74 74) u92 92),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z3319,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u84 Z892 84),Z5434,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R (R Z7451 u28 28) u52 52) u92 92),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3546,(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4933 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5647 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u84 Z2699 84),Z3859⟩,⟨⟨Z529,(R Z5196 u100 100),Z529,Z529⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6829 u28 28) u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2947 57),Z4219⟩,⟨⟨(R u71 Z749 71),(R Z5327 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z7132 u28 28) u74 74) u92 92),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,Z3355,(R Z4479 u100 100)⟩,⟨⟨(R u84 Z999 84),(R (R Z5488 u112 112) u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2233,(R (R Z7594 u28 28) u92 92),Z2233,Z2233⟩,Z3613,Z4786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4819 u93 93) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7699,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3668⟩,⟨⟨(R u7 Z337 7),Z4963,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),(R Z5700 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u63 Z2834 63),Z3983⟩,⟨⟨Z599,(R (R Z5229 u93 93) u114 114),Z599,Z599⟩,⟨(R u63 Z1572 63),Z6923,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u121 Z3058 121),Z4295⟩,⟨⟨(R Z807 u112 112),(R Z5384 u114 114),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u7 Z1987 7),(R (R Z7252 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3424,(R (R Z4651 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4844 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R (R Z5577 u93 93) u117 117),Z1116,Z1116⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R Z7761 u28 28) u52 52) u92 92),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u71 Z369 71),Z4988,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,(R (R Z5840 u112 112) u114 114),Z1288,Z1288⟩,Z2878,Z4055⟩,⟨⟨Z680,(R Z5255 u100 100),Z680,Z680⟩,⟨Z1640,(R (R Z6994 u28 28) u92 92),Z1640,Z1640⟩,(R u63 Z3231 63),(R Z4355 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5410,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),(R (R Z7356 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3501,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4895,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5623,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2647,Z3824⟩,⟨⟨Z457,(R Z5039 u112 112),Z457,Z457⟩,⟨Z1386,(R Z5869 u117 117),Z1386,Z1386⟩,Z2923,Z4113⟩,⟨⟨(R u7 Z720 7),(R Z5303 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,(R Z7061 u74 74),Z1771,Z1771⟩,Z3324,(R Z4422 u100 100)⟩,⟨⟨Z928,(R Z5439 u117 117),Z928,Z928⟩,⟨Z2202,(R (R Z7491 u28 28) u92 92),Z2202,Z2202⟩,Z3566,Z4749⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4938 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R (R Z5674 u100 100) u114 114),Z1197,Z1197⟩,Z2735,Z3863⟩,⟨⟨Z540,Z5205,Z540,Z540⟩,⟨(R u126 Z1544 126),(R (R Z6843 u28 28) u92 92),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2962 121),Z4235⟩,⟨⟨Z770,(R (R Z5336 u93 93) u117 117),Z770,Z770⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z7143 u52 52) u74 74),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z3373,(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u84 Z1006 84),(R (R Z5495 u114 114) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 Z2278 108),(R (R Z7643 u28 28) u92 92),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3617,(R Z4793 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4799 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5509 u93 93) u100 100),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R Z7650 u28 28) u52 52) u92 92),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u71 Z326 71),Z4947,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2745 u61 61),Z3880⟩,⟨⟨Z546,Z5213,Z546,Z546⟩,⟨Z1554,(R Z6876 u52 52),Z1554,Z1554⟩,(R u57 Z3021 57),Z4255⟩,⟨⟨Z779,(R Z5346 u114 114),Z779,Z779⟩,⟨(R u102 (R u98 Z1956 98) 102),Z7196,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,Z3382,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4824 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5554 u93 93),Z1077,Z1077⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R (R Z7739 u28 28) u52 52) u92 92),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3696⟩,⟨⟨(R u7 Z342 7),(R (R Z4973 u93 93) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5797 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u63 Z2840 63),Z3998⟩,⟨⟨(R u109 Z632 109),Z5238,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6939,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4303⟩,⟨⟨(R u1 Z814 1),(R (R Z5397 u112 112) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),Z7284,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3441,(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4870 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1126,(R (R Z5591 u100 100) u112 112),Z1126,Z1126⟩,⟨Z2625,(R Z7780 u52 52),Z2625,Z2625⟩,Z3784⟩,⟨⟨(R u1 Z395 1),(R Z4997 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5847 u112 112) u117 117),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,Z2905,(R Z4067 u93 93)⟩,⟨⟨(R (R Z701 u74 74) u110 110),Z5282,(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R Z1653 u92 92),Z7003,(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u63 (R Z3237 u61 61) 63),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z869,(R Z5422 u93 93),Z869,Z869⟩,⟨Z2047,(R (R Z7413 u28 28) u92 92),Z2047,Z2047⟩,Z3521,Z4735⟩⟩,⟨⟨⟨Z268,(R Z4923 u93 93),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5636 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2659,Z3833⟩,⟨⟨Z503,(R Z5045 u114 114),Z503,Z503⟩,⟨(R Z1391 u92 92),(R (R Z6769 u28 28) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2928,Z4195⟩,⟨⟨(R u71 Z736 71),(R Z5315 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R (R (R Z7085 u28 28) u74 74) u92 92),Z1791,Z1791⟩,Z3333,(R Z4447 u114 114)⟩,⟨⟨(R u84 Z947 84),(R Z5449 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2214 u44 44),(R (R (R Z7529 u28 28) u52 52) u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3575,(R Z4777 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4806 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5516 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R (R Z7688 u28 28) u92 92),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46)⟩,Z3653⟩,⟨⟨(R u71 Z330 71),(R Z4952 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,(R (R Z5691 u100 100) u112 112),Z1217,Z1217⟩,Z2825,Z3884⟩,⟨⟨Z557,(R Z5218 u117 117),Z557,Z557⟩,⟨Z1559,(R Z6892 u74 74),Z1559,Z1559⟩,(R u63 (R u57 Z3031 57) 63),(R Z4267 u100 100)⟩,⟨⟨Z787,(R (R Z5356 u100 100) u112 112),Z787,Z787⟩,⟨(R u102 Z1966 102),(R (R Z7205 u28 28) u92 92),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3388,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4832 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5568 u93 93) u112 112) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2515 57),(R (R Z7751 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3722⟩,⟨⟨(R u71 Z362 71),(R Z4977 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),(R Z5804 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2857,(R Z4022 u112 112)⟩,⟨⟨Z653,(R Z5243 u117 117),Z653,Z653⟩,⟨Z1614,Z6965,Z1614,Z1614⟩,(R u108 Z3105 108),Z4319⟩,⟨⟨(R u1 Z825 1),(R Z5401 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2012 71),Z7298,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3449,(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4885 u112 112) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1132 7),(R Z5595 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2637 u52 52),(R Z7830 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3801⟩,⟨⟨(R u65 Z424 65),(R Z5023 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5854 u114 114),Z1341,Z1341⟩,Z2913,(R Z4098 u114 114)⟩,⟨⟨Z705,(R (R Z5294 u112 112) u117 117),Z705,Z705⟩,⟨(R Z1658 u92 92),(R Z7020 u52 52),(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R (R Z3315 u112 112) u127 127),(R (R Z4399 u93 93) u114 114)⟩,⟨⟨Z884,(R (R Z5427 u93 93) u117 117),Z884,Z884⟩,⟨Z2055,(R (R Z7447 u28 28) u92 92),Z2055,Z2055⟩,Z3531,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z4930 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1171 71),(R Z5641 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2663,Z3841⟩,⟨⟨Z519,(R Z5052 u117 117),Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),Z6809,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z2941 57),(R Z4206 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5323 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R (R Z7128 u28 28) u74 74) u92 92),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z3351,Z4463⟩,⟨⟨Z956,Z5476,Z956,Z956⟩,⟨(R u108 Z2223 108),(R (R Z7590 u28 28) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3593,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4813 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R (R Z5525 u93 93) u100 100) u112 112),Z1038,Z1038⟩,⟨(R u63 Z2420 63),(R (R Z7694 u28 28) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3663⟩,⟨⟨Z334,(R Z4959 u112 112),Z334,Z334⟩,⟨Z1223,(R (R Z5696 u100 100) u114 114),Z1223,Z1223⟩,(R u63 Z2830 63),Z3915⟩,⟨⟨(R u108 Z581 108),(R (R Z5223 u93 93) u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u63 Z1568 63),Z6916,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u121 Z3046 121),(R Z4289 u114 114)⟩,⟨⟨Z798,(R Z5360 u100 100),Z798,Z798⟩,⟨(R u7 Z1981 7),(R (R Z7248 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3415,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4836,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1107,Z1107⟩,⟨(R u57 Z2524 57),(R (R (R Z7757 u28 28) u52 52) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3762⟩,⟨⟨(R u71 Z366 71),(R Z4985 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z5809,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2875 u117 117) u127 127),Z4038⟩,⟨⟨(R u46 Z659 46),(R (R Z5252 u100 100) u114 114),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6982 u28 28) u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z3203 126),(R Z4344 u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5406 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),(R (R Z7343 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3495,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4890 u114 114) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5620,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2643,Z3809⟩,⟨⟨Z446,(R (R Z5036 u112 112) u114 114),Z446,Z446⟩,⟨(R Z1365 u28 28),(R Z5860 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2920,(R Z4107 u117 117)⟩,⟨⟨(R u7 Z714 7),(R (R Z5299 u114 114) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1767,(R Z7056 u74 74),Z1767,Z1767⟩,Z3320,(R Z4411 u93 93)⟩,⟨⟨(R u84 Z901 84),(R Z5436 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u57 Z2097 57),(R (R Z7452 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3550,Z4746⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4934,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5648 u117 117),Z1182,Z1182⟩,(R u84 Z2701 84),Z3860⟩,⟨⟨Z531,(R Z5201 u112 112),Z531,Z531⟩,⟨(R u126 Z1539 126),(R (R Z6839 u28 28) u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4225 u112 112)⟩,⟨⟨(R u71 Z751 71),(R (R Z5328 u93 93) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z7134 u28 28) u74 74) u92 92),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,Z3357,(R Z4480 u100 100)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5490 u112 112) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2241 u105 105),(R (R (R Z7595 u28 28) u52 52) u92 92),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3614,(R Z4787 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4820 u93 93) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5529 u93 93) u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u46 Z2456 46),(R (R Z7734 u28 28) u92 92),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3670⟩,⟨⟨(R u7 Z338 7),Z4964,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1227 84),(R (R Z5702 u100 100) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u63 Z2836 63),Z3985⟩,⟨⟨Z620,(R (R Z5231 u93 93) u117 117),Z620,Z620⟩,⟨Z1585,Z6925,Z1585,Z1585⟩,(R u121 Z3059 121),(R Z4297 u117 117)⟩,⟨⟨(R Z808 u112 112),Z5385,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u7 Z1990 7),(R (R Z7254 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4845 u100 100) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z5579 u93 93),Z1119,Z1119⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7762 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u71 Z370 71),Z4989,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5841 u112 112) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2888,Z4059⟩,⟨⟨Z681,(R Z5256 u100 100),Z681,Z681⟩,⟨Z1641,(R (R Z6995 u28 28) u92 92),Z1641,Z1641⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4358⟩,⟨⟨(R u65 Z854 65),(R Z5412 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,(R (R Z7357 u28 28) u92 92),Z2030,Z2030⟩,Z3503,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4896,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5632 u112 112) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2652,Z3826⟩,⟨⟨(R Z462 u42 42),(R Z5040 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1387,(R (R Z6721 u28 28) u92 92),Z1387,Z1387⟩,Z2924,Z4114⟩,⟨⟨(R u7 Z722 7),Z5305,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,(R Z7070 u74 74),Z1773,Z1773⟩,Z3325,(R Z4423 u100 100)⟩,⟨⟨(R Z938 u20 20),Z5441,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2204,(R (R Z7502 u28 28) u92 92),Z2204,Z2204⟩,Z3568,Z4768⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4939,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1198,(R Z5675 u100 100),Z1198,Z1198⟩,(R (R Z2740 u54 54) u61 61),Z3864⟩,⟨⟨Z541,Z5206,Z541,Z541⟩,⟨(R u126 Z1545 126),(R (R Z6845 u28 28) u92 92),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4239 u117 117)⟩,⟨⟨Z771,(R Z5338 u93 93),Z771,Z771⟩,⟨(R Z1894 u38 38),(R (R Z7165 u52 52) u74 74),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3375,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u84 Z1008 84),(R Z5496 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z7645 u28 28) u92 92),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3619,Z4794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5512 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z7651 u28 28) u92 92),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R u71 Z327 71),(R Z4948 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R (R Z5688 u100 100) u112 112),Z1212,Z1212⟩,(R u126 (R u102 Z2812 102) 126),Z3881⟩,⟨⟨Z547,(R Z5215 u112 112),Z547,Z547⟩,⟨Z1555,(R Z6881 u52 52),Z1555,Z1555⟩,(R u57 Z3022 57),(R Z4259 u93 93)⟩,⟨⟨Z780,(R Z5348 u117 117),Z780,Z780⟩,⟨(R u102 (R u98 Z1957 98) 102),Z7197,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,Z3384,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4826 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R Z5557 u93 93),Z1079,Z1079⟩,⟨Z2507,(R (R Z7740 u28 28) u92 92),Z2507,Z2507⟩,Z3716⟩,⟨⟨(R u7 Z343 7),(R Z4974 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R Z5800 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u63 Z2842 63),Z3999⟩,⟨⟨(R u109 Z638 109),(R Z5240 u112 112),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1604 u127 127),(R (R Z6949 u28 28) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4307⟩,⟨⟨(R u1 Z817 1),(R Z5398 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),(R Z7285 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3443,(R Z4668 u112 112)⟩⟩,⟨⟨⟨Z163,Z4873,Z163,Z163⟩,⟨Z1127,(R (R Z5592 u100 100) u114 114),Z1127,Z1127⟩,⟨Z2632,(R Z7789 u52 52),Z2632,Z2632⟩,Z3786⟩,⟨⟨(R u1 Z396 1),(R (R Z4998 u100 100) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R Z5848 u112 112) u117 117),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,Z2909,Z4071⟩,⟨⟨(R Z702 u110 110),Z5283,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1654 u92 92),(R Z7007 u52 52),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u126 Z3301 126),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z873,(R (R Z5424 u93 93) u112 112),Z873,Z873⟩,⟨Z2048,(R (R Z7434 u28 28) u92 92),Z2048,Z2048⟩,Z3522,Z4736⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4924,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1165 71),(R Z5638 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2660,Z3835⟩,⟨⟨Z512,(R Z5047 u117 117),Z512,Z512⟩,⟨(R Z1392 u92 92),(R (R Z6783 u28 28) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2929,(R Z4199 u93 93)⟩,⟨⟨(R u71 Z739 71),Z5318,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1808,(R (R (R Z7097 u28 28) u74 74) u92 92),Z1808,Z1808⟩,Z3335,Z4451⟩,⟨⟨(R u84 Z948 84),(R (R Z5450 u100 100) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z2220 108),(R (R Z7568 u28 28) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3579,(R Z4778 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4807 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5517 u93 93) u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2401,(R (R Z7690 u28 28) u92 92),Z2401,Z2401⟩,Z3656⟩,⟨⟨(R u71 Z331 71),Z4953,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),(R (R Z5693 u100 100) u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2826,Z3885⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5219,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u63 Z1560 63),(R Z6894 u74 74),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u57 Z3032 57),(R Z4285 u112 112)⟩,⟨⟨Z790,(R (R Z5357 u100 100) u114 114),Z790,Z790⟩,⟨(R u102 (R u98 Z1969 98) 102),(R (R Z7217 u28 28) u92 92),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3390,(R Z4600 u114 114)⟩⟩,⟨⟨⟨Z88,Z4833,Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5569 u93 93) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2518 57),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3742⟩,⟨⟨(R u71 Z363 71),(R Z4979 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R Z5805 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2858,(R Z4026 u114 114)⟩,⟨⟨Z654,Z5245,Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6968,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u108 Z3114 108),(R Z4322 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5403 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2013 71),Z7300,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3469,(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4886 u112 112),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u7 Z1135 7),(R Z5596 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2639,Z3803⟩,⟨⟨(R u65 Z427 65),Z5024,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5855 u114 114),Z1358,Z1358⟩,Z2914,(R Z4099 u114 114)⟩,⟨⟨(R u7 Z707 7),(R Z5295 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z7021,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3317,(R (R Z4400 u93 93) u114 114)⟩,⟨⟨(R Z887 u20 20),(R Z5429 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z2059 102),(R (R Z7448 u28 28) u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3534,Z4742⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4931 u114 114),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u71 Z1172 71),(R Z5643 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2664,Z3854⟩,⟨⟨Z520,Z5054,Z520,Z520⟩,⟨(R (R Z1470 u30 30) u61 61),Z6818,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2945 57),(R Z4208 u100 100)⟩,⟨⟨(R u71 Z746 71),Z5324,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u97 97),(R (R (R Z7130 u28 28) u74 74) u92 92),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3352,(R Z4477 u100 100)⟩,⟨⟨Z969,(R Z5477 u117 117),Z969,Z969⟩,⟨(R u108 Z2224 108),(R (R Z7591 u28 28) u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3594,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4814 u93 93) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1044,Z1044⟩,⟨(R u109 Z2438 109),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3665⟩,⟨⟨(R u7 Z335 7),(R Z4960 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,(R (R Z5698 u100 100) u117 117),Z1224,Z1224⟩,Z2832,(R Z3927 u100 100)⟩,⟨⟨(R u108 Z590 108),(R Z5226 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u63 Z1569 63),Z6920,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 Z3047 121),(R Z4291 u114 114)⟩,⟨⟨Z805,(R Z5361 u100 100),Z805,Z805⟩,⟨(R u7 Z1984 7),(R (R Z7250 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3417,Z4610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4842 u100 100) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5574 u93 93) u114 114),Z1108,Z1108⟩,⟨(R u121 Z2548 121),(R (R Z7758 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R u71 Z367 71),Z4986,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R Z5838 u112 112) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2876 u127 127),Z4039⟩,⟨⟨Z663,(R Z5253 u100 100),Z663,Z663⟩,⟨Z1634,Z6985,Z1634,Z1634⟩,(R u126 Z3208 126),(R Z4347 u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5408 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),(R (R Z7353 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3498,Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4891 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5621 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2644,Z3818⟩,⟨⟨Z452,(R Z5037 u112 112),Z452,Z452⟩,⟨Z1379,(R Z5864 u117 117),Z1379,Z1379⟩,Z2921,Z4110⟩,⟨⟨(R u7 Z716 7),(R Z5300 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1768,(R (R (R Z7058 u28 28) u74 74) u92 92),Z1768,Z1768⟩,Z3321,(R Z4415 u93 93)⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z5437 u114 114),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R u57 Z2099 57),(R Z7459 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3563,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,Z5650,Z1184,Z1184⟩,(R u84 Z2710 84),Z3861⟩,⟨⟨Z535,(R Z5202 u114 114),Z535,Z535⟩,⟨(R u126 Z1541 126),(R (R Z6841 u28 28) u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2955 121),(R Z4227 u112 112)⟩,⟨⟨Z758,(R (R Z5333 u93 93) u112 112),Z758,Z758⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R (R Z7135 u28 28) u52 52) u74 74) u92 92),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,Z3359,(R (R Z4485 u100 100) u112 112)⟩,⟨⟨(R u84 Z1002 84),(R Z5491 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z7596 u28 28) u92 92),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3615,Z4790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4821 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5530 u93 93) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u46 Z2458 46),(R (R Z7735 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3689⟩,⟨⟨(R u7 Z339 7),(R Z4966 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R (R Z5703 u100 100) u117 117),Z1228,Z1228⟩,Z2837,Z3987⟩,⟨⟨(R Z621 u45 45),(R Z5232 u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1600 u93 93),Z6934,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z3060 121),(R Z4298 u117 117)⟩,⟨⟨(R Z809 u112 112),(R Z5386 u117 117),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u7 Z1992 7),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4846 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R (R Z5582 u93 93) u117 117),Z1123,Z1123⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z7766 u28 28) u52 52) u92 92),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3780⟩,⟨⟨Z387,(R Z4993 u100 100),Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5843 u112 112) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4060⟩,⟨⟨Z686,(R Z5279 u114 114),Z686,Z686⟩,⟨Z1642,(R (R Z6996 u28 28) u92 92),Z1642,Z1642⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4371 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5413 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2035,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2035,Z2035⟩,Z3505,Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4899 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5633 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2655,Z3827⟩,⟨⟨(R Z464 u42 42),(R Z5042 u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1388 u92 92),(R (R (R Z6738 u28 28) u74 74) u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2925,Z4115⟩,⟨⟨(R u7 Z723 7),(R Z5307 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R (R (R Z7072 u28 28) u74 74) u92 92),Z1782,Z1782⟩,Z3326,(R Z4424 u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z5445 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2207,(R (R Z7512 u28 28) u92 92),Z2207,Z2207⟩,Z3570,Z4769⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4943,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R (R Z5676 u100 100) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2741 u54 54) u61 61),Z3866⟩,⟨⟨Z543,(R Z5208 u93 93),Z543,Z543⟩,⟨(R u126 Z1546 126),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z3018,Z4245⟩,⟨⟨Z774,(R Z5340 u100 100),Z774,Z774⟩,⟨(R u109 (R u102 Z1899 102) 109),Z7182,(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,Z3376,(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R u84 Z1009 84),(R Z5497 u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R Z7646 u28 28) u92 92),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,Z3620,(R Z4795 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24243 ok24243)
