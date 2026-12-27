import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s23720 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14227767307) (lf 286725) (lf 286725)) (node (lf 837764100167843978) (lf 954868681233039424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1728707) (lf 7969930263337716285448) (lf 1728707) (lf 1728707)) (lf 3227907)) (node (node (lf 1400971) (lf 864776898818342940) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 1035944470984310868) (lf 3959857203) (lf 3959857203)) (node (lf 1810589) (lf 828753600967917590) (lf 1810589) (lf 1810589)) (lf 3375425)) (node (node (lf 10182981046450943836164) (lf 1117009263874179112) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953575601) (lf 1103512761596231716) (lf 12953575601) (lf 12953575601)) (node (lf 13208364209916567371846) (lf 7969786164642314584102) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3506553)) (node (node (lf 14966841503) (lf 123151745384500) (lf 14966841503) (lf 14966841503)) (node (lf 114912455598217) (lf 7969660047360073564168) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 972885284000301124) (lf 2023669) (lf 2023669)) (lf 1116987274916986924))) (node (node (node (lf 1597579) (lf 15301959780) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 1116998269160849472) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834291348) (lf 6272640659568023879692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326221)) (node (node (lf 1187979) (lf 954848891365916700) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 1117018059967381604) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457315920) (lf 7969876227838769135638) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342667)) (node (node (lf 1220745) (lf 900814488306352172) (lf 1220745) (lf 1220745)) (node (lf 55530505150531) (lf 1103512761998884906) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273269289) (lf 972868784883286054) (lf 57731273269289) (lf 57731273269289)) (lf 3506559)) (node (node (lf 11476967587) (lf 126452293746740) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094859710474) (lf 7010501413119470108680) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2040053) (lf 1071971072872398928) (lf 2040053) (lf 2040053)) (lf 9060728884))) (node (node (node (lf 10000343173) (lf 1106046) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 13422641224) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332425) (lf 6493929535256949604372) (lf 53332287332425) (lf 53332287332425)) (lf 3440925)) (node (node (lf 1140957193) (lf 94565113888808) (lf 1140957193) (lf 1140957193)) (node (lf 12953559227) (lf 1103478674856214536) (lf 12953559227) (lf 12953559227)) (node (lf 15504023779) (lf 7674755346455666966554) (lf 15504023779) (lf 15504023779)) (lf 3211609)) (node (node (lf 12550643867) (lf 11543347244) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276696404162) (lf 118759604838488) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 109412288176133265261609034) (lf 1071957877793341482) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 1008892087766876188)) (node (node (lf 125905692565637) (lf 109963645616186) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 765686708141637640) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812229816) (lf 936856480001867844) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116998268757737479))) (node (node (node (lf 1368199) (lf 900805692213329948) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 125352782102604) (lf 16040583343) (lf 16040583343)) (node (lf 14967087259) (lf 882786895523250196) (lf 14967087259) (lf 14967087259)) (lf 3375413)) (node (node (lf 1204243) (lf 12885426216) (lf 1204243) (lf 1204243)) (node (lf 106115691405487) (lf 1103478675795738646) (lf 106115691405487) (lf 106115691405487)) (node (lf 125909316706469) (lf 101166076182564) (lf 125909316706469) (lf 125909316706469)) (lf 3228009)) (node (node (lf 8117414155484147122316) (lf 11543756844) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745223) (lf 972891876573773904) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503516619794991923246) (lf 1044931877553094704) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154362794024)) (node (node (lf 26940786663433) (lf 136351925076026) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396644407632502259728) (lf 1071957875511640072) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 1044957166320730182) (lf 2007229) (lf 2007229)) (lf 123151745384459)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116556688949259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 123158187999296) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076869) (lf 8781695088973470040072) (lf 51133264076869) (lf 51133264076869)) (lf 3416479)) (node (node (lf 42334217805837) (lf 8412616103305648078876) (lf 42334217805837) (lf 42334217805837)) (node (lf 417811) (lf 14228111444) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 855785094336987158) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 14295474325) (lf 15033172008) (lf 14295474325) (lf 14295474325)) (node (lf 12953526449) (lf 101166210834470) (lf 12953526449) (lf 12953526449)) (node (lf 1108016365787996386) (lf 882806693175001126) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3375485)) (node (node (lf 1581213) (lf 1008922871206674484) (lf 1581213) (lf 1581213)) (node (lf 128107668971721) (lf 828744803935240200) (lf 128107668971721) (lf 128107668971721)) (node (lf 2023651) (lf 114361557975110) (lf 2023651) (lf 2023651)) (lf 109955995041803))) (node (node (node (lf 7158066364012550996100) (lf 15435874315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 8265096218100487585864) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973270551) (lf 7231889365801174908940) (lf 5973270551) (lf 5973270551)) (lf 3260687)) (node (node (lf 1695889) (lf 123155772080156) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909018) (lf 15435907174) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321425) (lf 8191291199919214952470) (lf 15101321425) (lf 15101321425)) (lf 3178833)) (node (node (lf 14564139157) (lf 11543150636) (lf 14564139157) (lf 14564139157)) (node (lf 55531042054213) (lf 1103496269726875696) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500509225) (lf 8560262118987189125158) (lf 66527500509225) (lf 66527500509225)) (lf 136348770959367)) (node (node (lf 12013854883) (lf 1032244) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 6272640657369000624136) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 1044957171689521246) (lf 2039929) (lf 2039929)) (lf 102263910383674))) (node (node (node (lf 11074117765) (lf 136348771008632) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1035944469373550668) (lf 4228243499) (lf 4228243499)) (node (lf 12691900407449987481672) (lf 7674584206371291693076) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3309861)) (node (node (lf 5435957257) (lf 105557411659816) (lf 5435957257) (lf 5435957257)) (node (lf 12953559197) (lf 134699301781512) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 747687702794911780) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 6862900449933387776138) (lf 954857687458938924) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026937276495052932) (lf 1103509464806129726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 882806693846089776) (lf 1941613) (lf 1941613)) (lf 10470121500)) (node (node (lf 125355399856260) (lf 102263037722682) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 792708305905909768) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 7969930296323065118788) (lf 1007723) (lf 1007723)) (lf 954873081225707592))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483658752028) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 16643981388) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060556288154) (lf 999880487445512212) (lf 122060556288154) (lf 122060556288154)) (lf 3506485)) (node (node (lf 1812127763) (lf 1008916274136809512) (lf 1812127763) (lf 1812127763)) (node (lf 105565935583390) (lf 1103473179177041956) (lf 105565935583390) (lf 105565935583390)) (node (lf 9003074085041039229124) (lf 1044936279626416164) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309935)) (node (node (lf 4228112407) (lf 1026926274868150324) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 1103512765085892696) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407076245678) (lf 8560226095687728234544) (lf 131407076245678) (lf 131407076245678)) (lf 327691)) (node (node (lf 57727649128485) (lf 8412616123096857378880) (lf 57727649128485) (lf 57727649128485)) (node (lf 1008921229322158224) (lf 7969849198544423469064) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153055660864929980) (lf 8781623070961850581072) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 9329000524)))) (node (node (node (node (lf 1335429) (lf 15033171975) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 125357211287616) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726246480931749908) (lf 7969660049559096819724) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178761)) (node (node (lf 95118293082253) (lf 1026906483658948636) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460461703188) (lf 1035951066711900256) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701855) (lf 936849887629803542) (lf 69825498701855) (lf 69825498701855)) (lf 3162439)) (node (node (lf 86871553228934) (lf 125352782102568) (lf 86871553228934) (lf 86871553228934)) (node (lf 5570601027) (lf 1103500667102363686) (lf 5570601027) (lf 5570601027)) (node (lf 1108016365787996326) (lf 972878685722574886) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3473789)) (node (node (lf 1843345) (lf 116556688949300) (lf 1843345) (lf 1843345)) (node (lf 1044953874766045380) (lf 7674521149379438624776) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1859763) (lf 130854232637510) (lf 1859763) (lf 1859763)) (lf 116557292929076))) (node (node (node (lf 2483101701) (lf 126453166358630) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 1008916274808094792) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1540282755513466902) (lf 8781442889593360089100) (lf 1540282755513466902) (lf 1540282755513466902)) (lf 3195157)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (node (lf 105015911276715) (lf 1032298) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345441489) (lf 6272631660065350516762) (lf 141302345441489) (lf 141302345441489)) (lf 3342673)) (node (node (lf 14564139145) (lf 837764095804915756) (lf 14564139145) (lf 14564139145)) (node (lf 97926681079912863791333380) (lf 104465953628222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 8781695105466144456742) (lf 136904835915977) (lf 136904835915977)) (lf 900805696441352220)) (node (node (lf 1351717) (lf 8265006138411358617658) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 747672309632122888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988130267224) (lf 7969876249829001691198) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 102263910547514))) (node (node (node (lf 13221798021) (lf 85769020833820) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 1026943867054456908) (lf 11879702695) (lf 11879702695)) (node (lf 136903762026697) (lf 7674593213570546450452) (lf 136903762026697) (lf 136903762026697)) (lf 3309863)) (node (node (lf 11879456909) (lf 8456142888) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956091) (lf 1103503963624030216) (lf 69823350956091) (lf 69823350956091)) (node (lf 59930162520101) (lf 828755800930730020) (lf 59930162520101) (lf 59930162520101)) (lf 3375461)) (node (node (lf 1279072873654468620) (lf 1026915280154820652) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1646665) (lf 1103509465208782916) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 972878686393663536) (lf 7315693645) (lf 7315693645)) (lf 94567328481320)) (node (node (lf 95668720124038) (lf 1008908578226700346) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966972619) (lf 855785093397463048) (lf 14966972619) (lf 14966972619)) (node (lf 893021) (lf 1071967769371164742) (lf 893021) (lf 893021)) (lf 1008916277022687304))) (node (node (node (lf 900799099506311300) (lf 837755299711893532) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 1008922871877861460) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 8560226080294565445652) (lf 6510321749) (lf 6510321749)) (lf 3424567)) (node (node (lf 12013723795) (lf 123151745384488) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 101166076616740) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 8191327236412815376420) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424627)) (node (node (lf 1302679) (lf 105561572507700) (lf 1302679) (lf 1302679)) (node (lf 57729259970569) (lf 630578719320277000) (lf 57729259970569) (lf 57729259970569)) (node (lf 958563) (lf 909831590682116158) (lf 958563) (lf 958563)) (lf 9060728872)) (node (node (lf 1400875) (lf 954868679756578880) (lf 1400875) (lf 1400875)) (node (lf 123159329702032) (lf 7674728314962298044424) (lf 123159329702032) (lf 123159329702032)) (lf 1720444884831944766) (lf 136348502523980)))) (node (node (node (node (lf 1335431) (lf 1117015861950873696) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786243596) (lf 12885770304) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834406084) (lf 6272586616372495335436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326217)) (node (node (lf 774698310208405636) (lf 8265096193911231774748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 170428463464486) (lf 136354475212896) (lf 170428463464486) (lf 170428463464486)) (node (lf 53332690018385) (lf 1071957876451164182) (lf 53332690018385) (lf 53332690018385)) (lf 3424585)) (node (node (lf 1237129) (lf 16643981352) (lf 1237129) (lf 1237129)) (node (lf 15235326147) (lf 134701583482922) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 855775193363628070) (lf 57731273498697) (lf 57731273498697)) (lf 3383707)) (node (node (lf 2617548835) (lf 15301640244) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766045320) (lf 693629114103578632) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 991349) (lf 1071967774337515594) (lf 991349) (lf 991349)) (lf 1105972))) (node (node (node (lf 2483200005) (lf 9329164394) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 9150611991234194735176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120901717) (lf 909828289194442764) (lf 8120901717) (lf 8120901717)) (lf 3195163)) (node (node (lf 1695903) (lf 136349911810076) (lf 1695903) (lf 1695903)) (node (lf 855787295844221082) (lf 134701181263908) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859683) (lf 7674611231267590848538) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 10404098780955983101962) (lf 109962706092076) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377215173) (lf 134703731900490) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425608) (lf 855785095679164458) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 85771235721244)) (node (node (lf 55528894308389) (lf 9150449853951027707962) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465227) (lf 8560036922513145774088) (lf 5436465227) (lf 5436465227)) (node (lf 141303956054201) (lf 1071961172301365310) (lf 141303956054201) (lf 141303956054201)) (lf 1035933476740448320))) (node (node (node (lf 319495) (lf 7822194192156302082076) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 123153758814284) (lf 12819226795) (lf 12819226795)) (node (lf 15101272265) (lf 8560081965106489327636) (lf 15101272265) (lf 15101272265)) (lf 3244331)) (node (node (lf 14026940553) (lf 102263037575208) (lf 14026940553) (lf 14026940553)) (node (lf 4228341807) (lf 1103478675124649996) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 792723699068698660) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506533)) (node (node (lf 12684861595) (lf 126455380754476) (lf 12684861595) (lf 12684861595)) (node (lf 40136939708425) (lf 134705073340486) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8560145030894435418160) (lf 1957999) (lf 1957999)) (lf 105562444922920)) (node (node (lf 1035923583015338118) (lf 125356808634426) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 936849886690279432) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105565) (lf 1071971067906097222) (lf 2105565) (lf 2105565)) (lf 1117002667811340360))) (node (node (node (lf 352267) (lf 8265006121918684200988) (lf 352267) (lf 352267)) (node (lf 105564995960976) (lf 125358553464916) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241820701) (lf 6125057705276382412822) (lf 6241820701) (lf 6241820701)) (lf 3473723)) (node (node (lf 29139004465171) (lf 1008922871206674472) (lf 29139004465171) (lf 29139004465171)) (node (lf 21475369008) (lf 1103496268921569316) (lf 21475369008) (lf 21475369008)) (node (lf 57731273252903) (lf 8560054953404329705510) (lf 57731273252903) (lf 57731273252903)) (lf 3408249)) (node (node (lf 12819095707) (lf 1026930672914726964) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745161) (lf 828743704423596040) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 1071961177267748926) (lf 811091) (lf 811091)) (lf 1008900883859898412)) (node (node (lf 90067113590792198824411146) (lf 12885524544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 679955) (lf 972852292208869384) (lf 679955) (lf 679955)) (lf 141303889002688) (lf 116555346771979))))) (node (node (node (node (node (lf 548869) (lf 14228217940) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 8560226073697495678984) (lf 1728659) (lf 1728659)) (lf 3260675)) (node (node (lf 1663115) (lf 900805692481929244) (lf 1663115) (lf 1663115)) (node (lf 3557187603) (lf 14227947604) (lf 3557187603) (lf 3557187603)) (node (lf 15101305045) (lf 747680006213517334) (lf 15101305045) (lf 15101305045)) (lf 3408193)) (node (node (lf 14295408787) (lf 116556688949288) (lf 14295408787) (lf 14295408787)) (node (lf 17248559295) (lf 1103475378334548006) (lf 17248559295) (lf 17248559295)) (node (lf 13208364209916567371814) (lf 8560081975002093977638) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539321)) (node (node (lf 1302685) (lf 125351037075508) (lf 1302685) (lf 1302685)) (node (lf 128107668906181) (lf 8559955857719852957704) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007267) (lf 999906881764573252) (lf 2007267) (lf 2007267)) (lf 102258474123275))) (node (node (node (lf 1335443) (lf 1117018060974129252) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 954873077803089992) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973368903) (lf 828753600296828940) (lf 5973368903) (lf 5973368903)) (lf 3162383)) (node (node (lf 1187975) (lf 8412724189696705167388) (lf 1187975) (lf 1187975)) (node (lf 1531963) (lf 125352782151780) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098192) (lf 1044917583901933590) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391821)) (node (node (lf 1515669) (lf 94563100688428) (lf 1515669) (lf 1515669)) (node (lf 55531042021443) (lf 134702523875376) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 999890383050162214) (lf 66527500738633) (lf 66527500738633)) (lf 3539327)) (node (node (lf 12013838499) (lf 868404) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 738665110377365512) (lf 13893198019) (lf 13893198019)) (node (lf 2007269) (lf 999917876880851032) (lf 2007269) (lf 2007269)) (lf 8456142859))) (node (node (node (lf 11074084997) (lf 1032203) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 7231799298206673846292) (lf 66526963769429) (lf 66526963769429)) (lf 3473693)) (node (node (lf 3288473613) (lf 11543085096) (lf 3288473613) (lf 3288473613)) (node (lf 12685107373) (lf 134702523547656) (lf 12685107373) (lf 12685107373)) (node (lf 15369789635) (lf 6272640672762163413028) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 102815008776339) (lf 1116987273641558060) (lf 102815008776339) (lf 102815008776339)) (node (lf 954873085387358340) (lf 134705745166440) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288176133265261609002) (lf 8781505956480817807402) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1035913685262712860)) (node (node (lf 94569074278532) (lf 900822188511789114) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 8560054936911655288840) (lf 7449731147) (lf 7449731147)) (node (lf 9187586568371679461560) (lf 972885277557702724) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1116998269764829248))) (node (node (node (lf 1122313) (lf 85767007666204) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 15435874380) (lf 1450033) (lf 1450033)) (node (lf 14966939803) (lf 7674728321559367811092) (lf 14966939803) (lf 14966939803)) (lf 3391797)) (node (node (lf 1543675923) (lf 105561572507688) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405471) (lf 134702523662358) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307766132933) (lf 936849888569327652) (lf 130307766132933) (lf 130307766132933)) (lf 3391851)) (node (node (lf 2080595991) (lf 12482723892) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 1103509466014089296) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 1071953475719970864) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 126453166161960)) (node (node (lf 57727649128487) (lf 12483280954) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573321) (lf 7231979435594699227144) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941725) (lf 1071978764487606342) (lf 1941725) (lf 1941725)) (lf 123154631229516)))) (node (node (node (node (lf 1106053) (lf 1035951068658057312) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 9150593972437638709312) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 5534689831825006821388) (lf 48933972254741) (lf 48933972254741)) (lf 3449251)) (node (node (lf 80999653353768227677749252) (lf 109961632350236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 1026943867457142880) (lf 12550824099) (lf 12550824099)) (node (lf 6510338127) (lf 882806692101259286) (lf 6510338127) (lf 6510338127)) (lf 3547567)) (node (node (lf 14295408773) (lf 1117015860944044072) (lf 14295408773) (lf 14295408773)) (node (lf 17248559281) (lf 1103489671985922086) (lf 17248559281) (lf 17248559281)) (node (lf 9076870068535266394278) (lf 101166210400294) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391869)) (node (node (lf 1843357) (lf 1026937269984591924) (lf 1843357) (lf 1843357)) (node (lf 119311039013001) (lf 7010438362724686807048) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023635) (lf 118759604551750) (lf 2023635) (lf 2023635)) (lf 109960491499572))) (node (node (node (lf 1089541) (lf 15436177510) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 8486457146985404858440) (lf 130304007577741) (lf 130304007577741)) (node (lf 5570617367) (lf 7674611223571009454092) (lf 5570617367) (lf 5570617367)) (lf 3293455)) (node (node (lf 1302667) (lf 1008892086894460956) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957843482) (lf 136354877866086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248821471) (lf 8191327228716233981974) (lf 17248821471) (lf 17248821471)) (lf 3211601)) (node (node (lf 1515657) (lf 1116987273641361452) (lf 1515657) (lf 1515657)) (node (lf 55531042086981) (lf 1103500667773452336) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004680) (lf 8781623047872106397734) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 85770966990876)) (node (node (lf 15235080355) (lf 7379562422871689527354) (lf 15235080355) (lf 15235080355)) (node (lf 51132458688581) (lf 6494001586253917896712) (lf 51132458688581) (lf 51132458688581)) (node (lf 1693419988130267224) (lf 1071978769453793374) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 12482723851))) (node (node (node (lf 13221601413) (lf 85767007567900) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 116555346772044) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 6494001592850987663380) (lf 123709622493385) (lf 123709622493385)) (lf 3162407)) (node (node (lf 5436219409) (lf 123151745187880) (lf 5436219409) (lf 5436219409)) (node (lf 12684992669) (lf 1103492968507588616) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 7969741127546529169444) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 1286173) (lf 8412724198492798189612) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404100) (lf 134703328313412) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315742821) (lf 101166881488944) (lf 7315742821) (lf 7315742821)) (lf 1116978478555529244)) (node (node (lf 125355869642884) (lf 954865382698156090) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448523) (lf 7674638242969750470664) (lf 14027448523) (lf 14027448523)) (node (lf 1007675) (lf 8560226106682844512324) (lf 1007675) (lf 1007675)) (lf 954873081494143048))) (node (node (node (lf 9740205152082650513412) (lf 10469408796) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11215841098488869093392) (lf 1032268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960373571738) (lf 1044916484390305812) (lf 120960373571738) (lf 120960373571738)) (lf 3522869)) (node (node (lf 10134659219) (lf 1026930672914726952) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299262110) (lf 1103475378200330276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041039229092) (lf 1071957877390688292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3482023)) (node (node (lf 6375596055) (lf 1035933474257109044) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1103509466953613406) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040706222) (lf 8560262124484747264048) (lf 16040706222) (lf 16040706222)) (lf 1138728)) (node (node (lf 57727112224777) (lf 900825485704495168) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912791167120) (lf 8560145008904202862600) (lf 114912791167120) (lf 114912791167120)) (node (lf 69826438225983) (lf 8560289168072744091736) (lf 69826438225983) (lf 69826438225983)) (lf 1105996)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 1026926276613275712) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400518164) (lf 6272568601973985820684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211529)) (node (node (lf 95118293049477) (lf 85769021128732) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387172460461588500) (lf 126458870415456) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8523603999) (lf 972878684648833046) (lf 8523603999) (lf 8523603999)) (lf 3227975)) (node (node (lf 1237141) (lf 15435874344) (lf 1237141) (lf 1237141)) (node (lf 5033746499) (lf 1103509463195516966) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 999900283486847014) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506557)) (node (node (lf 1843393) (lf 1026943867054456884) (lf 1843393) (lf 1843393)) (node (lf 972891882211803272) (lf 7969669054559328321544) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1728691) (lf 936859785516154954) (lf 1728691) (lf 1728691)) (lf 116553870114827))) (node (node (node (lf 4630585349) (lf 868363) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 855785093665898508) (lf 1777753) (lf 1777753)) (lf 3227925)) (node (node (lf 1433735) (lf 1035913684658733084) (lf 1433735) (lf 1433735)) (node (lf 105015911211163) (lf 136347898544234) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272273) (lf 6493992588950267789338) (lf 15101272273) (lf 15101272273)) (lf 3375445)) (node (node (lf 972878684649324680) (lf 8412580083304722071596) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111478853827) (lf 134702926594110) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835899593) (lf 828759099868315690) (lf 136904835899593) (lf 136904835899593)) (lf 900805692213133323)) (node (node (lf 55528894275619) (lf 8412580091001303466042) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939109294114947084) (lf 7453232278088559411208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905775456441) (lf 972881979022819390) (lf 136905775456441) (lf 136905775456441)) (lf 900825487650652224))) (node (node (node (lf 1105927) (lf 10469310492) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 1035951066443415628) (lf 12819243183) (lf 12819243183)) (node (lf 14564368585) (lf 8560036929110215540756) (lf 14564368585) (lf 14564368585)) (lf 3326247)) (node (node (lf 14026940557) (lf 864793387331960872) (lf 14026940557) (lf 14026940557)) (node (lf 4362592303) (lf 1103509461182251016) (lf 4362592303) (lf 4362592303)) (node (lf 55531981545509) (lf 7010528450110397169700) (lf 55531981545509) (lf 55531981545509)) (lf 3391845)) (node (node (lf 10478164980977407000588) (lf 125355869110316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453701) (lf 1103512763743715396) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 999900284157935664) (lf 7315693613) (lf 7315693613)) (lf 9060122664)) (node (node (lf 1035923583015338118) (lf 123157785346106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 882806691161735176) (lf 16040714443) (lf 16040714443)) (node (lf 1711434936395595868) (lf 972891874627551302) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1035937874518523976))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (node (lf 105564995961004) (lf 123159530176596) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321741) (lf 8560262109091584475156) (lf 6510321741) (lf 6510321741)) (lf 3522871)) (node (node (lf 14161207443) (lf 125351037075496) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028272) (lf 1103489671851704356) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 8560262117887677497380) (lf 1892455) (lf 1892455)) (lf 3506547)) (node (node (lf 1564831) (lf 109956263641140) (lf 1564831) (lf 1564831)) (node (lf 57730333810761) (lf 5534689829625983565832) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007715) (lf 936853188446388286) (lf 1007715) (lf 1007715)) (lf 900814492802809900)) (node (node (lf 58827831877675) (lf 1008911876090331200) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 7969876220142187741192) (lf 1728595) (lf 1728595)) (lf 17249018081) (lf 1008922873824018516)))) (node (node (node (node (lf 1597575) (lf 123154363039840) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 105561572851776) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 7010456379322219577356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178765)) (node (node (lf 253969) (lf 8412670146501176623132) (lf 253969) (lf 253969)) (node (lf 170428463464470) (lf 15033417824) (lf 170428463464470) (lf 170428463464470)) (node (lf 12986944728738600517712) (lf 855766397270605846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162443)) (node (node (lf 1515671) (lf 1032232) (lf 1515671) (lf 1515671)) (node (lf 14161633475) (lf 1103492970789290026) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 8191210143922015158310) (lf 57731273498665) (lf 57731273498665)) (lf 3408255)) (node (node (lf 2885984291) (lf 1117018059967332404) (lf 2885984291) (lf 2885984291)) (node (lf 8560262142083443753096) (lf 6125057697579801018376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 958565) (lf 972891881070067792) (lf 958565) (lf 958565)) (lf 425995))) (node (node (node (lf 4630683653) (lf 16644104312) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1026930674659786824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510288969) (lf 936849886958714892) (lf 6510288969) (lf 6510288969)) (lf 3244315)) (node (node (lf 1695919) (lf 10470015004) (lf 1695919) (lf 1695919)) (node (lf 855787295844155546) (lf 1103464381204840456) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6913040483) (lf 101165405093914) (lf 6913040483) (lf 6913040483)) (lf 3539285)) (node (node (lf 10671595675) (lf 900814491930394668) (lf 10671595675) (lf 10671595675)) (node (lf 117111478853765) (lf 134704134553680) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080093896) (lf 936849888971980842) (lf 136355080093896) (lf 136355080093896)) (lf 954848888546885643)) (node (node (lf 55528894341157) (lf 900822185156345914) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 8781397851398063046664) (lf 5436465223) (lf 5436465223)) (node (lf 136904835801273) (lf 7969930293024530235454) (lf 136904835801273) (lf 136904835801273)) (lf 12886007872))) (node (node (node (lf 581639) (lf 774704904928591900) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 125351439925324) (lf 16040452267) (lf 16040452267)) (node (lf 16711950553) (lf 101165002440724) (lf 16711950553) (lf 16711950553)) (lf 3457325)) (node (node (lf 1450129) (lf 1008911876090232872) (lf 1450129) (lf 1450129)) (node (lf 8523341883) (lf 134702523580428) (lf 8523341883) (lf 8523341883)) (node (lf 107598678058756990325784612) (lf 7969786163542802956324) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359079)) (node (node (lf 10537312397) (lf 11543593004) (lf 10537312397) (lf 10537312397)) (node (lf 48933703852103) (lf 134705744511046) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 8781505959779352690736) (lf 69826438324327) (lf 69826438324327)) (lf 9060319272)) (node (node (lf 26940786663461) (lf 1026922978078392378) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395921) (lf 972878683709308936) (lf 53331750395921) (lf 53331750395921)) (node (lf 2105533) (lf 999917870841004102) (lf 2105533) (lf 2105533)) (lf 109960223506504))) (node (node (node (lf 614411) (lf 8486367050803601473564) (lf 614411) (lf 614411)) (node (lf 105564995944592) (lf 9150611997831264501844) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241755165) (lf 6272631657866327261206) (lf 6241755165) (lf 6241755165)) (lf 3506491)) (node (node (lf 46732801187861) (lf 1026937269984591912) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575613) (lf 1103500666968145956) (lf 12953575613) (lf 12953575613)) (node (lf 61029808365639) (lf 828759099599880230) (lf 61029808365639) (lf 61029808365639)) (lf 3424633)) (node (node (lf 14966579355) (lf 13422362676) (lf 14966579355) (lf 14966579355)) (node (lf 99135754527527676485877768) (lf 7231790284410349322248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 811059) (lf 107764488126532) (lf 811059) (lf 811059)) (lf 94567328989228)) (node (node (lf 102816082665643) (lf 1116998268757835840) (lf 102816082665643) (lf 102816082665643)) (node (lf 1745107) (lf 999873890375745544) (lf 1745107) (lf 1745107)) (lf 3162371) (lf 116557561544788))))) (node (node (node (node (node (lf 548883) (lf 1117009264881107028) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 954868682575216704) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8191327221019652587528) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 1155085) (lf 7822320292945868685340) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 116556689129556) (lf 483379) (lf 483379)) (node (lf 15101304989) (lf 828759098526138390) (lf 15101304989) (lf 15101304989)) (lf 3440961)) (node (node (lf 117108525670547) (lf 1026943867054456872) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559225) (lf 1103478676869480486) (lf 12953559225) (lf 12953559225)) (node (lf 13208337187768711561254) (lf 8781442903887011250214) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3187075)) (node (node (lf 1581215) (lf 7114162228) (lf 1581215) (lf 1581215)) (node (lf 119310502109321) (lf 6124994647185017716744) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007251) (lf 1044942878038360132) (lf 2007251) (lf 2007251)) (lf 105557411659787))) (node (node (node (lf 1597587) (lf 126453166194790) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1008916274136842312) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376071239) (lf 828755799320117260) (lf 6376071239) (lf 6376071239)) (lf 3211535)) (node (node (lf 1302673) (lf 8486511165991677591580) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179345) (lf 1071939182068809750) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 1777813) (lf 1008900880973856812) (lf 1777813) (lf 1777813)) (node (lf 46734412161093) (lf 1103489672657010736) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738601) (lf 7969930279830390702118) (lf 66527500738601) (lf 66527500738601)) (lf 9060024331)) (node (node (lf 15235063971) (lf 8456585268) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 7969732104954111623176) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007253) (lf 1044953873154637912) (lf 2007253) (lf 2007253)) (lf 864793392365174842))) (node (node (node (lf 13221568645) (lf 1138814) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 13422805064) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 6125057704176870785044) (lf 66526426865737) (lf 66526426865737)) (lf 3522845)) (node (node (lf 5435957261) (lf 1116987273641295912) (lf 5435957261) (lf 5435957261)) (node (lf 12685107357) (lf 101164197568520) (lf 12685107357) (lf 12685107357)) (node (lf 15369789603) (lf 6494001601647080685604) (lf 15369789603) (lf 15369789603)) (lf 3375457)) (node (node (lf 12550660251) (lf 954857686116761644) (lf 12550660251) (lf 12550660251)) (node (lf 1026930679425286276) (lf 134706147819630) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288167125515646877738) (lf 7969903260431649685546) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10470088732)) (node (node (lf 125355869642914) (lf 102261695545402) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 828759097586614280) (lf 6375989319) (lf 6375989319)) (node (lf 9445854496202495295672) (lf 1044942872669372484) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1116998270033264704))) (node (node (node (lf 9740061023700435124228) (lf 954848888547082268) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416622121) (lf 868428) (lf 35737416622121) (lf 35737416622121)) (node (lf 122060556353738) (lf 936830091722801172) (lf 122060556353738) (lf 122060556353738)) (lf 3424565)) (node (node (lf 1812111379) (lf 109956263641128) (lf 1812111379) (lf 1812111379)) (node (lf 864796144299262110) (lf 1103509462121775126) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108474179749) (lf 972878685588357156) (lf 128108474179749) (lf 128108474179749)) (lf 3457387)) (node (node (lf 4228112411) (lf 102263037575220) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 1103512764549021776) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040902862) (lf 8781560002974881234992) (lf 16040902862) (lf 16040902862)) (lf 9329000488)) (node (node (lf 57727112241161) (lf 1116994970625966138) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085524113) (lf 855758700689211400) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941693) (lf 1071984262045827142) (lf 1941693) (lf 1941693)) (lf 7114162183)))) (node (node (node (node (lf 1138821) (lf 1035951068926492768) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1008911878103760960) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 828743704692031500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3547567)) (node (node (lf 81000833945388945089052676) (lf 954848888547278876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (node (lf 8523620447) (lf 101165136658454) (lf 8523620447) (lf 8523620447)) (lf 3227973)) (node (node (lf 954848892909928580) (lf 15301640232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9445602264933595545776) (lf 134701315047462) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071984270166999206) (lf 909828290939273254) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3416479)) (node (node (lf 12953297041) (lf 14227767348) (lf 12953297041) (lf 12953297041)) (node (lf 128107132035209) (lf 675614715594063880) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023603) (lf 122058139484230) (lf 2023603) (lf 2023603)) (lf 5100699659))) (node (node (node (lf 872488965) (lf 1117019160754192486) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 116561655005256) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375923735) (lf 828759097855049740) (lf 6375923735) (lf 6375923735)) (lf 3326223)) (node (node (lf 1433739) (lf 1026906484061798428) (lf 1433739) (lf 1433739)) (node (lf 11585104749883086422042) (lf 15436071014) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305049) (lf 8560262110191096102934) (lf 15101305049) (lf 15101305049)) (lf 3244369)) (node (node (lf 1777801) (lf 94566456131628) (lf 1777801) (lf 1777801)) (node (lf 55531042021381) (lf 1103503966308384816) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835916005) (lf 8560289140584953397286) (lf 136904835916005) (lf 136904835916005)) (lf 85771235426332)) (node (node (lf 15235113123) (lf 864793388137316410) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 828753600028393480) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307144808) (lf 1071984267011932264) (lf 206716307144808) (lf 206716307144808)) (lf 12483387450))) (node (node (node (lf 11074183301) (lf 954848888546983964) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 14227767372) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 828753600833699860) (lf 136904298930389) (lf 136904298930389)) (lf 3211559)) (node (node (lf 9731940489) (lf 426024) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 1103496267042521096) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 8560036937906308562980) (lf 57731139264581) (lf 57731139264581)) (lf 3514795)) (node (node (lf 15944730714125) (lf 1008900881645305900) (lf 15944730714125) (lf 15944730714125)) (node (lf 6912811079) (lf 1103496271069052996) (lf 6912811079) (lf 6912811079)) (node (lf 7315742797) (lf 909828291610361904) (lf 7315742797) (lf 7315742797)) (lf 85770967695388)) (node (node (lf 6912548903) (lf 116560715481146) (lf 6912548903) (lf 6912548903)) (node (lf 14966989007) (lf 7969786148149640167432) (lf 14966989007) (lf 14966989007)) (node (lf 1007725) (lf 8191327254005001420868) (lf 1007725) (lf 1007725)) (lf 1008916276754251848))) (node (node (node (lf 13490004101) (lf 85770363109404) (lf 13490004101) (lf 13490004101)) (node (lf 106114751783085) (lf 8412724220483030745172) (lf 106114751783085) (lf 106114751783085)) (node (lf 122059885199514) (lf 7969930269934786052116) (lf 122059885199514) (lf 122059885199514)) (lf 3359031)) (node (node (lf 10403094675) (lf 13422362664) (lf 10403094675) (lf 10403094675)) (node (lf 105565935485086) (lf 1103478676735262756) (lf 105565935485086) (lf 105565935485086)) (node (lf 9003056068993060733092) (lf 8560145024297365651492) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359091)) (node (node (lf 6375858207) (lf 12885426228) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745221) (lf 1103512766159634536) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407076245678) (lf 882809992917844030) (lf 131407076245678) (lf 131407076245678)) (lf 136348502523944)) (node (node (lf 57727649128457) (lf 109964048269376) (lf 57727649128457) (lf 57727649128457)) (node (lf 123159329751184) (lf 8781505937789120135176) (lf 123159329751184) (lf 123159329751184)) (node (lf 1720444884832075870) (lf 8781695132953935151192) (lf 1720444884832075870) (lf 1720444884832075870)) (lf 622603)))) (node (node (node (node (lf 1138823) (lf 15033171979) (lf 1138823) (lf 1138823)) (node (lf 11068262641749675245580) (lf 126456722931776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510599237829) (lf 828744804203675660) (lf 121510599237829) (lf 121510599237829)) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 10469605404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228276247) (lf 15033253984) (lf 4228276247) (lf 4228276247)) (node (lf 123160269275294) (lf 999900282413105174) (lf 123160269275294) (lf 123160269275294)) (lf 3293511)) (node (node (lf 10134659209) (lf 868392) (lf 10134659209) (lf 10134659209)) (node (lf 13624713411) (lf 1103512761730449446) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1044936279760633894) (lf 1908841) (lf 1908841)) (lf 3539325)) (node (node (lf 1008911880251736208) (lf 15033172020) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1044949476249731208) (lf 8191029983444245594120) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1108019663920054450) (lf 972888582535184458) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 126452897726516))) (node (node (node (lf 1409392645) (lf 1138794) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 8486529204579442917448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288981) (lf 882806691430170636) (lf 6510288981) (lf 6510288981)) (lf 3277077)) (node (node (lf 1695879) (lf 10469851164) (lf 1695879) (lf 1695879)) (node (lf 102816351084699) (lf 16644030584) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821465) (lf 828753601236353050) (lf 17248821465) (lf 17248821465)) (lf 3391829)) (node (node (lf 1269787) (lf 864785693569187884) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 134703329247300) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080093924) (lf 7010555475006696325162) (lf 136355080093924) (lf 136355080093924)) (lf 900805696709787676)) (node (node (lf 29140078370853) (lf 8486367067296275890234) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114897932) (lf 7969741112153366380552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303956185305) (lf 999903577189695550) (lf 141303956185305) (lf 141303956185305)) (lf 1008911878707740736))) (node (node (node (lf 73735) (lf 85770363011100) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 123152416637004) (lf 16040468655) (lf 16040468655)) (node (lf 16711885013) (lf 792714902975676436) (lf 16711885013) (lf 16711885013)) (lf 3457321)) (node (node (lf 1187977) (lf 102261695397928) (lf 1187977) (lf 1187977)) (node (lf 4362592287) (lf 1103512759717183496) (lf 4362592287) (lf 4362592287)) (node (lf 57731139018789) (lf 828759099465662500) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 10537361557) (lf 9150611975841031946284) (lf 10537361557) (lf 10537361557)) (node (lf 48933166964805) (lf 134704133701702) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315497005) (lf 1044936280431722544) (lf 7315497005) (lf 7315497005)) (lf 9328558120)) (node (node (lf 126455045701766) (lf 1008908579568877626) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040845519) (lf 101164197134344) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 999913472794427462) (lf 2105589) (lf 2105589)) (lf 13422878792))) (node (node (node (lf 106507) (lf 837755301054070812) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 8486529211176512684116) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321693) (lf 8560289130689348747284) (lf 6510321693) (lf 6510321693)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 622632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21475369022) (lf 134701180829732) (lf 21475369022) (lf 21475369022)) (node (lf 61029942616135) (lf 828755801064947750) (lf 61029942616135) (lf 61029942616135)) (lf 3252619)) (node (node (lf 1826975) (lf 954873077803057204) (lf 1826975) (lf 1826975)) (node (lf 48933703852041) (lf 6124985639985762959368) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007699) (lf 972881985465417790) (lf 1007699) (lf 1007699)) (lf 94567328743468)) (node (node (lf 58827831894059) (lf 1026926274868248640) (lf 58827831894059) (lf 58827831894059)) (node (lf 696403) (lf 8560172030501967134728) (lf 696403) (lf 696403)) (lf 17249018049) (lf 1008922874092453972)))) (node (node (node (node (lf 1204363) (lf 125353654567012) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 7453178237092054122508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195149)) (node (node (lf 647215) (lf 954848890023739420) (lf 647215) (lf 647215)) (node (lf 170427658059798) (lf 126459138850916) (lf 170427658059798) (lf 170427658059798)) (node (lf 1585320401457348696) (lf 7969849206241004863510) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195211)) (node (node (lf 1777815) (lf 136347898544168) (lf 1777815) (lf 1777815)) (node (lf 15235375299) (lf 1103503965905731626) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 8560145025396877279270) (lf 66527500755017) (lf 66527500755017)) (lf 3441023)) (node (node (lf 2886000675) (lf 125352782102580) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 6493992579054663139336) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 999913478834339920) (lf 958549) (lf 958549)) (lf 136348502523956))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (node (lf 8120967257) (lf 972878683977744396) (lf 8120967257) (lf 8120967257)) (lf 3277083)) (node (node (lf 7600842271574581133446) (lf 864785690750451752) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846779546229620890) (lf 1103472077786349576) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181475939) (lf 936849887898239002) (lf 7181475939) (lf 7181475939)) (lf 3359063)) (node (node (lf 102814874558611) (lf 1026915279751970860) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571875973) (lf 114361558327376) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080077512) (lf 972878685991010346) (lf 136355080077512) (lf 136355080077512)) (lf 954848892238331932)) (node (node (lf 88255274378863047984037892) (lf 8265042167208377647162) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376005711) (lf 828755799051681800) (lf 6376005711) (lf 6376005711)) (node (lf 9445854497302812360920) (lf 8191327250706466537534) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 12885426187))) (node (node (node (lf 1122439) (lf 94568469331996) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 15301640268) (lf 12819226791) (lf 12819226791)) (node (lf 16711885001) (lf 936849887495585812) (lf 16711885001) (lf 16711885001)) (lf 3178801)) (node (node (lf 1712273) (lf 1026926274868150312) (lf 1712273) (lf 1712273)) (node (lf 69823216705567) (lf 134702523645972) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 8560081973902582349860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424615)) (node (node (lf 12684861581) (lf 1116987273641803820) (lf 12684861581) (lf 12684861581)) (node (lf 57729796874311) (lf 134706147213382) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324303) (lf 972874282441424944) (lf 69826438324303) (lf 69826438324303)) (lf 9328754728)) (node (node (lf 22542605918217) (lf 1035930177333149754) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553310987325458780586000) (lf 999900281473581064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007277) (lf 1044953867785797702) (lf 2007277) (lf 2007277)) (lf 116553870311435))) (node (node (node (lf 1155211) (lf 864776897476165660) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1026937271729553492) (lf 1466419) (lf 1466419)) (node (lf 1843421) (lf 828752501456273430) (lf 1843421) (lf 1843421)) (lf 3522875)) (node (node (lf 46732801122309) (lf 116555346772008) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691389105) (lf 1103503965503078436) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 7010555472807673069606) (lf 56631493189671) (lf 56631493189671)) (lf 3449251)) (node (node (lf 12819095703) (lf 109959619084340) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013061) (lf 666607516339306504) (lf 119311039013061) (lf 119311039013061)) (node (lf 679987) (lf 909834889216999492) (lf 679987) (lf 679987)) (lf 11543085067)) (node (node (lf 102815948431523) (lf 105561572606016) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 1044909887320539144) (lf 14295916739) (lf 14295916739)) (lf 3187075) (lf 14227767303))))) (node (node (node (node (node (lf 548899) (lf 116557293273172) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 1008911876761583680) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995625029) (lf 8560262102494514708488) (lf 51132995625029) (lf 51132995625029)) (lf 3326211)) (node (node (lf 42333143932933) (lf 8265042150715703230492) (lf 42333143932933) (lf 42333143932933)) (node (lf 417827) (lf 136353669906516) (lf 417827) (lf 417827)) (node (lf 14832803997) (lf 8781442895090918227990) (lf 14832803997) (lf 14832803997)) (lf 3473729)) (node (node (lf 10537312389) (lf 123152416636968) (lf 10537312389) (lf 10537312389)) (node (lf 12953559217) (lf 134702523793446) (lf 12953559217) (lf 12953559217)) (node (lf 131407277777063) (lf 855785095410728998) (lf 131407277777063) (lf 131407277777063)) (lf 3219847)) (node (node (lf 1286289) (lf 622644) (lf 1286289) (lf 1286289)) (node (lf 128106595131529) (lf 6493929528659879837704) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007219) (lf 111063023042630) (lf 2007219) (lf 2007219)) (lf 109960223064116))) (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 13422395464) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376071191) (lf 7010528436916257636364) (lf 6376071191) (lf 6376071191)) (lf 3244303)) (node (node (lf 1433745) (lf 1008892085552283676) (lf 1433745) (lf 1433745)) (node (lf 11585104751532957909034) (lf 15301853284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321433) (lf 7969930271034297679894) (lf 15101321433) (lf 15101321433)) (lf 3490125)) (node (node (lf 12416360585) (lf 94565113954348) (lf 12416360585) (lf 12416360585)) (node (lf 55530505183301) (lf 134701986136112) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139051561) (lf 8191327237512327004198) (lf 57731139051561) (lf 57731139051561)) (lf 1105931)) (node (node (lf 11476983971) (lf 16643981364) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 8560027915313891016712) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 1071975470918910040) (lf 16712130791) (lf 16712130791)) (lf 1035930178205564986))) (node (node (node (lf 10000375941) (lf 136348502573176) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1008922871206674508) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 738671707447132180) (lf 66526963769417) (lf 66526963769417)) (lf 3260709)) (node (node (lf 3288473609) (lf 94566456066088) (lf 3288473609) (lf 3288473609)) (node (lf 12953559213) (lf 1103489669972656136) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 828753601907441700) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 12550627475) (lf 116559775957036) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 134702925660222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176132714901618730) (lf 855785096081817648) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 10469212171)) (node (node (lf 1026915284114751620) (lf 12482871354) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 7010555456314998652936) (lf 7449731143) (lf 7449731143)) (node (lf 1040507) (lf 1071964470836248644) (lf 1040507) (lf 1040507)) (lf 105562176995392))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880834588) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605737) (lf 136347495776332) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060556353690) (lf 972858889278636052) (lf 122060556353690) (lf 122060556353690)) (lf 3473717)) (node (node (lf 5570207763) (lf 954873077803057192) (lf 5570207763) (lf 5570207763)) (node (lf 105565935583406) (lf 134702523695130) (lf 105565935583406) (lf 105565935583406)) (node (lf 130307497435301) (lf 999900283352629284) (lf 130307497435301) (lf 130307497435301)) (lf 3285391)) (node (node (lf 6375596059) (lf 105558217064500) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1103509466550960216) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040902830) (lf 7969930285327948841008) (lf 16040902830) (lf 16040902830)) (lf 1105960)) (node (node (lf 26940786647049) (lf 8265042170506912530496) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159329751240) (lf 7453340364479616499720) (lf 123159329751240) (lf 123159329751240)) (node (lf 1810621) (lf 8560262142076933308496) (lf 1810621) (lf 1810621)) (lf 7114162187)))) (node (node (node (node (lf 1204357) (lf 123154631311456) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 1026926275271098432) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 666609715362562060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3383707)) (node (node (lf 81000834017446539126980612) (lf 1008892084881031196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703204) (lf 9150612004428334268512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510338079) (lf 909828289865531414) (lf 6510338079) (lf 6510338079)) (lf 3342661)) (node (node (lf 253975) (lf 1117018059967332392) (lf 253975) (lf 253975)) (node (lf 4765294659) (lf 1103496269055787046) (lf 4765294659) (lf 4765294659)) (node (lf 1108013067185963174) (lf 936849888703545382) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3441021)) (node (node (lf 15101075613) (lf 1117009263874179124) (lf 15101075613) (lf 15101075613)) (node (lf 128107668906121) (lf 7453160220494521352200) (lf 128107668906121) (lf 128107668906121)) (node (lf 1859795) (lf 127555697705030) (lf 1859795) (lf 1859795)) (lf 9328754740))) (node (node (node (lf 1409359877) (lf 126452897923174) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 8412724213885960978504) (lf 130303739076749) (lf 130303739076749)) (node (lf 1540282755513466950) (lf 7010555458514021908492) (lf 1540282755513466950) (lf 1540282755513466950)) (lf 3178773)) (node (node (lf 1695883) (lf 125354795368476) (lf 1695883) (lf 1695883)) (node (lf 105016045559963) (lf 16643981418) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305041) (lf 8781623039076013375510) (lf 15101305041) (lf 15101305041)) (lf 3293521)) (node (node (lf 1777849) (lf 7822257251347178405932) (lf 1777849) (lf 1777849)) (node (lf 97926090784102505085681668) (lf 1103509463866605616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608659657) (lf 8781650069469870669862) (lf 128108608659657) (lf 128108608659657)) (lf 85771235524636)) (node (node (lf 8338730055520019054755) (lf 7822284280641524072506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140421) (lf 7010510420318724866056) (lf 51132727140421) (lf 51132727140421)) (node (lf 206716307144792) (lf 882809985267433534) (lf 206716307144792) (lf 206716307144792)) (lf 1116994971498381370))) (node (node (node (lf 13221666949) (lf 1008892084880736284) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 1117009263874179148) (lf 11879702699) (lf 11879702699)) (node (lf 15101272277) (lf 747678906701889556) (lf 15101272277) (lf 15101272277)) (lf 3227943)) (node (node (lf 1187981) (lf 136347495333928) (lf 1187981) (lf 1187981)) (node (lf 4362592315) (lf 1103500665089097736) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 8781397866791225835556) (lf 59930162520133) (lf 59930162520133)) (lf 3539297)) (node (node (lf 1279072873654468628) (lf 123156845821996) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 98531217785703672605851654) (lf 1103500669115629636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 936849889374634032) (lf 7315742765) (lf 7315742765)) (lf 85770362912779)) (node (node (lf 88859811084653856798556166) (lf 954865384040333370) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 8560081958509419560968) (lf 16040730831) (lf 16040730831)) (node (lf 1007709) (lf 8560262135479863541828) (lf 1007709) (lf 1007709)) (lf 1008916274136809483))) (node (node (node (lf 13490069641) (lf 7084387479601361141788) (lf 13490069641) (lf 13490069641)) (node (lf 106114751766673) (lf 8486511196778003169364) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810525) (lf 8191291198819703324692) (lf 1810525) (lf 1810525)) (lf 3408183)) (node (node (lf 10403111059) (lf 116553870311464) (lf 10403111059) (lf 10403111059)) (node (lf 105015844126878) (lf 134702523777060) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074083391570215076) (lf 7969930278730879074340) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 1302683) (lf 1116998268757737524) (lf 1302683) (lf 1302683)) (node (lf 48933166948361) (lf 7010393326728413020168) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 104465953243198) (lf 131407076245678) (lf 131407076245678)) (lf 136348770959400)) (node (node (lf 10920940892388331929636) (lf 900825487046672448) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1008921229322158224) (lf 882780298453483528) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884832075838) (lf 8781695136252470034526) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 1138764)))) (node (node (node (node (lf 1204359) (lf 15033524320) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 1035933475868033088) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307415701) (lf 6051225687487578062860) (lf 119311307415701) (lf 119311307415701)) (lf 3293449)) (node (node (lf 702640716170477700) (lf 85770363306012) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228177943) (lf 123153758896224) (lf 4228177943) (lf 4228177943)) (node (lf 1843297) (lf 1044936278686892054) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 12416376981) (lf 8456585256) (lf 12416376981) (lf 12416376981)) (node (lf 14161584323) (lf 1103489672254357546) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1071957877524906022) (lf 66527500755045) (lf 66527500755045)) (lf 3359103)) (node (node (lf 1335331) (lf 1117015860944044084) (lf 1335331) (lf 1335331)) (node (lf 1044953874296242312) (lf 7010456377123196321800) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007157) (lf 999910180299456586) (lf 2007157) (lf 2007157)) (lf 9329000500))) (node (node (node (lf 4630618117) (lf 136348770959466) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 125357748158536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973385289) (lf 101164465569804) (lf 5973385289) (lf 5973385289)) (lf 3162395)) (node (node (lf 1433759) (lf 85770363551772) (lf 1433759) (lf 1433759)) (node (lf 855787295844221098) (lf 134699302215688) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9445746397716005191888) (lf 8191102050933888303130) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3424597)) (node (node (lf 85231410240267290920763402) (lf 105564659515436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 16443179078) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108541542600) (lf 8560081977201117233194) (lf 128108541542600) (lf 128108541542600)) (lf 85767007469579)) (node (node (lf 55528357437477) (lf 105565599039546) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 8191102041038283653128) (lf 1695823) (lf 1695823)) (node (lf 141303956185273) (lf 1044939574134489150) (lf 141303956185273) (lf 141303956185273)) (lf 1035933476472012864))) (node (node (node (lf 188423) (lf 7379472334386467536924) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 15033172044) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930377) (lf 7969786154746709934100) (lf 136904298930377) (lf 136904298930377)) (lf 3195179)) (node (node (lf 11879456905) (lf 12482723880) (lf 11879456905) (lf 11879456905)) (node (lf 8523358271) (lf 1103472078054785036) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280644) (lf 7010555471708161441828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457381)) (node (node (lf 10537361549) (lf 1026915281496997932) (lf 10537361549) (lf 10537361549)) (node (lf 57729259987013) (lf 134704670638150) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 1071957878195994672) (lf 15906676909) (lf 15906676909)) (lf 102263909990440)) (node (node (lf 126455515504774) (lf 1026922976736215098) (lf 126455515504774) (lf 126455515504774)) (node (lf 1712209) (lf 909828288926007304) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 1044949469739221062) (lf 2105581) (lf 2105581)) (lf 13422911560))) (node (node (node (lf 221195) (lf 864776895462899740) (lf 221195) (lf 221195)) (node (lf 864788446912544912) (lf 1026937270387376212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241820749) (lf 828747003898052630) (lf 6241820749) (lf 6241820749)) (lf 3391803)) (node (node (lf 1220629) (lf 136347495530536) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 1103492970386636836) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 8191120071929467584550) (lf 61029942616103) (lf 61029942616103)) (lf 3375481)) (node (node (lf 10671579287) (lf 1008916274136809524) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 6493920521460625080328) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007667) (lf 999903583229689918) (lf 1007667) (lf 1007667)) (lf 954857688331354156)) (node (node (lf 58827831861283) (lf 105560230428736) (lf 58827831861283) (lf 58827831861283)) (node (lf 680003) (lf 936823494653034504) (lf 680003) (lf 680003)) (lf 17248821441) (lf 1035944471588290644)))) (node (node (node (node (lf 1335435) (lf 15301640203) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 12885934144) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 7010501415318493364236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244301)) (node (node (lf 81605370723245044590002182) (lf 116558702215196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 15301689444) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457348688) (lf 8191210135125922136086) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244363)) (node (node (lf 14564139159) (lf 864785690750517292) (lf 14564139159) (lf 14564139159)) (node (lf 1613893) (lf 1103509463463952426) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 8781505954281794551846) (lf 66527500754985) (lf 66527500754985)) (lf 3473791)) (node (node (lf 11208532131) (lf 15435874356) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 828752500516749320) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 958517) (lf 1044949475108126800) (lf 958517) (lf 958517)) (lf 136348770959412))) (node (node (node (lf 9463472261) (lf 16644137080) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 1035937873914544200) (lf 3288719403) (lf 3288719403)) (node (lf 8120901705) (lf 1071957875780075532) (lf 8120901705) (lf 8120901705)) (lf 3391773)) (node (node (lf 1187857) (lf 1008900880973791272) (lf 1187857) (lf 1187857)) (node (lf 855786745484361882) (lf 1103473177297993736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181492323) (lf 7674701303260138422298) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 10537361555) (lf 94565114150956) (lf 10537361555) (lf 10537361555)) (node (lf 125908377182341) (lf 134704671424600) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 999900283755282474) (lf 61030076604459) (lf 61030076604459)) (lf 1008892084880637963)) (node (node (lf 125905692565667) (lf 8486403096093294919738) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 7010528434717234380808) (lf 7449747535) (lf 7449747535)) (node (lf 9445854497302812360888) (lf 8781695118660283990078) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 12886040640))) (node (node (node (lf 1237127) (lf 864776894657495068) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 1117018059967332428) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454554312) (lf 972878684514615316) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309873)) (node (node (lf 14027202705) (lf 105560230330408) (lf 14027202705) (lf 14027202705)) (node (lf 8523341855) (lf 1103472078725873686) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304034852) (lf 855785095276511268) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457383)) (node (node (lf 14832345229) (lf 136350985551916) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453641) (lf 1103509465611436106) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324271) (lf 999895880608301104) (lf 69826438324271) (lf 69826438324271)) (lf 116557292929064)) (node (node (lf 57727112241189) (lf 102263037968442) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396576851988690042896) (lf 1044936277747367944) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007261) (lf 1071975465952673862) (lf 2007261) (lf 2007261)) (lf 116557561364556))) (node (node (node (lf 1269899) (lf 105563585773596) (lf 1269899) (lf 1269899)) (node (lf 434227) (lf 126458065109076) (lf 434227) (lf 434227)) (node (lf 1810645) (lf 6494001593950499291158) (lf 1810645) (lf 1810645)) (lf 3350935)) (node (node (lf 10182836931262867980292) (lf 14227767336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953575609) (lf 1103509463061299236) (lf 12953575609) (lf 12953575609)) (node (lf 61029808136231) (lf 792724798580326438) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 14966579351) (lf 116553870311476) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035269) (lf 7674512142180183867400) (lf 128107132035269) (lf 128107132035269)) (node (lf 13651140117477859147826) (lf 936856486981271620) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 11543863340)) (node (node (lf 783720904639398026) (lf 8265096213702441074752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 1071931485487415304) (lf 14295916691) (lf 14295916691)) (lf 3195139) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p23720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10462ce8410881f1674207428f8b3e0a3a2f6c5c70bd90a9e2e582a6855b172c15642ab8b960aaa154c5cb055110362ce840c8bdf171c2f744df8b36137a26bc59b09ad13662cd84d88dcb1bf437846dd8dfa1b7235fc6fd0d7d1a6637e86988ce31bf433846e18e1a1c2a351c70d0d4518fe386863e8c031bd430046cd8dea1b82319c6f50c651a6e3828ea28bf71c142fd468b8e0a1a6a344c68b0d1119f6345867c8cd71a2c33546458d161912365c6cd0d951ae636686b88d4f1b3435346df8dd61b9236dc6eb0dbd1a9637586a48daf1bac36b46078e32181a358c7190db519fe33f86b08d1f19fc34746c38d861ba2324c6c30c91174e38a85d28e1f1c4c2e9470b8e16174a379c7110ba51bb638785d28aff1bcc2bf46078dda15fa004c6070011180e30180088c03180400445fb8bf600220e8c06103a139ee2cf8e7a8be3171c2f841ad810206b22e2c5a10b89387e2d08e1e9c4316847104e1781ba385a04cc07d013113ae2d184ea874b020c1d241d580c207520e9c06103a5075e03081d683ff02040ff4201810208022dec5a10b79106e2d2841a8223017c088409580fa0252274c5a309d113c62d184f089db168c27644ef8b4613ba210c5a5084110762d2841c8833169420c441f8b4a107a038c05d00e116fe2d085be8b8716842e145c18b4217020a4c07f0291383e0218e0e83b301840ec465b8dd6196a737c0c71cdd3b5e2538ed582ea1252769c5d90bce0c32647cd0d052e323a350c67f0d4118de38286369da308e406882789d9f00941a44e5980c23962766c19f04be39a204bc07d0312025a765c02706913b260cf81c89d8f0d7473a4ec580ba010c03849b7936e0b6c50f462986a20f8204fc629013d39561e680bc90df008c00c81108c0b181404746e785ae21ba31ac6e70c69188e04f8e550c451c1e34886108c57027c31586c30dd217ac2b1469d8e0e1a72761c081049e02f2760c05106893afe0688eba9d7b244c48a855b12353aee030825101793ae61b583dc9d6f02a405d82749d6b00b40474eb3815209e2758c6150cb13abe1dc805506260d7c1a746278c4e027a756c3d30ad53aae12d856a8c4f189c30a80689d5312cc1f7462d8c5a027a753c0a5016e09d2752c6150d593a8e311809e8ddf1c34377857e80cb01540ee803100c9189605c80b70ad517fe004809f0c4a17fa750c0bb07dd1a3637a868c9d3f068411b46978cfe1a5a302c605013d3a760d081c28c730a9404f8639026d3a6e74382f89d330154060808b00ce3a5e30a861e83f30a940fc4e8180c23a0274ac25305d53a3605b8e8c9d2701e40fc45ad8b3216b2748c26705f13a3e38d86778e1a19da746c0a504f13a2e06d82789d131ac433f86209d0f1bec34241d184a20742742c5ad1d07174c37c870d0e15195633386eb0ca93a061288e589cff0fc424e4e7d8b5a0a640f182f28df71bf437d46b58e1a1ad22f8c48d0be139ee140828e8b5f16bc2e94e79879e15aa38bc7190e2e3932318c6310e0e184a739c3cf0179193e37a864e8c2b1bd430a4e6f80b2078473746758e3219d2737c02f00c91876383861c9c0f15fc2e98e070dd9195e3078e4c8c9b1934328c7070cad192e02c8e728c0b188c382861a8bfb192c32885fd0c0a184434a8e6e9cef189c04f4e6f9cde01a273ac09f069e189c349c6f50d2539ce0ce81ce9ce3020c1e580bc8cbf181432f4e6f80060d3a736c1b9125139ae12e8e6980c2074231ec6e70c79399e03e80969ccb14bc0e44e638e0a192a348c7050d2118e631c86258e0e1892730c25306020baa72fc7070c61397630286508dc71c6c0e5c70d0dc507160e2801103951976134809f0cba1c143114e5b80c2097472cc19f03a13826009802703851c260228e088ce717bc307c7170c1e0ba638485d285cf0ba405b82e68c1b18343394e499c9219d20d5c1a903561652720ce410ce9395e37c86638e1a198a305c6fb0c161a141794e558bfa1aa41ef4e4f8176125224fc5d3093e393c3854e53834a00a20e3c1a10092071a728c6810cdb1c643364e4f8e1a1b1a726c5c70be1199633282f50c161a12725c7171c931c643304e478522388e2e98e230cc9391613f81cd05311bc6378857e9c87190435bc6fd0d6d390638c86f68d7b1c6435e4e3f85720aec14581fe9c7b1bf433241ad835a096c0ff4e3b89360fc637d86fd0d910f9e1f380a907e138e62d184e90bc6106271bc2d7053138d62ce843707ea1032719c00f004a0d0a718ce3118020d745fc45c58be61712718ce2b18060d845fb4e2f84d6192c382865c9c5b0b0c15e4e2b86e60d6c5fe4e2982fe0442713c0af016a00a2712c59b09be1b562e986d51c471bf438741a5834606942ca4e218bea171270fc5a70b85387605180b10329386e22b85c49c3316842e24e17895238561e683ee9c2709e4708c0b70329383e02e80d700e1383602e838700e1382e12a856c9c13017406c838100e118262e982f30e161c3434145af8e16182437c85ae9c0f1c643844e058b3216b426c8e038df21b4e38686d29c03174c32d86eb0e2137fe1f183e5017937f637b8dfb8e321c5a6fcc58f0b16143c284825f03a137de21e843914e516c62cc8529088e16c26fac3fd07fe00a26f9c5990b5d37c62e58285059e0a9a0ecc1a704ae07624f3c43d087e279a2d5c5990b55) (q (ReplayFast.packedGroup 6 0x1e2c615473598f6172c3a084710e691d06219874108ba1f4423c859d0b9631ec3f183251f511ce63968749196601f4010800d01021dcc1a187390fa21de43a087f50fc60c940448c2903e6203a3b9c5f508ba170239cc46f0e5a17d43a485c1086632cc2e587390eee1dd42ce83f50ef61c3c35c840d064a11743b9473988de1cb42fa87490b8232cc2e5807d010231ec39c87350e7a1fec04481f318491cd62ce8f4d0e691ce663d846f1966172c3ef859d0e1e1ae439c8f648f1707cc3fd4749815e02ac041807f0b16125423647398e7203ec3c7473587ea10d47b2840d08ba1d2407d8739064a1cd23a4c78f064a1e2a109cf810939082e659877f0416084c3a48fc71006153c23c85990b963c827e3c20b0326203a2bfc57f102f1ae4206472f88ee16ba109c18f102d082e3bf8fc71966062439685990b9601f4040873d08e2110c3978df30df2198c3708e7b0426082c6124fc78efe11d42cc85cb18f63f1637086f9198710f46f94c7b8aaa330a396c72d18f61dfa7e1c7031be51dee2a6877a98f70c241638c2f80fa020411b82310aae3eca610c44b0831305e26c8c138dae199a3b2c27f05211cb63d68fbb053e20fc0c481930e591d761048205185d1cb617f8309015a007c734872d0eca1d723cbce231cf51d76101800d003e070c03e808118f61d740448c2118260a5c613476583e61d9460b81b50f2d3f0605780ab010601fc7d7c49508d1305e6598faf1be61e5c37c86631cf51cb6101800d003e070c0568e6900fa0204396872f036a305c63d82a5183f307c1038cd68ebb1d740da878e9f7f12f426c4cc38a9e1fa263dccd318f60a5c6614cb3810601fc23f8fbe996319ac35d4c1780fa020403f8c171962081c6594fbf87f611aa7dec00d003e070a7ddc0ab003a0442784cf0904713ee637986d709ad3ede11b8fb5815a028413c4fb3801a007c0e44fa58cd63e927d8c2811c8d3a5e01680671d2e1bd27d7c7fb0886203a7d6c6e50e393eae05680a104e93ea67a6840c9f4f1b4c370857309b13e9638185ac9f4709447ce4fa180960262473c8fb11de0c9c4734f9f8b3e198c370821305253e760cf81d29f3712547ccc0a507d93e5e02c81990bf53e5606d8f9382e602f27c8c0db1f1f05d405e4e619a9635bc0b98e609f1b148c51e4f8b8a3a145c51b4f898e2e1bda7c3ce030b59137625e84dc994b16642d74ca39946329427b8c829f0b0ea4046413782c603a409b4f839d4a0f7a7c0c6cb0e1d3ae601d8eb89eff020412c80bc8c630dbc20580670c6204027bec4e503913dee02880289ef3066c1048e9282ef05dc07781109eef150c16681f1056d09ee11580d1013109ce13d80a704e53dd671e86849ee7269c7b8c8cd0a4a26627b7cdfb0bd93db622d85c49ed707346834f698d8e12727b3c4bb09b13d961fa8435081d3d8e1fa8f628e431b2c3904f63886a17c420786b70e393d862fa85e89ebf03b40a44f5d8832163c2744f5b84b20bb27acc3fb08313d5e1ea856c9eab034c1f64f53853e17021a5c59f0de50d061a0801306953d462de858909d53d3e13f866b051d3d3635c870e9e9711fc1fd841a9e93152c78c4f478d6a1b4c26b857908193d161fd841e9e870b441554f418282058279fc33908413cf624485ec9e7709fc16b829a9e731bcc36f85449e6f10e4797840e9e6b12047984f338d6a1234363849a9e6305042334e39867238e2797c6b90e0237ca175c25905d53cb637c8df29e57131426180289e2f11d478b4f2987f61192793c58909dd3c9674382f49e47042420d415381f6054a790c4390b5d3c7e36f86f2855b0ba4140867505593c7674185aa9e370a0415641ff834207fa78cc07b00f23c5278bc07700ea054278ac4bd0a893c4e03e80cf01793c4600781c29e1f012c7334f0d809a0722777c0dd1ddd3c2e1a7870700d139560ba80dd1ca93c262d181c89e0f00cc1ac834f0e0e019a782c0d71c1b0114706408f818a00dc1d8808e9e0702ec1f54f018c2201a277fc03100d13bf61e684949c27121c2f4463980f2092431c4c8f808e384a185cc8f1ae10c1e18583070bd13bee05d83ec9df3037c13c4ef7805a0dac1d880671deb3a5c0464ef39ca20bca778c30104a63a2a777c4a903293bb618082789dd70b8c05e40eb81d60442774c4770ba53b9e0e78007069d3b961ea8eda9dc739ec72482a69dc30ec40464edf804e072276ec28f0cc61a0c179422f819e0faa116c22f045a17a276dc2610ad93b6625283ee9d73102c0804eb58202180e31a86029c27056c7094ea38c0e198274cc30f069d08d601f8e66846308d42f2823082bb057404a4e318daa1372715c4e5068d38a62e9868905e90c6618c83170b29386e024822f0131384e0678e668e3309841764715853219b433047138e1e1b2c24d471181ba0fa2302c0750c09195e2e386568bfb016c2fe41f980f207e2386c0c91d711c2e03a8e988e0b145471846fd81b6384a37ac0751d691bc61ba8e2a8dd7017c71446e98b42386a034c05500d101ae02a806a80cf015403345478b92151a2a2c5c90a89150e2e485428a8317242a044db8b36136a26ec59b09b904de03b8136811f01d4047413980ee04e21a7c05b069d022e03a808a839f01640e7439f80f60e7a1d0c07b0741023603a808c8523167c14842938b3e0a4a209c59d0825) (ReplayFast.packedGroup 6 0x313c02e812917b1318e6278b7300ba04a45ea4c4f8a222dcc627835906d60c7c63484a518c531a60948de0989f14445b98351189e1294094844f1bde1f4c6bf4c6382523632627c351089e37bc0948d82988f077467145118a22204a5bdc6f90cc61d925b9c51106a2018402e801b00162dcc6278b7d18c631945bd837718d631a41a284e51c76311a634cb7300ba2df46318c6506ea319c2538c6898c72dcc63484a918930d447e54b7386a202d40518b7306be0d941b18c4918e631c476c8c7498932dcc288835118de3f2c6244c5183c21d82624c35906be318c6288d2f189131460308c511c7707743b04c6f86a22dcc1b1835f18de12a42538c6c98df31bc5c0c0b501460faa5bfcb8106b62dfa5b9c05d00be2dcc5bc812f08522e02715c3511bdf006c00583428a230d4405a80a300ba125c3f585111bde0fbc5bf4def892e10ec3f5851106a202d4051805d1bde0fbc5ec4def8252144402e80b501460d443f583ef180137ae25e854b09b1378e26084ea97733f745dc475b8a7a14ec26084ee8a2314443ad81291bc51d6e3ad85150fd637ac1b18def0b561c0436584a08f9b1f340e74def9bd60d8c1ac875b0a221fac1a88731016a028c030801907de34946e48def19de07743b64def89ca3c326f5c43b0fd60d4405a80a31bdd1d6e2888de30fd60d4405a80a30eb637ac1bc81291bdf0fbc6e94deb887604a46ee475b86c60d942888de30fd60d4405a80a302520fbc6f345118fd60d4405a80a30eb614441b283ef18e114463f58351016a028c6f5450d8a221624286475b8fd60d4405a80a30eb637ae1f78c648eb71fac1a8835906c63f2c631875b0e6214f23adc06118a2145439884e5189207743b6875b0b5611cc71d4de38fd60d4405a80a31bc60fbc62e4de3824a1fac1a880b5014610ec6f14de99bd20de41b18d8e9bd3362c1b28da49bc70fbc6cd4de19b1237561ac8d7e9b77006c0058e2a9a5f13947e747258e4a1a6a696c6f91a47198c1474cf1837239ea602c7d317a92e56238849c970b001c0008f0a8f671fac40947318e621ecc22e88130faa1fae1ec87ea96f72dec1af836b18c12dee02e8b7d06a62dea3e9c35f06d635ea3dbc5570bd11ece3d987b68f930fd420647b78f6e018402e800b00323014693876703ba07946788deb170a07223dbc76700be1f2414f87b30f6e36323e4c73107ae01743e487d3073214c45ca4c7984fe3b723e9c7c90e6202cc051805d001600643e981c90faa0d6c1ba8ba303b609e45e447d380ba2e1437881cd0fa6169c7eb4b858a5a2e523e4c73100c21f245c28c790f66348a63cc3d700ba34b41cc8533001600640e480a3016609e463c4bb7861e3c1a5c2c06100ba1ecc5db47c98e620f5c05980a300c2017c02e800b00321f241cc8533039209e46978dbb08522e126ddcd2f18f3018402f8dbb085231e26ddc06100be079c2148c7e9a5f018402e8bb1199333240f38cfe8f931cc469780610f9236ec6af8d0a9b77018402f84291902357e0918f4a9a5f018402e835b06ea2ec2398c7b30e6134b63ea8441102532a6751828e972b0734413482f83b607745e6480b98260a3a3e6c0b100be329c6e9829709fe36ec38c8de88e631f3414f873110160184693805f195602cc058829705da36f2405c05f101632a405a80a307d9202e3e6829f08523754398880b0ece018469180b303c23be46af480b80be01746028b9508522fea3fbc2d71a351f3639887b31b46363402f87b7885232523d9c0b5016212523cac7951a5a348c27a8d2e8f2b1e546f084f71bc51e5627c84ff1bdd1cc622e8731016202d424a85bb1f991cc609787308f0f3dbc36247318f0e02c405a849508ba02cc6c6873105da35dc3ca834d0fb60b5c3d947958f6e0b5c4174787816a02cc03085a70e8715ac2884731816202d424a8d8d08aa10cc39a85a70e620d3440587f708e2126c36386b503123d943a180fb0f291cc622a845d08661f243e6847109361b1c35a81891eca1cc407d87869fc70b5c7268fe185e63f7e34487229fbb076c5e74fdb8166028c13c4c59890217a25bbcc5916ee07946254fd983c2077466a4fd780c23f56260850e9fa701745ea8fd183c2352a7e7c00b003207227e6cd9d1f9702d405183ee9e1317847844fc9802239a22fec5fd039d3f1e16182b89f0310f44514f63849a073a792c487083102761a7809d039d3b3e0d58e6881e703cc0884d39819a01c2659cf250b5531ee37986df0a8113362cd86610cd6181c38184cd0b5530ae16085e8901f15444074c29883610841fe8344984b12f426b480f864e148c26b480382e63dfa3fac4711ec51dde26087768d4b155404486f30d4a0ed23f1c335067a00a23efc00f1d9d1f4616b82f48f97113c7a5479787e6381a3c7c59f0f2d1e2e67a8d0d0a7e345a185c7ad0e5a3eec05680ab05de02b400f8e69015e020c040884506160b6c69c88350ad614fc6bc477b8b4e1cd62fa85be8417082c3d645f78d7a10c2105c73504161cb42fb847d010601fc235858b0ef3116c2e0420b841620fa3bbc52f09d11dd625f8e068ee70834612473584161cd441f4741810601fc24084688e6b062439a473d815a1ce600f8e688e6b1cb4041807f19661d2439c846b07e61dfc2fa85c1015e028403e80810ee60fa439a873d0fea1f7c3e5808907b2))) (q (ReplayFast.packedGroup 6 0x119c2c982bc91cb01dc03c8f1a8fe720cc3f9879a90370f5412d80bc8fe7167c3f985c90a921df4379807500f2196c10b81b50ed11fce2e485490aae207c78f8f188fd709440eb47cd8046003c0e441ad85720afc16181ac82bb033c0ae47b3833e07523b0c5910a1d1d4e147857d08191cae06385fc8ad3096c2b445fd970a17f2392c04d02191c163788a9f0aa22992378c54d0a96297231dc4830835159e06b82788acb0cac19488e48a2328e47c58a34846b033411a44b587f6119a256c595063212862648028882f0bbc176841585820af2182ccc903c20c121f5c5650176159a17fc55109ad025621c843d0fe5019627f8f628037006c032809500be0bfc1b1835106be2e0465342ff80be01741a88b9306b61442157c1571ccd08be35a86c7094505662f68dfd1be504a672e81ce80cb019400dc12f003502663af872b01f61d4a032c129012a0184032836306b20d7c04c8bfd0e0a34946e481931fb6359c73781e1048218447318d2f19de06643e64099812a10b404a809902b201941b1835f0036018439884a10d9e1a246248d25045e1f0c14b82f4845f018469283091ace07843b64159903210b4398409986a202d405183ef012a01941af836306b237240308d250e0a0d9409480f706a210b42d587011e961b2c6dd8cef03ba12843b0406580ca10a404a4097816602c4176406580ba006c0328061176a02cc058829718e50196030805d176a0bfc14b8be88037017400d805f17120254216801b00ba025420b8bd906ba2dcc5ee84a70fd61cc440c805d00be2e240308bad052e31bc40d401b8036031c060809506be0d440328d4f045e30b2032c351016a028c1f5809506be006c0608c3b0166028c005809704f1006e04a836506be018400d8bfd1bc2343c6cf80651a5e338a00dc09506ca0d7c1a880b50146006c6f48ea91b3d006e309809506be018402f8099082e2dcc6488d0f052e35cc00d84a7085a367200dc129012a0d7c02f8c9101c62dcc1a88c4f1cbe00bc058801b002e002c1a183450de2101420a84e318760404157814b1c3a32f41818158882f0d4405a80a31d52300a17bcdab1b2e14fc69f416b80be04ca04cc09506be0d641b18d811afe12cc04a835906be31246bf409586a202d405180990c761ecc04a87d302d502563d980990c760d4405a80a3012a363c1bb816b9d5236220accc2b029102563d9863b013201846858351001600645bc8d890192025430880651efa338204ac63b013204a402f8c8d06a21ecc5bc8d8901920bdc2538d8d02d60ef45c682cd096a12b459b80a3001618dc20b8d4b1cc20c041518b7d0bd2056416282c31976025409b814d186d105e0308d0b00a60784120872485ef026431d83510252017c64687b316f2362406480611a16014c17b8d8d02d60ef45c88d4b082e090473787250c212e4631d8b8d0166028c7764b8d80be323403087b59a160a5c6b742f78c760d4402f8c8d0f662de46c485150866018468584890e621fac40c8b8d052e352c6b783010f6a0bdc74385aa971b026431d83510f662de46c487eb00c2314468547b38252017c31d805d01ee04ca31dc12f0f6618ec09446f18146006c0058e670686052c378463b81ee0d4400d800b0c7508be05a822e8f6702645fe812f0f652df605980a30036002c13b855706891ece3d9837506de37023d9cdc306d6374a1b8c37116951bc62028100882f01847e98d0a860b077466c40998252017402f8b8d17aa0d4420b87b317ee2df45fc86f1084e10dc1b38bfb17de12ac5c88099060a2f9231dcf4b06850c1602e805f171a018414b8bb0855f00d40a6810081330c1402e80b3016205645cc82e500ba017c5c680e30146002c15182c301322dc401a814d026e0404319863a82b302c400b8159055e05225c8cb9100ba2b2407b800b0bd237bc2718c289723006c005848306852df602e812f17a91ece20b805d00be2e3425484b317f6109c5fc441786a202d405183ef00ba1ecc5fb41298252105c1a8805d18e22f545e9835317022f62288cb81172104a6094836b0a220d445be8c6d170231925bec12906d6105c1a880b501460fac6f04129882e14446bd8b7d02523182288c3590a22105c5be842d00be322c0948c42882f105c638c12f16f931b60948b7c98b719ac1494417882e0d445be8b79816a028c754441796fa0174715841716f2316c1af8c5c98d731ac5ea836f1af531ae1b1835517a5319e2d68e5705212dfe1b0836d17dd2df66358bfd16fa2dfc633837518c92dfe1b1835f18d92df602e8b7f16f931ae1a8812317022dca601cbfd16e731ac5b9836306be366a5b9cd8b06ea3622382c05d16e61c14638835b1805360e6c18dc306f237126c1c36f06e2377263ac35906ca0d8c6e74b7386c62dca638c05d0e0a301a5b9c35f06ca379a288cb730a2231c46c18c74848f091c7bc4ea38aa606ec71dc2931826137a6c1cbfd06c60d7c0918d9a98eb2dcc2888c7117fa31d41ba81231b1131d60918d8a8c97091c3254c718a222dcc5fe8c7098e70bb45f44c71824631aa637cf890b5931ae02e8bd517b60d6c5ec4bfd86a22e025facbfd06aa2fd2634c2e517c9318e7d28764989f006c00585a50b460d1a288c51116e601746278c63094a04a45ee4c6396e614446278c6318d204a4227835300ba38ac5e94c6996e6) (q (ReplayFast.packedGroup 6 0x1f22829c27f20a63c627e2c5991f89414e219841b01ee391a250c4c7094141460a082b88bef17dc37b504f887a3c62701c54b1c054136292891a9f7f0bb4130825d0a1915fe06583de899b166c13f86070afe133437b828f09aa16aa1e1c3c3073d260623b89809c0716ac7018fbe996332c4208504b86560ca45134ca984fe32a26c1cd831535231e0dd88c712591e1e3c3849c9c972e047258f62a093042422a841a8a8712f42a14fcf8ab625627adc5c91f9d202e0dd880b1f7d3cce13388ec92a30734281493d927a254271fc25f1d9d38d627480510385080616281410902080471f81891eb530862cc8c20888311047998e34a08f16348224e2188ba0a7c7105045853e1cd2821c3d913d941067fe893882c3012c0b0503f825e16f281ec7e309d13d6e7ad8593203b4074235503b82e63d6e15e8f5b05713b7676e8730a07311cc238897e8bdb1b8438d85ec9567171c2e48ab2a06f0f441d25035864a38d2819c47714ad08060a08481040211a2818c473149940be25c84ea930b175c2784927898213b2491c923130a249a816c011004e0d0a514ca2308e628a22d7cfc30cd60a3c2bb85aea0572a0c2a78946a05309fc14c502784ce0bca71fc0ab1c7d40961fa8f7882d701740b55023a0220ada810c3d12019407e0c38fa102c140761e88494a0334064466501b919a14a44bd50198a3e267a4c2c5551309405e15c82bb0102404280ac27f1c8d404e03f808105751f5600d87d4a0230a2c1468028a01f01fc03e81609c8f167c723500d862a0e92805cab10a9e25827f9c4871fe53fde0d882929eef3fdc2a6854f1281257625f855b1eee17ba4a1c95d0a9a153c4a1495d92ba155453350098a5a170a803c4870212114c2104ea987e615f47544fe19fc217ba802c1b5051d38fe05b81811c7d400e2b5825f0a1d3aa6754841ea00306940e14ff388aa3fca7ffc45d1c3d3ff60da8f629ff71a0c17c42018902080451a44ad80520a2c2564ff9841a0a4a7fbca650aaa256a7fac47508e6224a691c5ad1c0a1be42bd8d229fe704242104ff188aa3d2a7f7c4731e313fb66098f66829f11d40a74fe98aa63fa27f5c2d70be122fe0dd81b9117d3fa60dd8fd69fcf06ec0dc88c49fcb343c0f08bd89e3b166478e436d86e60db41b08dc09cff39fc6f94fdd9c0616aa7edc315009e0d1252cc0f70ec924160da89049123114c20d487994b211cc23a889090ef21dc4f9847b10f121de239847510ed213e23d884e94b3294423d88a2912f225c52c847b1155225e2398475112d219e7ed898108f6219a7edc47308ea218a7ebc59f1e9d1b8e16b86088a83156c2a086e30bdd3f4e2c6850e8c17182c2d64c7985ae31e27c3c54b1f0e309240bc5410dc63ec236ccc25102e1b6245ec1bb037222f27e7c6d518493f362c68e690a253f2e2a8832b1ef13ec62ad85ec9e5b09fc3778f2c9f530cac7a34ccf839a333a7cdc5810b061422463c1b9118d074600881d09f2b12342f64f8d84fe181a280c4bf0ab614027c5c43d14d93e262e38f1898df31bc5be4f7d87ea3926724876498e712346394f798b3a3ea2696c27f1a5a37ca7b7c5c70ba53d960dd8f6384fe0a3a51ac481058a28d262dcc5b0ba532ee1608cba927b152c49e4541897e156c2a049238a9e15344914201810608041628141017602e471f818905d93d3e7a785d292a325442a98551127d25464a8855514b524f62a7854d1279085e7008216948f110c447c0fb185522364478a47111a11cc44c4a4788ea11ec523488f88ee11c423c888e9ec301247334f4d85ae38a279cc26304653cde22185c90b3a16ba715c2d71c553cc62a6854b14bd395e72b85aa9e3f06c41474f1b8cd219ac35c85d30aea104278cc59f0b5d3c5624682129e170e4402283989e1302ec1764f078c7e1a0a77bc6d509b131ee2e484bd0a9631ea777c72109353bb605c82ec9dc316642cd899a8fb3006c3ec4edd90823b6624688128eb71d6c2784ea981ee0a4274dc5a10be617a2743ce9b1be539ee2a58f14922f149448b4e6f85ae17ba730c183017939762e5859f1f6130ae6f986f90cc61ad46154e499962103a715c6650ec937f62e38e849bdf14b42608dba9bd303ec4584de19e9a10426ddc5a70a1136762ad8a3c9b2f11741c84d838ab62a4a69fc55b14fd34e62ad899e9a5f1d947ba82f899df0be474385ac98e30fd46384cd980260722664c5810bd132ee2d08f60994f3c6c7248e7a99173e246f94501869a14022a3c4bf0ab6151a63ac6bf085d31ce2f88721172908be21a80fb045e2df2638c0fb1e6d2dee5bd8df298df1aec335876498db07042774c65917203ec5434c61849e09e2628c6f90b5530a62cd8c28989f144c29a4c498a9629e2614c5c90a9630a2621c99f0ab626a2615c40f0afa0a42156c5cb055930a625e8f389843171c2d749a58b8e17244d24c1f9332152c4d146a588f61a9231cc1650c71300e2ee8f088ebb1d7460f4bfd879a3e6a0d6c59103592fee63a8d8297bb145c7c64b93818a3b825c8c2531f2909260628ef683f309240fc470b805a1c2a5c6c483184128e62408a38970b06a40ea44dd8a9613725c0c2d71c991c660c0871896fb11c47b24b7982ea3bba37ac0c10de91ba62f986e896e700fc69c4201874a009c18d8f31040117f627f85fc947305042344a358282) (ReplayFast.packedGroup 6 0x16941658e129dc70a0477150db9856144a86cc1bb1a453d1e7a38c50a14707f47164d038372348a66ec55709d533360bd90a2991707346454bb9999a2ee45d34ccd999a07840ee8cdc999b33340f38d02a1af009c00f801900220b1481150d18b4a11fc2f450cf809e1062153c2db050a0a9a717c20d018638ba12dc08104b639ca50bcd6f09f2341a4daca1705b626d22fec3c70bf943160e690c4a197432c6748d5503b63452865d0cb03d2077c67d50cb99aa078c6634fdf9fbe1f42864c0dd096d421e2ce84790dc13eb62f9844d0b79233e0bf83a5004a044228bc5171f5a2462462c90f119e06ec462499b836a06dc4cd4517a10e243428b8912a10f147c2928a9ca003010c8004fad954a146c5554f318a4e2a9239cc7390179022e016808a9e5b14944294f0d834a3c32125c24b0d353c0618983c1069d3b7601680669db30f2c80642a9850a0aa232ec079047e081432e4e158d1e18826edc0430392070c693c55709d132ae260852d09d530ae0d382571cd12a8612a8eb31c150a7602b80590539299e12f81d6908f03ec23c8c2a9047167c7964805886634b23fbc3b907bd1fc62c7846708d60c7481b47db9f5a393238fc6db0e3d115e2f984570b791f660319073210d1f1e27f84f71b1d1cae120872a8f8724543b8c54d11e91d467988aa10aa2299a3a6c16f02911a8618983c100b601ec0b1862d0d420e7a313c0550c4d1cc60d581d48dab020403e82310ea118c6017863085f70c0c17d85e88d8b0e2c06c84a51c2912d623f84b48bef031c034442b83ba3c0200dc01b0f3102d619c85570eed006e21586c5025e10cc4098df30dee37ec37c86b5003602d405884950daa17dc3a687da8dab02d40588495102637cc37b8dfb0df2198c030805d0bee1f1c7b181b11d0e098c5cf87708bef018424685f70be11b162158433016a02c424a88131dba1b543ce86c521ae2012362c84708e20fd424e86c70d921ad435f8b7d086243243e186c50fed10ae05a80b1092a204c420842b0e6237cc37b8dfb091a433c2f84731a1a210ae409884108561fc424684350e621f623f8c841085602d405884951026018402f848d0e62349c65586c50fb33d2c40246c5891a11c424e86c51bf60a5c2f8442b885621023a5c1410b260ae2215c0b501621254409842b091a1cc440c81231b4517de8658d128857204c05a80b1092a018402f8ed90e6217dc215879c8bef1cc41fd8f59102617dc3a5881308ea1cc42e380f70fb20ce43f888230aa240522fbc06100be10ae21e8ddb1a4e32ac21585f6a1af114c3ec47f7908e02cc058806105da1fda3a5cf230e95435623986e08ebf2e7c3af50d382820b1415c50d1887a204a791c4871e45433e030805f1a4e0a5c655489181f61d92403c487021222423a6c4531026201c5be80fb03121d32866c4531e95322e1428298885f0fd421745f799160a5c2fb8df2a197017c14b8c94a19303ec0c4874a8dab123442342ff8daa0bfa73fc471088639fa863ce6f210238da7cbcbad09fe2f52780c0311f2e3c02862c285059e0a62855c6f90d6a1f22833c3391eb1206604a8805086a2062824c48120cd3fee24390488a87152c2a14c258a96309209fc481027d3fe62ab90aa93bf171c4ef4f5988fe3d62770c59f1dc11dd62e487749cfb166473e4f9f86d600cc03342119ff217341088f9f1ff53fe637086ed0d0638f47fc82f88e43126c3908e4c9f4f166c7d350c384de09b405e50c196e608c281ac477206939ce06e8e72a17f113c31d50bd88ea127285dc529122942e6557854d14d142de03f808308d542465fd8bf32122301a220c471088142d66d1842d1b1542ce2c5858d01e942c6261833709d128a6514847108ee2892857c54d215b11cc7e242eb82e60baa807c4870212403a855c4c5037e13aa84ad095144142a668381dd17a1429e014813d202d1c4e2468712a1430a0485050a5840a0bca4efc5cb0b92277a69ac33707fa107a669c5550a9e27da668c5eb19bd309e03f808105791dce699877319a11d763ae8d35184e0834669509d81064272851c1810571428616882a8a0eb3bf4234413f827e41d284fcd471866083466f4b93806e2e4a71ac591034638d2788c0231e21427618a8028a1371994147509997b635440f08d10a12f09740e95095859e2792849c2d105e942461ab8bf8a0f3120483c508d9aea368c2f58da6a0f3100c09f9079211740dc2355079890241e423383a5027e389a1dac3d90769421616b908c9fb3236416788e2973f42145cf8fd9198d07be0da81eea10b422c842508f9ab22fac0f08d1c91a70b5c16d88d29d1f11cc747508d85b626e2747c3d909450aae1688e4d1d1e0aaa845c1e703b62eb2844cbdf210f35540f08d14820b121c6fa8029020a106a156c59f0559421667d8fd9178926be16d89aea10729141ec8a6aa10319c438e507f890a3a6a83ec45d0b7941ee243812f083539860c38e60a0e741cc67d81e5178941e62408464a0ef0b3c4f150758806119a839c1e303da2eb2397c59908721cba838c18105d941be4c383d912f53bae1708eeaa0db122425b506b88722a0a834c5251185203e25e880ea0cf05042355065814e029417650638a322aaa830c5230a4a23b282fc25305d9417629288e0a0b7062c10050598b4e17cc22b90578a6216f282ac6690d72)))) (q (q (ReplayFast.packedGroup 6 0x1a862d082a1168518f622d85bc8adf38b40bc82b688db41cc84444179c6a071220acfc10179070e5bb81c31706078462941c38386078c5ba409f9772105c04f84151772105c04f8b9c88d3273c1678a0488af232445e88dc882f2ee40f481eb03be2eaa20ac1e317350d1e06b830b808a01c217ec3691ba50bbe0088027068d0afe23c847b1491005628a8825002a1dac28f882a854b11cc2e48fc484e311dc78c424787ea10e4207407f8106020403f82bb057e179c2c9846a841703ec86e41f79be639046f841f58906112c79f41d39fbe2e020e1c1e503da312a0d6c2c1184d06762cd8c7a815716342c88508810f11d47144015810e20fc0ce80ad015614540d6801503861d5c176808100fe0afc15d858d0bb640fa0e1c015033a1d6414282cf038606c43ac909b0ea9070e056819d01560a8c17280150eb20b3c0508279082a1b5200ac015015602bc05080ad0e720674006801f05da074c39682710386027a0e9c19d015a02ac0f68015015e028439c851503a612243a481f50e8620c47f187b883eb14542908749015e02ac24a84570fad074e0f681e5002a02ac05780a1015a1ce40ce8083003e01fc28a81d308da11a46fc847d0ade07d47da8d0509ea33fa0fac831091a20320e9c0ad01560bb4040807f19ee346c1528cb6835b005405580af014202b439c819d0a2a02b405082790fb21daa0cec30b015602b428a808100fe1d8c8238416813f07940f681eb1989021e28a8825010e3eac043809f010201fc28a819d06161cb471682fd0f4a163439a882c833b3ed4043409f815a0284006807104f21454710883e810f067428a8087013e06b40fa81f7015a02ac050800d00e20bb400f800d038602b40e980af1c423b6c41b879f0f022124416876f036a156c66741f780fa02042ab882083eb02b4055830b05c906b604f8087015a02ac040807f0a2a0bb420b87a50b1a4114416409f810e02b400f85151cd202b4055808100fe1d8420b4087833a020c03e8073010201fc28a820b05de1eb439488370f8a1e9c0d68fbb0f5e091c1678b97177e2dbc5f38bc7171607d40fb80c307820c4c0b180e90d42027c2ff863d010e04e20d6c0ad010201fc15d81ad0bca1d723d3c7c5015a020400f807f105a074c3df87af057e0aec2c987a68f7f091c16784f9175d1eb60ce82ef0f5a20ac3d2c0ad015e15bc00f81d30f4a43e23d6c0af015a15ac6f74247810201fc5e0824717311e9627c87a48ebb39646f142ef85de20e220ac07d01021d72177c7bf0a2a1eb450b82ef01420034038845d02563862177c0af015a01f404085d70bb608dc2b58def108a0b44040841510560bbc41a47ad8a2a1eb450bc08100fe0aec39685e50bb6285a3dfc20b0f7d285e050800d003e01c422e81c31ea120e610588390f89082e03e80810ec6082c2ab82c7046d20e63b785a30a2a0bc450b87af059e20e250bc015015602bc05080ad0e72020403f82bf0e5a0a842c9858d2002432a41cc2f1002a02ac05780a1015a1ce428a8825105a0a8450b48258142005405580af015a1ce43d4c56b0a1906763d4819c90430b0c11b47a98f5220fa3b0c58d0ec106b6286808100fe0afc0d68fd28f530284006851500e2117405780ab010601fc3a484570b7a17647d74749810601fc2c587490e7b11f423542ef8ab6350a0cec73d033a02b405585150f521e9427c882d104a20842c982ef107241141764839810201fc15d87a78bce42da177c0ad01560bbc3d34821815a02ac040807f082e0afc3d347b185b6195a3d2c0ad015e15b441042a5854a1e9416b87b0904302b400f81d301062ecc0408b8f177613d441247a98b1a02b400f81d30156020403f8417057e1e9c41288390f5213e416d8bae8f4f3eec056801f03a602bc040856f10422dc45c784f910620b6c3d34b8f975214fc5dd4b71977e14fc5f64821815a007c0e9808317ce2e3c14b8bb28e8702bc05687428e7b1cf441f477f80b60314763473d8a2a169c05780ad0e7a1d0a3b1c08100fe1932396c08100fe0b0c15d464d85820aea20ac77f106a07cc3d6419d8ec6067441f4247854a2f920cec07f010602bc05585150b4e06742df85d90be63eba104c279046106762d384f3015a020400f807f0a2a39a42878591033a1054396419d815a007c7348bb1001a2e8c0408bc103be0674326864a833b02045e0819d00fe2e6403e8b71015a02ac104824703f20a8c63447638ec6208428d876aa1f32ffc27b8bb08ec71d8c056800d003e074c5d881df174707245d150db8982436a87bc5c90a9a11ec3704f099e1212527eecfdd1849340e2928d02913711d4238889aa1eb0b0c87981fd204543ce0148147202d31b62ab833f18d943c611c828381a2399a07cc28301f20a42877c4750dc143ae2d190eaa1db2b4c5b1835f16b53e9627985349dbf03240638b2893273aec285490194f606e4480494b83f60ada492cfa51ec5232e4658993036e2492482c0511dbe0d1a45fc8bf120a252a875c225038943a62bd828ea1cf168c2d0853c94db168c2d28a6d11f206e44c450d98aa64362094c6950332090409450e58332073e12081cea1c71c1c0354f9f81923e7a7adc54b1eb543862ef8585216d19562e382db0ce507be32a81eea1bf09fc0e690050a061ac43304f39859e37c417981f11e71437623c8e469c27) (q (ReplayFast.packedGroup 6 0x1ec6a2405782d2015c0658623187a0ea46ca42f7a01a37446f78339099613cc1a88c87046a3a2424b82f7091211f423581470d5e14ac6b28d5b0efe30c2295c7c50d5a1b3429585990872227c5268e151512273423d86548d5f125c3fe87c50d5a1abc36686c30a56158c2cc8439113e293470a89cd08f61ec23fec12b0c550bde24b812b1dce0bdc315cd4b0852321217bcdd101961f1435686af0d9a1b0c295856108720bdc40087fd0c563942773cd911ac710a464c4c8783163a223bfcd63190e01ec18981690efd37461dd83bf07723742077c11901de049c77340ef870e42cc077812b1dcf0e143848c911dbb36242148d9a9d8f284482e8a1c81df3b2400a819f008601740778ec69d9700d40a68f849d933b240958c978232325a1f0c3bf07c13b261c28ec90256363a764c42902563692763c7e303913afe02181c887df3be405d83ee9d3305d425b4e9780920722427c473109d27962e385cb13c93a266fb8a99086a2a1a742ca8d091a2a9a6d6c0a9014a1252682c59f08f203ec62d492d9b062a52440cd05112a11d452b487587a60e9240dc08110350f7e1a883de8dcf1b9c440887491a30b0415b482b905601c2463c8c711a206dc0dc892c910b11ec23b88849a2b36b43e38d14978311ec5e04e53878e2eda1f7c0df07dd2e5e5cb8ab49ca310942138c9a8a1716342c8850a9c8306e4678851b1fd92ea62298ba8951f2a3c17a4e2f859e3bcc8624e238b363d6a4e1c2d7138514be2978de29c2b2a0c2a68a4c9c0b33946a881db1a2138062a689869bfb0094009810c9ba706c46f14d438016005c02e8d429b833fe481e49cf8b520a824b2c96510ea03ec4e746e791021b9a6a1c10d0265220616782db11011d5e71987569a370b3c4b240f581ea1282682c47308f622a267bc2cf055121ce43989cc90e321c44d1487390e603ec4b1487190e203ec4e5488f9562152c5534781915e266453c888f15491dbe3b7878099e703c40be4ccf85b63932085c103021600a25d4c47f17512ece2a88bb2894b0604252464f83c6193a2bfc3bf0afd30860118c2082a711e40a94bbf88ea05425d1c483177d08762fa8ba2838f08740e34cc580fa3afa65bc0c11db931ee1e58f5498d30f4c75540d381a63c3a629c59d1e41312e16290a68b5f167c2d74c278b3a3c6a36cc54b0db108be23c822e9843003c83c4bf7821241ea405c54f10152fc623c8a4697df033c78742af819e0aba46ec04d1ca5022e103808a868b012c18a83448c5705b431547a791ba1e9c1b1835b06aa2fc246ec8dd17de0dbc1b38bf697df37041ba8bee91bb23746e14c05980a3622609c25d03ad3046239832b08863d1a607c4531e7d1c862468720981b19c414c4c0b891a074a5fcc4cb0a692fb62d38def1faa3b346f14be78a621dea5eec3fb100d2f062cd8656977f113420d40eb81e603ac20d4bbb866610625dcc44f1e452ece23b8fa8976311dc6104bab8b3237f25d4cf591db23ca25d1c5a71ea51ede2d187b6973b073468b48dd91ba374a5cdc5311ffd2e666a08c3f040e355a5cbcaab0ab62aba5c7c3cf07dd2e2e0ed8e2e8433022423d8e0104312e0e0da81b713312dde2aa90ee96e312cc3884b6f9856075c12e82b689c7138c29b4b15889a1712547ce51053129b62cc8e8492f306e426c48f38dba254201bc037065e385404644d98b3e1bcc2e986d70cd643a426c48e78a0e299a0a4c14902f611922b2c56511ce23ca4bac97911d725cc195897491cf239c2b2832511d515962b288e6942f0b3c16d89ee940b039431849dd81723e624dac6ed0ae6135a4d9c5510a9a2a8a28cc5190a422432288c5111366148c28e8a9c9367418c55244db8372136c14949b188863c724cbc59f0c11263e2b98e0489b7304c26d4901809a010c09948fb81060f447c748dd8f4e0dac5fc47d980c21f6210bc555011211ec10b48c98aae13ba424c4331e4521167118ffc90730a6c2138e4c906f10e41fa832b08ee103241ac181092920c61308f928a2314445ee8a42905b012c84e482b814e39a23ecc19f0fb1209601881e700d2185c135c65f04d51f5e6158e81047119260ee819900621f5c0de86490c2d208627987ea8fef093c41041d181ae0742327c24107760d7427c87c50d5a1a4c3278ee68f730eec1a98e988ed3303c3dc8c0b0fee3032313c7690c4d1a5e0f085f68ca7031c03340038ca6398c34b8611069e000c0354821843609d2406c0c90c4d05f60be81108fef10a40978c1084d708fc102826a894b0f3c25284948fb30c647bd47d7819201a23e2c0cb07c107460e880708f7f37dc48c47b9823630323d7d0271eea40123d6c41b1e463d7a3d3c7a717e60d7c6e447a786a60d6460047a583da079c679479f936a0b3c4ee478194260b3c4ed476f85ae0b6c4d9476b85ae26d23b1d0852129191e16d89b08adf0b0c2b746358b463b220adc6350c8d011e0ad80468ec32db45ad84ff16251d7602883488eb3030474b4047808e04323aac04b0b4616943aa4757809e04323aac31506911d261d387f68e87168c2d280111d951ca62d085a50e861ca421a843d131d1ca63a185a10e5229b23a1c5a30b421d0c5368439151e06e448547438b4616842d28435087a240239cc8fb0872243a39ac73509ee13e45ae4735962a13d458647298872265a36ace8907bd) (ReplayFast.packedGroup 6 0x3d8411b44e18a2a42c400a84e90b1e13142704c85802a145427884eb067e273a63fc5911c6a13aa63ec0a901720652524c47108e6292263bc55121a9318623e85e89137172c44d4c5788e211dc4784c5588a601b419d83968b2b11942ef8594942710f447c48e391c614945094c51899231420bdc49502f611aa628c58f098e042c20d4aa384663a5c11b48dda19e106a20fc8dd083d288e2a8847b1e3120c60c888308433155410c4a1788f231c2043c403010e27a24e1c5c70ce5228e2e385c91545226e2e489d682b3123421e8158910b29e444d88851519226e44d8479114522162d484430f010a3e3d8828e8d9f1b3c4428a22851f16b437c8663146e25ec13f828f037223b24dec6f71bf605041628b8109123cd42c9903b20a10aa616d8dfb0cea393424482a9026a12d24ddc9bd08e626ea4d5c9c3142e26aa4e1c2cf1385312e2cd8fb8988b11fc201892107f6414a445c88b08f6289a443c88708f611d45124887910e11cc4414c39814e3c0a61ac0a71c210eb61d68c3907520e9c61a4c399afa0ec461c43ad9876364c1d68d7e9883321463e81e7171130f67548822982b10f44bb4c1192ee11cc4b94bb38266060c088481b9da208ca005c00b103503d600580f489c3002c27048dd80162372085c00b02152e560058dc091f7002c47d44a1801612825c8c00b1ce120b6005882c9063002c4184b75801643d251ac00b21e5273e0058f2a882b002c20a425b8016096a41dc00b2045209e00590c29033002c73948138016312a401c00b1cc11ffe005909c8fc7002c7754105801604123eac00b20211eee0059016895b002c25647b580161f8a3d0c00b10051e760058ec28f33002c7c8479180163dfa3bac00b17211db60058f128ecf002c72a40bd801602f23afc00b1bfd00a600580288e97002c6fa4745801637e2393c54b14811ba62a6872e8d9f11e423b88828c772ecc6284459837212ec654440f858a1d2c82444038b8e291217fc2c51e810be682088ec85ef002c51a8f3503fa100a108c0db18c1070e0d88d2c82d7362c68884ff1b4d04361dd8bb6816703ec63740a383b62afa00dc3db0bfd002e00d81930015026623f8f44812f3eb4226858b0c7501862ab8e1280bf36fc68f84f91b71017616790a51be1002e00587d4808f0bdc64f400b808e048c005812f1e95002e3ff800b0316006a00cc2cb0aae41fa00bc54f0ee9002e04b840502d620ec22e805f00161d1407d8798801710140058017021a02cc051827900c2017400c8767039a070c5ba853303ce0724622405f8166028c13c800b002e0434030805f05f2084404c42f980be315c620842918a908460e68c7f19fe10a4680416b904e387482c883a82d3154460840b188723cbc23c8d44812f273c02340958aa212ec17f4047808e1eec3b6809701621e444098cc30e061a2404a806100ba0be41318d2d03621d7a058c7d50162028c229816b0212065204bc0970faa116464d87a0812f1db43ea8459031605ac07b809702d21ed402f8c8d1926109464a416980ba2de41cc851518c5014e0b48c88808f1ba4023879d00a6204c20287d508b2084207ec2cf05e9014e1fa8471088637cc37c86b5081e1f2401d87010d96125c02380b10146017c73f84a310323e7c3098e5f032a052c12480ff01c6039460a815718ed011e3ea83510dd21eec02f805d00a6011c07b80fd187a204c238813308661b3c3b68df31d0e1c0438186cb0d12128c17a83bd019605b4121881900ce1844393869a8edb1ba441d46cf80c201745ca86c70d9e198c34482f904c639fc7b181b1173e1db261ec0f708b205aa40cc05f00ba2e242168bd48423017c71c40478f761ba43ea8e3f0b3a10141a8805f00ba005c0998d43008e052c0c58813103211c45ed8b41187a08443854e3f88b231bc4094c9b8f7602cc05882d705da326a71cc18b1a851ed664d80610f6a0a5c6f0c4291a21326e02f8c9b191210a46ba4d659aca3382374c6e90fa9326e030805f193521062d385c08dd302cc37485310f7602c417680611082209c3b382d71ed51ba637487d499371ed464d46e98dd2006a6decce1198e359627f8cea9ab7120c25b4d4588721f22657c42d195d32760f38bb4984f0bdc64e4161809e05822bbc5910b1a164c2878e3f01550a4661382910aee15f46f04c878a660ce422885bd0bae17647ae49858a66261429984ed8b7a16242764c3181aa04b41858420985b16242c584511c713076262819f09d5232e1d486f48083010403848bf917e232a4bac53f1a9920ae4ba898b064a260a400c7b11685030e0618c3b019630b2061c0c3018a353a3d8c7b10ffb418451b87c58a5224323d8ca431e62246217ec35705f91dfe6e78ddd06a6379a02bc19f0086015c41546cd80ea01ec60e46af92c2099c50f4563877e09142b1465585860ada311c26712bd14ae187852a85ef0bdc21684271b650bde6da84291b79015e3d982f700ad14ae02d83c71ce91386085841c85ef1ecc02182f68807100c200802880af015c0cf8043039213046ed40f58b1e03d217bc19f1cc9015e02b87b282d310a46b740ef916a153444a4057833e3afc08c8385033e0e1c02e8df91cd2097c11e80bb1cb63a046158ec9002a0d4402184e10fc6403428480ef1ba20bdc095812121660abc0b48d511926015c6ba416980f2))) (q (q (ReplayFast.packedGroup 6 0x11147a6891a8f2f16a47b9827f015624f4105884d0a4a3fa44614753926e1f444b044e190a6147c458420b94f2082c45740ab89c2064c055473d84fe1664292891510a623d425e847b0e791d1623d88ae8e7b1e5c82944e1820a1cf42ab84e10e7a145462b8e791112327a39ec84f0dcf16bc292843d1211189621e89948b5f10f4546446991de147c21c8a7e857f2654221898c816317245418bb1134502ae05581050b5202c428b855709c102c605585a9020a005428a85171bf240647fc855701620b3417385af057e06c427884eb0f6a3b642c781470e790afe6fa8d2d11de147c4588d451a0a29fa058c0ab0a2a16a428b8ff903aa37d41508105002a0afc18f833d066a1c245ba80b119522f440f28d06857f02ac80c85a90a2e155c6fa851509e206c423489df1952147c45882bf1c2111a628a85a90156145c7fc855709d2130c00a84f103820b0c51a43e3994a326c65440b18dce02c405ac9cd08d20b444d740ab820a1d1405a87450b520a8408280150a2a114c055848318a21894173875307c60f9422984f318aa35bc7338c3310920e045c6858b11c521261a8884917a235c465b87071e0118961f183e50c4902ae3a28705055216a42d285990a2a220405587530ba61a2417a8ec68a17149448440ab98ae39e428580aa8f7703741f640ab815614347df8c2b0ca91d1645185150f763fe4260855709d23b643a288d88f77041445183e30a2a1eec2c5858f11c7400c28447bb91461eec76c88d88f7721343dd8705055216a47b9810511460f8c1f282a10b32189417387531c221bb46b68e3d09aa29e420587648c4b14542b788e30c4a02aa471c2c3002a14547df894b017923665bc84af08c9228e28a8c57111a37dc73c87bb11133fe4734850c909f1c141548881194921367328a4d08f6227a3ddc70505523292285c5930b1a3b3c285479f88a6106c2298bbb02151dae2a88a4a82870b0c012800f10761eec0fd8143017915de3b5879e8adf161c2bb40ab81561434615856e909710e47c548499db20e5a1ffc10908a6201c1ff8bb2900b40e44c089888ffb27f416789c88f8b213c478847510951d4e3e288e3059e1d4a3e2c8d30a4a1dba3a9c8d90a4a276a367cff5114d14a62298f588a3b213423c8d1e888b3ff40da866b15e2174a20fc43913150aa62e385c9122e228a082c1050a390a3e2018f188387322411941058552070c22285a9002a14542948487051e13042ab8ff9083e337485881b1020a201480d4529888a145415485291ff200542608c6d0e96155c85881c314a6221c0e182a90a5214542608cdd0362100c2cc901b1ec619ac6f885d28a53070c291c5a9051d0aa6154818b0a510aa60e185230a52111410086cf137630441fd88491be634b437c86f70e0619dc154868913de017449d45298386222c29445238312148a367c1c312fa100c4bd904f1465148e0c985228a53070c4be8445188a070c4bd81c3080616644be85d30cd63ff44764523838624e40e1888712fa100c652888712f6100c2cc85d30cd63ff44744087947627a416b8889010e28ba0e1c43f0a52145429184c119ba070c80d4529887e1b3c0c585291eee36e447a885308f63292367c529122a36e453788f520361dc42238fee8a47148c3e244458ffa1304222901b0d9e28b43fe84450a2a406c2608cdd036210e469646cf8a2a33740d8852919fe34b2222c445145a111429488fe888b10e480d87fd124211144be875308721b3c730444592421ff428a8e3f203611143fe87538a2a1d4c23784771be61be438186770d1234b45bd81b101ee249c6f185e5203e27e44a0814100ba271a3a9c75320b6277a3a9cdf30df21ad433184c1194a15242748de3063e06c43a94e3f888a38fc2228d2d0362378c2a48e65176139862018ca49cab15d46524e3f934621ac49485c91c7d2ec678c8b7b0b9203ec45a4921887224824beca410a9e24e2490ce610362395449081c3134625f42a78bb112e539560c48e549cc31ff428a8de30a92351473885151bc615246a2818f1cc139c66528e6588f211dc44a4e619afa329272ac5292036211c4294e378cc219b471b45758aea1032490cd2d124138fe2a78479194938e60f981f684e3172452e86f104e138d62e585c91261387616587b69c231664376878f1c7a21cc1494c9fa032327c28f8a7f142e22c2704c8ff0a3e29fa47cce01134516be6fa88f9113216bc7e1868905e607a447f89151bff17246294df991c2147c50a4df59b82147c3e14df1948215345134dc1955215345314db98b9242ec2014a6f94de28ca307c4730c1e3e526c9c9f90aaa24da6becd7d206229ca6bec471206535162e385c91561350e3a58a52995332a4477c43911fd2136477847b1099347e23b884a995332a44664cff888a23fa654c8f5123623fc23b8f88993f22645234c9b8a3e2a4c2218a7e990b00940098e090aae273a523c8ff12122334523885298af029c77d451d8a3a23b428f8a3c8a3b14a428e8912942710e45094a6f8a522422529c10b217d107e007833f190a145485885a3002a13a42c78589083d273e00a85150f6a273c2744a498672401a44cc899149211c4239851f11dd226644c8c5708ee147c52944e18672114c27048f9887210f444cca6f0a3e23e2441c4391131215e42b8555110523a621e88e89913) (ReplayFast.packedGroup 6 0x271a058c9250b5a1be43318765007209fc37b866d0cee38e41678cf703ee182c14d80e9033606f40ad8100801302ac0a180b10012107c2e4854b1f0e26342048a6c80130024425818b087216b437c85c9189209c2058c1430c0e02ac2d686f90b9202c407e81cb10d2262c60f9086839716b437c85c90a962634843886a81fb02ac2d480fd039617443c041cb8b9202ac07e827f041503f62d686f90cc61d9449280390dee19b413f829d0e061a240e585c9097a3d2416a85cf0366208c51180f907ee03f4659860105a6196434f8e930a860f0c73d40b1816226640588143015618ea058c14b028602ac05882d59c063f7401e85ad0df2072c7a484bd0dee19b433185c904fe1d940d9882307360a741fb83f91d69050e05585ad0df216640a182d5031616bc37888828b5f02ac0a1843310ed0b5605587b5086602ac084848708420c7c7c385ae82870b540a189990de302ac2d686f90cc6148e3b280f70f950b560a1844f015620ec7ee41438156050c4cc80ab0286148a087c2d5021e0a6a291c5c90de23c64546847314b9050e2d686f90cc617242a58fdd028622dc2a585c90b5a1be43318fdd02860c7c36990070a451ed62d686f910be002443387b490bf16647c088830e8210f452847b58b92152c53646e9863e0262303c60701561ed43748607015616b437c859907f6217a294c3390a51217e33190bf110a03dc87b876510bd221685f80f70eca259a43bcf8710770c7c7ac47b592da16b437c866310fe224450146e98c0e02ac2e48877110a29b2303c18b0c0e1ed44ff89f30b921ba23dac0ab0c0e17243da888510751ed62e490af13e11a3e3da88c88c0f181c5ee89e68c0f282444285c9194a11cc4fc432f87f6422c25a431194b2268a073c5c914d900262d686f90cc61d9449280390dee19b413f829d039617242cc854b097a3d247c381b301ce421c37780f90e820c44004868f087e0cba073c0390b5a1be40e585c90b3212f47a48f8703661bbc07383110c063ae202ecf63015601743058ffd0c0d0176460805d11a91dae3b58a7691b306e47b148b790d622dc4ca460b9ec6182c0ed9028919f0e2429e463b8c762632291c987101e148a31dc63b130d22f60f08d46916f11d478e48a3917a115c0db891e91332534747893e8c4b3d943124407880e22b2442c54d13f10e6e2a58df30dee172413f839b1e31220e43490f71305134e2398a6c828729b42378142854b380415241439a5a0c7c2698c3c803b00740a147418b3e43da17bc74105ed21960628eca87c3032c1f0408b8182022a17fc48105fd218e2998c2c804b009461046cd80ee1b32120c2411715213e2cd89b48fb7171c3ed483b88e226c231ec5f30c79202e2968bec8f5b17344c7478f87f61eb23a9c1811e1101fe03f8a348bfb0f44467424d849a17f23a2c59f1f191cae0f0872a8e7b172c3c7472d8e5a2dd2373d0131075189602e89d68c0f0b3c49845cf84fe202a28ec43d110511a645b8feb114d101e05588930c762272027c04f06910f8e0558a6c8737166425e8f87080e181a138ca79210e22ba0facff50d9e11ec52a410589020bfc049849d09120bda058ca9f14f209c44cc40ab8156147405885c90e0a07d4856839a8157173c08283e3098202ac28e80150a2a11a44ef82011ff2155c5ca8cdd190a30822e7c10507c602ac524851d0a2a15244278de3036234b447c44698a3a04140558a491afa166437086f91be6147408280ab149237da1f1c1050156292428e84690b9237d444c83e28a3f175c2ed82328a3b062c055450b952a11cc53242a593462654152898689c3310c4d14469922a147c554439b91ea149452e42a994f2149447f41f58a162a32058ca9f0a4a2452055c0b1055202ac08285a90a2a3dcc0fa80b10d4a268c4c68e011bfd02c61cd80b10552120c082844b20ce173c2e88744873716a405582a9020a02c424181930a2a07d4763827f1a8a1664382873d0dc2243433786830df239f416b8aa683eb112c0fa833902420e6a058c0b11c12138407d846916f502c6426851d098214540588d450872166447f8e150ba619ac7b18ffd036233744a340b1820a02c428ec62504fe17442e7820b0a4a1472312c6250a4a245447f85c9097a1332312ca7918e222ba266c43907ea1332154c59911020aa44d185c91c023a0c3128df28553220415481050dce0ce43a984331eb11b9e37389951102268c7008f371319054609a8150909f38542218a950a9a295a373cdf7193e22041548105016316646968df303621be4297854901621b82154c5a91ee60aa437381050ea72dec07b90cc855322142928a46842f172483580b08157085c08282a901551a96352886508ee218a352c47908f625fa222c445113a11dc449444588f211ec52540ab909a041410b80ab05530ce41fd8ba9171a2ff2055c0ab1a8a3ddc1548c5313190aa67bb85991a8a174c3358f19055210e444f42a99122251c7fe88ee842f111410b81931101085e3a980ab055224f41eb81050b320ba43878dfb0d4e213c49489a3130e266443589a90d4a022426a83b3042e14fc79e8ba8909f02ac49e82a90ea63c6480a884988661e5e07b8f4a8ea70aa43cb4445855216a43cb8f73015624f4222846f0e8b1cf43a28a5c888b0aa42d48f730156071476382a1127a16642e986890ea6)) (q (ReplayFast.packedGroup 6 0x1762238e8f07e216c200dc85b01f62512004c009134602ac4928087036a09fc633805d0036214407d88fc803700244d1827f0156319c07b87cb0035021e00489a304fe02ac0438c6701ee017400d885b01f602c202ec18b0037006c0048087134602ac2d686f90cc61c0c34486f70cda19dc02e89351ffa237a00dc009010e08040fa8009010e006c4d180ab0b5a09fc63380f70df21a8c3318f630362080404487010d9603e4082820f015633ba082c549129a216c5f88945020a25f4223889881f30024043801b134602ac2d6827f18ce03dc37c866304021c043658a6d01f23ff40b481bd0012021c00d89a3015616b437c866304fe319c07b8a6d0e021b2c07c8ffd10a106f644888fc82d300244d1827f0156021c63380f7003616b437c86631ec61c0436582010d46022453680f90dee37ec31f847f1a6a0cbc09a8469152a33bc1068bbe81f3253442d8bf1128a11fc49f8c0f01f1022649a8a0710fa2fc423a8a0113ee334c044847f0132303c18f83b513d5006e05585ad0df2198c0438009134609fc63380f70036062c0b488ad11221f2c53b416984fe02ac63380f70b5a1be433190d910b62244058c7cb1289006e0048087134602c449e81690402006a0b4c93d015624942d687030d121be433b86630c4a02ac4a6893f1c6a134a058c0090161050e2d686f90df61b4c427410f810201f47db40b19346283c05585ad0df2198c46c88de810f02ac2d686f90cc602c400489a3010e111408788911c2a02ac0a1410f801202c445a4087810e02ac2d686f90cc6002429189a2810f02ac00489a30b5a1be4331810f037a021c4488e14810f043c00480b1015616b437c89a3037a17442e680870aae24940d886b5114e22742218168837b021c2ab80ab0b5a1be4331800913461d9407b8925036204145328a95015616b438086cb087a3a3c520410f81620024055810f088a050e10b8a6c821f0024532820b015600244d18925036216b437c86630eca03dc0438557020a02c438086cb0dee37ec234847b14da03e454a410588a60ce4277858f083903e621e8e8f0805021e058800904161c1400dc0ab0b5a1be433189a30eca249401c86f70cda09fc14e87030d121c0436586d30df6021c222810501f222443fc8a7114ee0bd442781b3087a043c24e84a305a6122c00d8a4a820b14742034087815616b437c866313461d9407b86d30df6021c4498a5514b611d40824087810e11ec3674087815616b42cc86f90cc6268c3b280f70e021b2c3698a6d0ae602647a5831f0866114c26b80871d1e2a2a00dc32100350416374884e81ff15e420840b18316002405585ad0df2198c18887010d96050c05880ff14aa1fa421c8471020a06f207fc0b10286002423b80ff0b9a2a540dec557015616b437c86b50886268c49281b102d30fd40de87c881ff050c23b80b10aae082c05585ad0dee19b437c86b5001203fc81a84390f9228c418f877713462a444838925218a06c44e884ef090205043f840ff88ee155c2d184cb015616b437c86b5040600242d484431346249478c8e5503620c7c19284ef09e2100c2c7858909821cc41508b0916820e241c78b3d0c922b12058c143015616b437c86b5029600242cc81690fce295452d84390fca11c41fa87c9065a0c8c0fb85cd099e133407f80b10ddd07de05585ad0df21ad452a8b7d01ee268c52a84710fd202ac2d687010d963c64082c5cb020a27120b4c143015616b438086cb0df21ad40048477048e110c0b4881d16fa03dc0fb87050e5d091e41b8a8a83ef041444d4143801207dc54185a9028507de00481f714e2292c3b58473134610f43fd80ab0b5a1c0436586f90cc61d947e280f70b9604144e541f780122994004850b0e0a02ac53685cb041600244d182cb201e042405585ad0dee37ec138828703ee091a143c55113663fac545427188e62a5c4de89d0848f02ac2d687010d963c645d589df020a2a5a105c009143106f6411831f097213ba0a8c4bf0ab62542058c289050e180a004c1bd016200240558151041610e44c6420b886616b437c85990316419c10590f7087e2182105c43f12e5054605585c9057e10fc60a8a4910ce05420dec1bd015616b437c86630416091c2a68e1511222252123c0ab0b922134536420b815602c42d686f90cc621243b241f788663d2a0e5c43f087a28920dec0b1031602ac2198df70b5a1be433187970ec903f65eb8be10a7e2ef2058c0b10156172407e81bd0d4a05420dec0fd016221340de40fd831602c407e888d054a06f62e48f190a9a3854423889481fb02c405585c901fa3ddc6be8a6c81fb02c400486070156172407e880502a3380453640ff8d6a16641fa82470dde0a2407f40fd8596155c05585ad0e061a2437c8677124a06c479c8d7d01f902c605580b102a2062c0adc5ad0df2166443590f7130d054615280b1815616b437c86630eca03dc3e586070162220405589250b5a1be4331876500721bdc336827f053a1c0c34487010d9618fc2e48f190a9e153444a8a57021e42f467782f50912122c16984a3019612d43028150816302c400441438aae17e470940b18c0e02ac2d686f90cc61d9407b84cb080a052c05880fd0ba2121c69a832f0282271c2e490ad13a503f605585ad0df2198c3b280f70e021b2c2e48f190a9a3ddc52b87ef020a) (ReplayFast.packedGroup 6 0xd7c10547778eee2842424c0d51c19211e3449092908307040df80288417082c033483b9a42109c6414839a11e1a3634681ed03ca33f2346cbc703c62eba198c2db0e4109061d883530c3e1a34349830f0f720cc42798bf8839f066412081db039d19de27b81e31225115e33b845712d206d44994239847208ec1278566906f176c2eb82731d1a1e7411c482f8a5a3372412c5ab0011208e2cf8c5a8a0b146c25d8504903b11547fd858b0b851c361dc83a70e19204e53082d713e9203e4a382671405011e7288046844f089c139480591a63f623fdc7f119da35640f38bea8fe31fc45e381eb19ad1fc60f481ed17411fbe77c80df1e051fa605d8eb28fcf078c5e647e598561fac11847d3a0763f1a28cc7d30a32149c54e47d38a32244a3e2c0a71d411ed602a805b17a91eb61e483c71b191e2e1e7856c8f030f54289477f8a5a16fa3bbc90d04ce254a3b5c419066e042a3adc55703820cfc3ad47698aae13140df84ee8e5f163c636874a8a03123428047138906113c6a1874b066e1062280cfb10e3e140237dc59d0b3e2632378c59b18ed1ba639185f08da7171c78a46cf84ce24a20dbc1b71cda230a0dbc1b703762332358ca9908e629a2194c32912fd02562cd847701291a8e2e3871288830f64220469f88fe1a7a07cca9901f2290a34fc3fb05a919de26588a28cdb34e44d1464983fa435a2d7c02719b116ae0c481428b330dfc1c4841889bf07140ad444b9b6e13fc68e41438996112c292814311e9112e225863b03622492225c9870287050c26f844b08f6154431d81b10b3216ac2e38f4e89bf3dc4225c14308f6154431d81b10b5d050e796863b036215442d686f90da6137c193831f1a463e9c0a188610896219a323cdfb0cda20e231fc33b084117b61958410828715443528bab0bda050a31dc15b0011112e2258f588c4b218c64346238b8e38a222cc59f08b1182e0908c308c0f031c4124603839a2a4a294d0d91185056e05586030a52056c3028d03123518162a88a6a8c0714a402e8aa68a5306240c985ad0df2198c0ad805d0c0618145d585290f89181646c84868c07171c02e887914da017438245ed865626420adc15b135116c6666849482b701742d48f730b6201740ad85ed1346307c30189870b5a1be43698c25063e203c803897a8c0720145d545ed831e056a2e8c2db12c5056e0ad89a28b9f14f45a145b180ba26622d7c7ad14d916ae8268aa68af341a44a945299756340c43345239826027a28ec2c918b1021e16580868a1706d466a44478d6a142a153c4ef070e13aa147c33d066a204a0e5c90908e623d2077c37f070612da02ec05d03120022073c54d1561017602e884d015603bc5418e1501cd03be05581cb0b5a1be433180ef112223e20e5c1cb00ba213429141cb80ba213450b88b50156039a03fc0fb1962224202ec52900ba15cc0e580ab0b5a1be402e85790ae610f42d8405d80ba1474004828f015616ac37c86f71bf619dc2ab82c70b521d6c19f832303e20cdc53582a7138e07f42f882cd00fd0a3e02e857314ad01762bc84470b5e173c239805d051d173e2b98579015616ac37c85b191521d0454a45af8ae6111c2a68a9500ba29022bcc57310ce23e4291c0ab175626a2223c52311da111c05585ad0a4623d438086cb1d1e23b2291c573121114762b9851d0156148c22388870806166453685ad10ae1be449c8b770395148e2b985790a3a02ac29185ad0df2198c2d8451d815615cc7bb851d0b5e15e42e7805d128116be05585af0af2395c7fe45af8ae616ba2e7c573129d16c67fe894e8b5f166405585ab0df216bc43389a51e3916be2e6899510d624a45bb89868af302ac2b984690f8a2eac48d457599ca2f6c0f38d508ae7064c0044523887a148a2aac9ab069a15da2a7cb731e0a08c22a1c5e70475148e21f89768a3b100c4438f1c826704cc0b8811088bf0e0c22f450b8aea1b82281c1fd0645135e8548cde899b07946804209899a2462056c08100fa0284056820889a702e41d244cf98ae3be2266c62314390a961528bc2890f121c486449d83b60a6207ac59101e9122e2a88a4c812b0cac04a44878aa223d2234c8c30aaa23d2222c59b1c61110e546855114ad10e625d8502883f15442e942cf859e0b5c323441d88ee3f2a0bcc2b705da0adc0bc82bc85a70b4c4af440985b60b5c4d6440798fa1c421f8c0bb1dd90f0e5448d3f15050ed627b84f51a310b3e4ea82cf14190e6e05380a90ad90db62f78c0d0e390cbe2e385ec85fb0bf41b6832f1b960d6c6e242fd8efe0bf46e4835d1b850cbe1b383551bad0cb62a88a68864743c41194321864229ec192832914bd0c861938329149d0c462cd8ef685ab407423342d38aa62a9207ec0fd0f150afe1288ece854b34dc0f08cf883ef42445fd8b7f03ed0a7620c85e309dd0a6e6768d1d03ba2faa138c271175904160828a40851317d4420408998d60222143c28709ee13e46c842879a1613d468b42719a160d7c6874247848e20bc5d281e119b5091e6808c9d199503f612381e101f9091e69989751aad085e7408e5b0619083e85a8c92841700bc016876883ef2fec5fa40b1980a02c46ea8bd883eb1c7c2f74089811236020dec6b10d6505a6296877a820b367452240f987b229a2058c7d306a62f4a044cbdb06b2362a043c4810f6d))))) (q (q (q (ReplayFast.packedGroup 6 0x343c2168d13079a0882025c0051a1a342c1d483a7184634240258bef055e052c0af8cb500b603245d68061825a378202dc16307ae044c62680e3000a343468583c100b601ec21684291a2634440ba812d175a09c40178067038e04dc30840358c3219fc3a44005811602840b28d0f1a16022c05f83bb000a342401a8bad1f3e18540648055014210b4689846311f632d411e807702c639da01ac12d011500160458113189a00d46118d0b00c200140a68cb5023a320421680c480c3022c1e5837d16e100d618a808b009600d40308453069101860458035070602847d08ff9105a403402580a11cce0f4409f4035809602847338fa1062a022c1a1834500c200d468783cb09620fa201ac0a10096399c18a8343080a044c626809b175a00bc0a58d0b06be032403386131cbe00d4080409b80960284045838500e1022e13d808b002640da045d0211a12044c6268167196a03940458c231a220284733814b1d7218bc31b81390136058c318820a844312a41f6420b9902023608c8bac81173444041808d175a342c1b18cb70116059e11080c588c6344a046cd11073e0232042c36f020900160898c4d000a00d60718c8101ca0b62002c005010a344401a8d0b20420bea046c119190100d60428d11000a343c0628113189a00d40508d0d0752023430f86330202059c5d6820b06a20c2a105c113189a00d46878d111a1a0ea4062808d0c4219fc1dc843507b9059e1ba861a810b343c0898c4d006a04b45d680851a1a0ea4138861a810b04b45d68d0f1a160214689842d017d021608980c5010a342c105808308c6022a01bc3d9020900166878d0904922eb40028367006d00166878d0904922eb40898c4d000a00de0968d10800b2e4c30f8633018a102c75c8005006d022e65a8113189a053407286110c2618dc30e808b027105961e584b307d9022e0898c4d029a02840b381651a26341c1e887a10eea022a172cf9f1d4a1c3216cc1771969022e67a808b19f504de0b186370d3604dc11e82d905460b94683461b996e030477a43b1879a02841f64113822632040928d11073f10a4685437787aa02f2189c27f1c6e1d92183c3d11da90bee2128d1284f7344c110cd0b084a34420e3c2f1175a032403b8b0704420bec1838d0719f618e41218cf5101a11b45cf84e5038d088602580a11c36331c7d0827b044233ec5cf865d19e907fe1bb8104817f04746404037876200da050c7790626028405480bf014e1e6467d80d5175a1c9c0ff8758862702fc06e8d0f07520ec468690211a11081e1ca8104817f342c05280a7015203746878d130eda308c1038d0d0f22029405380a90eda308c06d8cfb03fe029405380a901ba343c3b68c2301aa2eb41de8727017e1b5437a420781ba343c06d8cfb014a029c054876d184603545d683bd06260ea410388cb0c361a2c1cf4207814e07fe101820d040e331c0ff8cf48f230ec48068d088ef3033c611472781ba0354138472382fe3bf2378c5a70b791b8e63289a68523167414846838cd6236207fc6b901fd188e2e386e289fb0a7c5cd40658a0e097c7ce4047808e309a003c53d1001000e2468eef1f2900061e384ff00060194003800121c60d3a26ecceb1aae083461f4403838a2bfc1d5c8c50756266c7f3892a8757243c4cd895485e706043c8421d8be61de210bc5a7201104164bd8105148618ec0d88925020a02ac5214105948a08745198217020a28dc20185f10e361bc4513421d820a0bcc4f6845b053e087429b85c485f3169c29b42f3948a062c10b8105146e166c513888b0aa2188a10bc21711da041451b897b11b219ac2cd84030e4e222c2e94217948a0b5c4f682cd05b6270451382170282193210bc105146e1544476897b11b2199c36f86d70cd606e42cd840303e2290426e8e7b0756174a082c97b10ae291408289c105b60bcc1738b3113da0a1417c845b042e28cc51e848d0a5a1dfc72585d71ba50be608289c105e627b41738a4505b60a1442b8d750c8e1a0484942f3948a04144e082db10ae17d43bf8a3d11da214430687230be20be210bca450866115422d8a2d14660fd424685f110be1f6c38e84fd18e9041642b8a45020a098c17989ed05ae085c2d390090866115422d8a2d18e628ca10bca4504c60bcc4f682d712f6167c51e821710b61a0c1618f331271216e52285f3091a28ca341ca450b421234519818b18c2222c2a48622842f291416b827f042d0bce4bd827f10ae29142fa82c1061a064c3bf82cd146628f4246821790b6217a082c97b10ae0bcc2fa877f042e0414341421792f6085c49c885705e617d43bf8a3d11da06d40e68cd50fd6331a341ca4503623d8c3308dfb1f2a0be60c98a32842f215c17985f50efe0b0417c821711da04141f586828eff169c3bf468390ae37bc4308d1685f3155c42b8cab147a04141f58d570fd62e7447642f392f629144f682d718f23f8417981b10d06198c17c855719560412430c1cd1479217e14c90811c99216e0e688ec90af215c51e8a4512f609fc14f88ed13da073416b8a8e90af100c2d3852d10ae16f4219885b1bc6249c2a4831f08aa116c5168a292049216e260852d0b4e143c72c825f1bdd215e4bd8a450bae17d42f98cab13da28cc0d8848d1c9507be0e68ffd04ce07ba428c2db1915213e0558924909b10942168cac8417) (q (ReplayFast.packedGroup 6 0xc3412780db04ea1fdc46441af88de10646be40878116052c04381b900360a4c33386d70bea386428a814b037237ac1448aa8810f0a2454e404f809e0c7c0a5801b0bea386428a8289010e14cc4ac8ea31539021e0c98289152617d470c82890a6e1394027814b12b2244c082843b036a3392027c1af010e0acc02781891bf90ace04381af0bea386442487df0265021e0d785f51c32212429980871c6604ca043c5f5010e1d5a0d7c5f5058e06bc23f87b6835f17d40d785c1201a064c2c5847f02f611920d7c5f50b820b1c70c8289087a0c7c0c9814b003614542c4858d017214dc199833b1e961a7c86880ed0a92389c0aa8f5f0e5a0acc0d781b11c762a7213dca81116628fc1fa8479086e3922107cb610d45052e144899e80370a2400d814b133d07ce45980fb1501057613d88a48297062400d82891bd20a2400d879714fd006e2fa82890b82162c07b801b0836179c21e84a08037121c0a5820f0bea17042c682890036240c0e6800503b2304c3d981d50fd610f44688011058e25940ae89490ee607cc542401b841e17d42e0858d1c320a24243814b003600140e688fe8037239c0ec8c130f6607543f5843d11a20044163815d0036156c6bc84dd05b624ba00dc9a310e2006c16d909e890f083c2fa85c101ee162c1448e19090e062425088e703b2304c0ea87eb087a004476982c702ba106c42c889d0ab62e62250c005039a022a243c189041e17d42e080f70b160a244508855083607342f38005087b304c3f5830c841f064c24380fb087a083c21a81891155083e24380fb087a083c0c48854841f0a240e6800503ae075405b80bb00461254088820e890f26a421ec1930b8e17d470c83f5087a03ec24385330312022c22c88ae890f041421e80fb0bea386428a81891152140445a443d880a35f44ca8435087a110e2ad89a2887b12343c343e38ae6209421e84a115161724221848707c5128602e81b1087a213c4ca4443887a02ac4ca89250362017422144878012064c21e8d7d086602ac7a580f718c62652057c0af09421e02234cc4717b1111e13f8e4b05ae3f8c0ed885e888b174c222866b21d1110621d86a287db360c54842f99eda0be410e43b184fe1c543b243438b4e415a16cc4bb11b206e428d8c1681ff03ec0dc829309b603fc33441cb8aa211cc4bc4109973e022a04ac4851c39022e3e182d91212022c429809501ee233423a89150b924052045c91b0116121c48685c705b2072c47a809501ee23342cf8e470e1e15f435c83b10211022e48d85c705b2072c04a80f7119a022c234901481170d0c46b89150ee2155c48d85c705b20b140e5809501ee23342cf8e4707c61bcc17486ed04fa246436f8dfb1c7a2574149808b12250d0e16c81cb012a03dc46685cb05021f0c7234109821223fa04ac09504e32464466863b0362213a04acff1119a0b6447f8d7d012a24645098df31a5a1be40d888f500ba2434243832b0685025616c8d7d11fe23342cf890904e2246c2e3809504fe388427e8533122624341fa8435091a12ec3778f68812b09c404a89130a62169c470891b08ba16f42eb82d7119a09fc16c8d7d11fe167c48483f5091a1f6c725865703621344297890c812b233447082d9123609c46be88ff0b3e242404a890d0a660fd4246827f05ae392c32b87db03621524817409591fe246c26588cd11c223d4243809484e323fc08282d91212246c1dc88f4835b17cc1384139835a04e21f4c7b30fc90ee61928440876311dc2f6439f898220ba1a2c0c5134d0d0e2ce844685f7171c30742e5870e153a03fc47900fd0b66466891b0316214c0c988e105b223fc170c0fb1c550b6648d819311c21f2c07b8e2a85330c94082409589e609fc16b85c70b36025423b89970dc219cc33b866f05310abe2968926852306c402e42878d5e246a13dc0fb14e509c62fa82ce84932b4c110cb5b06b22d42058c0b10209082e29686f0838f03ec14841bb8ab6054438f8e6e82e3130c277416799a2339a0b2c8bd17a1058e1438d1482bf07746b24143918e24444ab81b5133904e63f188d0826f10d42e3859d1e29044e0e688cc82030b040fd82e1057503164d485c7130e15cc4ca847311f20f8a05fc6cf119902860e6800481372f840f08d56811b3e5c5f0408b836232aa030c59f1089016e030805b0116254c4868999036a2492045c06100b606dc04589251251022e02d8061011602344b685ad0e061a24748408d80b6018486c408b8a522332030c05b1dc207142bc8f73054201842a98f650a4a06ec0a1866b15e2174c0c581ca80c309cc3bb850b1219016e1398209038a0eac1508cd4809742ac6614035976a1f9c603402f814e09544c94005809605c468580611a221094689808d000a3bf468740059a160184688804b00b604645d683630226313401780051a1a00d40648d0900ce184c30e8177196a2194045408d9a16018468884251a26016c02580051a1a0f0424b84a91a1e0d6c04680051a1a044c626802f01920b940338d090c3219fc1ee83a901172fbc6114061823a012a02dc04b02e200140798177090211aa025cd0b190201845d6804b1902342c21684291a26344402d83511c2e09c202dc113189a00bc0028d0d1a160f0402d8d0f01923e0c0334035800a34347cf80c90069016e25383b08097320468580a10096) (ReplayFast.packedGroup 6 0x2b8c59b8429167d01060c4830106120d442ef85a30b0e17842ea85a50bba012c57790eb038a1f34020872515b6080c3a682410e160534573404b83260c2401783510bbe17842ea85a10b4a17743948b3f08be0e24092811d166a2cdc59d824115c60c3c1dd80c901c610ac5db8821000900be1a8804b005e035c06f80d103220e641ca843302b2168c2c185810bc216842ee86a108ae1f5c137c50f0a2d056618f85a51afa034406f80d7015202942d185a104de151416983ab08062af456b8ab915ea2be45438517196e0eec27986110d220d3c1fb8f78805f0564025802f080609b41e982750ad63e6a1e9c04b080609b42ef858507aa075c1e98f9a87ab012c2c185810a1e14ea017c5df0b4616842c285171f3600bc1e9c3d307aa1192017c5a10b46145c7cd8159009600bc136856a82b3153c025c5730b462094546804b063e16942d18825109637cc38086cb1afa0ca41eb84a2809716942d18825109637cc37c86b50aa605642d285a3104a212c6f986f90d6a154c6be804a82b316942d1882514fa05642ac8f9b0785154e2d28d7d0f9229ca2a3c5a1117109d62d185a10a8d00be2d185830b0216847538eb704ea100c01785168a9f1fa474685a30b0616042d080bd005e151e28b853a8a8b168c7d988270389115e74685a10542168c0e28aef08ae417c0a182d71665100e2d185a1080514ee2d083eb172e2db2295c5a1068a06e40454529953e156c553448585a238a20a7c7d11e0e053a18ec48506391496241841a810f13cc043416782ce33aa28ed06f1329071e23c81c6864707f40df83228a3309cc66a450b82620aaa280c4590b9a0b621dac425195d017e1da805e89fb1234223444b83e6268213dcffd1eea3a420f9c1f304f50ed61da844a89f316dc2dc8c06863b0b1474d4035863a00d20b8c33702e1052e1b18104804b00940a544dd804a14aa26dc0250bfd10ae012842a89a300942fd44cd804a18b2261c0250d3512c60128600894f0f5441a44879afe13946714475932a3b8c4e9441f8f66093a20dc72f0ed6106a20ac3d51da90ca61ca812d07210c9e47583270651100622a801a87b31dfc2eb8caa8773113400d43b181f60ec21d9c45d00350c7618e81e103da34a218ec4cd1ad50bfe05b811085ef0c7428942ab81aa0aaa164c35b02090aae1558da9059204b46d242c9884e325a155cd8f061636141558d9f05920bae1aa810485931b146d242ab861609646c24291886e3afa10ac5190209054e66e868f0a75041e3d38393020902466d484f91b1901d62ce8ee8804b009403a82f1001101e60dc827080eb009403a80ab0b5901d63de8075004a16ac40f40758df2198c3cd802505223d8a012c1530f7a01d4012877c80eb022c03a81b50f3501d6133807500f2085432d86871d2101ee0da808a80ef169c296863c804b009442140738b36107a012c833004a054c039807b00ee01e43c18f430f0901ee039802511ca1eaa039c02500f601e433c86df1e92151c414879b0f56207c41e807700f2155c65581b1194d009641982c300e61fb441e8091004a01ec03c8747102a11ec23e8c290f6e207a048c5f3102901ce01282c90b8e129c3a3807b00f23c5c32186450dbe0242012c83d02a6062c0398025040102462a285710ba501ce03b807900e6210c3de82ab0f5501ce40a848d10850096048807300ee01d403c82eb02820bfc3668c1903fa07ec0128803020e0e8c71342eb812201dc03a80790f7a121c60c82eb1836210c16887aa84b30d4c082409182ae20543de87ed1086096408283d905ae024212cc81510861ef403b807908ea055c24088430fda024c039807b05ee0094419848906ee153440b8401105211ac29883b8812312042588091012601dc03d8079198232e465f825907660bdc1e88181082912c663d89dd20e9121e40a807700f205043de884308eb1eac7a182d10cfa1ba21d9c47300ee01ec03a80790f7a210c41987ab0a9a3d0c1d986a70cf50ee663d83151b2d03be077809682a7054c41e82ad88b6006a0a9c07700ea20f42d085f500360ab44ca845d08aa1f3c6be8a730fe6147439f87e102a6390c81a42ad855a006c2fa85a108ea121c65d851d09621d3c39b845d07721cca258c48108fe1cea23ac2c1003610cc2fa84750fe64344258859f098620243ee86d30a9a1fe2261c07700ea03ec0a986410d6e2df2258c01b0f461e4c3c6845d07721e22164c47508e61cda156c2c900ee01e440a87470f5620cc23a879b055a129e2a687ec859317d42d082c918b22054243c7f308e61fb20e7c4ff039d11be02b8004886f3a7c11d437780521f54851430d836e254a0afc15f01190b56324820084832b742f4417582ea0dda047c241011d006e14f801a8567067c74b429d885a3282144c7e3057107de0fb8104849f30ac3f58232849706d40dc89528297016412541138226267a044c1d9170a304c32a4087887a0282027c4370209006e00d85f50b82162c144808b039a001421e81d503ae179c16482c1004602dc3a6819305a90106163830d0436234200dc28903262a4c2fa8e190512006c0c9804f010e14cc556814b091a10ec62f8da31b5a0104044414b8bea3864144801b0296013c0438533155a17042c4858d0b160a7416682db049e26fa14ec5f10fea1c6c51586631fee0a72127c2c111a2))) (q (q (ReplayFast.packedGroup 6 0x168c2d0802f15a6141c29e8ad50062018c1c18abd159e14ac1f18aa480632b34122835115920eec0658ab70b2e2b1c1c987b909ba10cc34a86930d861ab42b185610afe0f842a683af0922084a017c02b005e022c0f3815915e900be015804109e6000400685e10bba00bc2838b6321da04141ca806304762bfc3aa803100d201945af402f89e600042d185830b021684284853d005e0e4c03583bb001a000476f84f3025e2edc59a406b801a3b7c5b28e53169900be00685e10bba018c01740658e0e3aba015c041000200342f085dd165e2ca4593802b005e00340008041165e2c9c594802b01c22bb2015c00d0b461684031863505660714592802b15b2080c0474041801a168c2f085dd024a00340208ac10b422bb40f5827080c7014431a4041808200342d185e10bba022c0f481251579015626a85a30b42169439c404183da0102017cc2b04650006017800104be39e2000c0010a2a168c2c185810b42142428b402f800214542d185830b021684137400181020d44017838915a600040068b2f15fe079c0638b5b00ca015425290e116da0934589825d0ecd01561c48b5b16d610b4572811f168500be2c185810b0e161401783cb079a1652017c0810002168c2d0802f16ce2bec0b68534805f0344040835100ca0004006802f00c60dfc01e805501ba0274308806b15da1a5c574406b86a200340348b0503ba01aa04ec00d0d22398c06f809d03ce031c03490e50c2e09ac58140df801a2bb45748aeb03c2192a04ecb27160a2c9418781dd01390156000808100ca0344017806306fe00f402a81a71cd5037606e87a080ab0d4400685e10bba08cc02a861101be03862d185a10756056c02d406983ce17da02ac00d0bc21774119825d06fe0d44348806900aa2c5c58c8425061e3c0458e834f163606041e380830ebe129c590406986a22bd4780842515ee064457e405580aa00340cd8069164e2c9418784d1085203840be8ae080d30d442d185a103ce031c11f820500d2185c32f826905e2016a031c351001a2cbc57f839716b6079c063803100d218443488f011db22d7a017c08100c60e5c27980650e86425c76d802e80c713cc03140d18b42168c5698fa501022b4c5648001157a2b3c0068ac100ca168c2c185810b42034455f8c4f04c206140ed8128830b0d4478084250e522b2c56883e503022e42068c001157a00342d185e10b4217745618c2b046603441504081800200342d185a10b4a020429e8b2f15fe079c071856516a1038e2d185a5068102062d185a10a7a2b4a032c08100ca2b4c1c490e680cb020403284f3001a160c2c080e3030a0d441be83890a1e2d6c7cd8b51165e097c18781e7018e3bfc3088691069e3c041e28b5f16d606460418766830b0204873812f1685038e04080010b4616844678afe81030194279800101c60d440408abd15fe2bd457d837f007a109457e80df0c221a447808af7085217f456f40df801a194c576408181c601940b680811592037c2128ad081bf12a4394408181c60d4403284f3001a00c40c28b2716b62d1c0f380c7048601a43088e6321ca2c342838b5d0c0e037c58c8b590102095c3b3418580ca038c0b6800d030a1ca42548425165901ae1a8806a830b079c045416d86a213cc0068b67159e2cac5ab837f0062079c0638b4f00d20c3c30886911cc60d3c1e38b690a0e2c4404ec1990139038e2d185a101c614f45b340e3820a168c2d280e315920d541a08ac681c704142d185a506de0d8c1a08b4a80cb038c25980650002018c5b58b4902da2b4c57f8031001a2cbc0f38243018e2d9c5ad8363078a189a071c06500020f9c62b83510f16018c0068ad3165e2bfc5a48b6b16da031c0f380310486037e0b683c90c4d01961e6806480c7168c2d08534807b038c563803d157900060318000805f1cd43b04001800200bc0d885a30b4216947b982a1031202ac3a88ab3150e34142a340c9801a07940f18ac080cb12a476a400180ca0d4401780c901be0e5c000811f15c9056600685a30bc21774092c19f1856047655181c480032d6c08e80010f662c4a000c00d165e10b45b581e100020a5c5b68ee5169104762c185811f363b3428740df8b46168429a85a3038a00bc00685e10bba037c0cf8c2b1545037e00685830b02161c2f085a10bba161428983cf0542064c0c2825b092a08dc63d8594819301942d18ac915a60e243e68acf08522aec21286eb15a1019608290e701bd00be0178b3500c701442d185a50b5e0d22017c00d0b46160c2c085a10b5e2c8c561802f168614f429a835109e62cdc03180050a261cac1e088751671018e0068b23018e01947298b44805f0034591801f83da022a006c02f001a168c2d0853d001a007c03181d115a5007e2c18581003e0324287401f823a00342d185a10a722d6c00f83cf1c150476031800d020a168c2d0811d0a721444569834716a22d6c1aa8b6702622d0a08ec0c91f35034626f83aa80c7003408285a30b4a439c1a0806301a20882071c03300622bca06fc24901a303441b88ac881a30d5c1b28ac681930034873402f801a168c2d087b0803f04142d185a516c60d4c1a08b50801b00bc0068081003e01f46018faa80831684138402f805e3a2c12985870bc216841508b3304220adc0048762805f0c24017804b00822b0a025c119071e) (ReplayFast.packedGroup 6 0xa8403c83390fde1c2419b8319002a14542278d431ff208246a8826f178901e600487b100f20c640048381064608b418f81f7030a171c18083448647063c15083fe8643063c02d43198f76017c1e68515079e14341e580bb1cd21324284858b061311fc23243018b36111217dc00903720d1210ac2690005017e02f825305ee017c19c851680bf0bec17e821505f60bf428a838106fa277462b801b0f160bb41808a9d14222a9c16b81d700bd0c0600d89dd18ae0bb40458ef903ae146c3468aad05ae285217ec33907cd0bee17d833905fa2664045851b133d0bf628a8517012e03dc1dc82fd142238ac55342fd87720c0417e8a148603145404b80f70eca003455682fd8a36022a17dc51505f62c54091809685f7094c17bc28901150bc61698d9e85bb0d441ee406786a2019a108c351042104161bd810485b70d7408242d586b20412169c35f02090afe1b5810485530d94082429786e60412148c36102090a2629081048503149c082427586d20412138c375020909be1bc810484d70d34082426988760412109c59f21dd081e160828881c3139407040218026008209bc471026d081616187d2834b11cc0d241f783c611ec0e841e583ee08140f28ca2840b13d442641f7876a328c2138dde82bb05744ca41e59076109c27b8ddc83670e4417e810483570e5c0fb4079899601e47b941918882041201cc4bd0a961724109819103ca06ac102820708e6123417d8e5d05021cf432b855f0aba00e470381b305ba127c1fc83f707b6136a133c2c30aae113c29288dd064500260048aa484b70024358425780121b8a129c009155509360048c6481f3002407c424b80120cb2124c0091285090e00489e484130024104424180122e5a11fc009156508b600487508443002441f421380121f02108c0090891081e00489b8840b002450541ed801228720f2c00913f5078e0048a6883a3002445c41ab801225ba0d3c009155d0696004890a8337002448e419980122a620c8c009144106160048ab4830300244f0417d801223da0bac009150d05b600490b882b700244af41598a522a720a8cc2b03aa304c86b412996e6383c14840c592b2099c50a405d85b62762004c00900ba06c442780c481571f2444f4009904a2a7c00480ab0b5a1be42d48345104a22bc3a08a5c801300240c7800909be209454f8825015605642d686f71bf61bfc36d8009011604a40a889d9153a056c1668e851c99056e0a0810121a6103c16a864d0b2616346348e691e6a0bdc81b4159904a2a9a094c8250b5a1bdc6fd8e85199d02b67d980ac824b10243fe411f85ea1c5c340411d820a0c94535410d87f62e8a071c92901f6251a070c37f1d81037e2f185428003000415f40dd80021f62068c0011e190326000873081470004256409d800206aa047c0011d9d0206000822c80d7000418c406980020692010c02700421c4a032c2cf08e9018e0f1808a80ab171c2cf8f4c809709fc16b909a808310d4390400d85ae1992003c59b0aa201cc3048c4b1c4a18342bd849c8003000409585d50bba001c02a800d086600042ef85a30bc216842d28041166a062c0258121068a2d0c1208c6508160aa2003c055000e00042d185a1070e3e6c28b812b1685015600080550e12168c2d090e70f62041400685a30b4216945a8843f064101560038105001a168c2d090e71f3614445ad835b16c500f633f84cc801b00040958001025a2cfa003c00702560002003c007007a2d0c0068b230002168c2c185810b42145c045850f03d2015c5774041807a2d0c0068b23000216842d28b3f0f7e1ca40f1846f15dd00f60258000800f001c000803d166e2cec08280e306a62cd201ec0d9171d001e0038b3b007a0414020835d166d010601e85a30b42173a01ec001007a012c5a1403d801a2c8c0038b3b092e00042d185a1007a0e1459b8b350c9e001402b8aef09aa02ac552403d801a2c8c00380150002177c2ea85a1096e03540ba825f000a078c13840078002168c2c185810b42001c1c68b4304de0004003838d16860e0459a838b167e0034591805715de07a402a40078b461684003403186ce0412017ca79005703ec45740018b4209c4017802b0002168c2d08031007a010455f8ac301922b4c29e8063063e04bc1c940638b4616bc2d2875d158d01062d185af03c22c3c279804116163e7c30886910f722c32020c5a30b4a1d7201ec00d0b4600ac01885af005e00042d28b2915823b7c01e875d164900f6279800d021a2c9a018c031007a2af40f08ae8807b079c0514031801a2b0457681dd160900be015800d0b46168429a851715a62cbc58981e104e100ae00685a30bc216842ee802b0a6a145c0ec8ad3165e00bc0188aff0466079c4614031801a168c2f085dd033e0472017c5a3040607140068b2f15fe081458f402b8b46168401781c500562af41a2824b011500ae0208063005e00ac01e803080c700042d185a106a214f4876403d8b42168c02d81c5007a141c0ad8402807b04142d085a300b607142c185810a120e0c04581e715f616842d281931d1100c62d1802f038a00ac02084f3000200f4283803100d62d5201ed0ed040d00c601e800d00023b7c27985a30b0616042d085090a7a0d440188b5d16a62c043dc870700d100c61df808b03ce2bd45db8af2805f00ac02084f30002)) (q (ReplayFast.packedGroup 6 0x38c00b80fb03260b0421e80a114fd005e00082ad02d2056c6be818902fa167c42e889f07ea09fc00b88b4832700040ad82ad1afa06240be887320561cf2071c17d02b606d4071818910b905a607f8189116103fe000818902fa056c5f381690ef614540458193055a35f453988a9151a412c07f419383260664637817c833300040ad84971afa022c3bd851502d205f45448a790b8e06720c9c0010ef614540b48be702b6064c6be818902fa022c0cc85c7033629e40cec1b9091613620cdc00102b6064c6be817d003610cc07d83f5115e412c36c88b4833306240be815b151203ec45d419189123cd20c6c48d152506161a085651afd05f600083b300020a7c0be8169055a0f9c4ca906f1b120606135899e82fb00041568995053e056c1a0817d20de0f9c6bf417d82b60c9c415416d83ae00120b0c2f7133d056e2008000811f00040eb808f0b1e36ea0aac27f05ae012c0ef8a8e82a7280c21a88da827700042d3852d1fa902de0eb81d5016e21ba080c0011cb239a41ec82ee81f332646d584271b4d02662f58d5280f72e242148bd480b7016c03d8be5010a36ca03dc2eb05aa2fa202dcdb117c6052c6d7403997a235d40a58d6e80272f4466f81e71a8d00263b7851b100900060b081ed001207dc02d8000801300240b08101030206140b683450b3e171c17486750dc21c6c00982d1214204d40cc4009801200e41a2815b03a201ec10c403985420d12004c01302c200241fd805b007204ec0aa809906720bf407c8bf7030e054c05d82770412353a0a9c013201a12540a4405b80260fec5dc4039802611fc1fd84b508d6095c1d190211dae3c92004c1a5033a0d14116800905f60642004c1a50012016c2cd818d02c2069c01c822d033a066c0be8152834b062c02d419d80b606340c041999c9a122425a405b82c2016c08081f7045a06641a281810012166c12185d30dda38f4423824a833305840f6405b80b605860c9800180260fec0b0880702c2000409c801282e304dc47d416184b6000407c8199030206141348330800305b411f8171068a167c0b081f70ba619ac13f822100020d120b8c24902c207dc0b8417d834a05f2085c45307fa1d2c085863e8323096c39e418f97b6360416a8d8a82eb09ac6c440cf88fe033a0a4c3fb061101a61fd8068828f00a40a3825681db11fc1fd80ec826f02dc72740019e3e0002009c14902ea05b40c285c70026063c09b81988027004c1a24171830a171c100815a82a7171c242414982da0d142cf81a70b9205d40f6818503c611dc7a6407981f601e209cc3fb08fe114c7a58419066603b60768256819f052423540a59546067c28f408381060aa416d8bd881070bc45ef401d803a2f4c1698d7a803b096415f8bd48003040400082e30586051415d81a701723aac0f880a5040e0a2c2c8858d0b26007404181f7019e11ac1ce81391852002209cd0db02a5033e11f8345010611fc009c16d0425000608080830586000405380bb04da07ec09c82330462164c2f18e6700260e942328193092900060808193068a020c11f816d04a6020c0808345032216342c88185047e05b40b88593011e067400080cf048202f2000c16d047e16442c68593104e00040ce82530483167c0fb846509121e04126419d8012069c0fb839d1d5a144c120819c84af11ac81b8466819f08fc0d3816d02e2002412b80cf0461095e2c9808303ee07c415a830084a711fc109424d84820cba0b8c345010605c4109c1f704ae40520b8c59105160a34347855702e21d6c3ea4191868a167c04181f7058606142e381a703a2066412680090aae05b41a582130dbe1c6c4ae82530a5e03e40c8424d810607dc2e38345020207440d3854b04261c6c2cf85d30cd617c416688d103fa022c0dc897905260a0412b83fb08fe1e7a080c24d045a020c0fb81ed02020612126c24d068a020c16181a702ea11fc3db82670bf109360c28405068a020c1268e2b03d90c0e13f8a8e829b30ec65e814d18b903b6076814909a63d7a162c27117a902be05d808f015d0af64fc854d14310ac66bf8bd905aa362210cc59f02b6078c11f821903260822150c08b02b6096c124859f1ffa19ac7b7818484cf120c11082a107f6099a150c1f703da06142cf85c90302211c0b685d2849733c40cd4201811601841a2418d82c2020c190416181060802080c0550689020e0c581610012069c25e8481028206142cd82b1059a020c51c846b09120fcc3ed827f0689020e15882cd02820a84080818d02c2002412581a7030a0e740418ead0a821f8c12983a307a20c0c09f858b0b1e0ddc7e4851285630a840b080090496069c2408141030a0b1415c859308d6119c181839d0912205c12942a18902050416282a10572164c235830708cd0a860b08009049605040c282a105620812150c2cd034e12040a082c5057a164c2c6859108d6119c1ce82a10e32150412e851304a50c0e2408101058a11ac2338ead206e0f4401384c71f9a16c2180c46b073a30a2150c2c520e20aea0b0c2a1058a12040b087b7095617e2150c2c5028212040b087b705420f44235859306060ae2150c161031e3b520b0c48102820b1451c813f08ce020c2c7831b0aae0ddc420816109dd01e61fa841080bf145402f80790b4e3eb418c407980f20cec19f87b080f301e40c9831880f3) (ReplayFast.packedGroup 6 0x2043c5c30001020e2e0800080db005c49b404d802e2822024c017143d01062da80008007005c000804d0082012421a859d092e35f42e3806d091a000c1fa849b0ab21b1c36486b50d7e10342178431052a1b9425c84fb12d637bc6dd89690a62412a036c2d70083013424b8d7d0082263202cc0170ea501364ca800100b2116c2f9820b009a062c071859d0b8e025c3528c1f1c5101664cf800108b6062c071859d0d4a261c4d180010be6156c2a6847d20da0cba026c2d7012d012600b82d7140500ee23e84b6805b06e43364029805205dc00080831922117476e40298002020c5cd80291b3e00b43d980050076018c6a7403b8002005c0418b9b08ba00a401687b3000a170c2c68d9f04e62a8410d8e8d1b4238b474a84f70aee35ca016c001010600a46cf8b9b19c6022c0f481df010e353a014c08b000200a467180830a662e6c1f58da102b206e427040298002020c2998fb30b5e1f340e2804906ee00a40cb81a1033e34ec01d802d011500ee00b8001010614cc7d987cd0b5e0124014819f000a01640d08d3b032e07141bb8203197a0e1c6bf8d89061e013401d84b10cb207e41738d72807700ec0908c5c809b03a40728c91022a3172016c0170406020c65e8bd91fca353c74682251d2a30ec6b980c1005a07e4758806680930004041845d1b3632f40368051009201345ec8d7f1876053462e80c11409020e067809d1b12028c15884e50105027600080cf013a1154482812d0161033e04580a308d2001400080cf07b2039c3f58d4e81cf000400b808b019e0f6407381750189039e000808b019e0f64671826303b6079c0028bd903b24302067cce3013a039c6a780cf025a2f62067c1e7019d039e0008ce3013a11540518bd9019e07ac2348d9f000a14dc12881010561033e000809d08aa0612051c12d013b000400b809d0b4e085c2e085d70bb6028c5b980af0472000404e82170146169c2e085d70bb602bc671821d1b3609a445f40af82520712051cd9b17b2052c6c4409d9b3636240a58bd916e6366c148814b17b20bac6bf8c3b0616005c6cf8d7f1e0a353c1cd85371b42121c272820d039e00140ec82e5050e3f3c4ad4069811635f42198a9b21060f9c5448a6b135208bc08e83f511761f2435d866b090201a459e80e71ef101a600085b91ffa23644b08e1d154d017e1448aac8043000423f83fb216e042c7a5841911ba040c03480210b4e028c18a8149015e04340bd40218002041404e80ed02163d2c02f85370042048c70c40218002041404e80ed00be022c06780210be61c1444b8979154d03ae0138160819f0a04553406988fe0fec082809d01da042c7a5805f0832040c7ed80ce80430084436405f8216022c08b81270272005c23f83fb11ba3d2c0818419066605e485b80e1032e03dc1018405054607f41bb814502c203ac1769065047a0974130900d1cce0524118817b00d2125c07e8399006a017c10886c10ca23a4c15240fd8002005c2d98005213203f403d89a3143607846974179802e11fc1fd90b701c202ec09c82c30faa07f40bc41618faa07f432a412788fe0fec46e81270831053e00b82c30faa05e2093c01708fe0fec85b80e1066604e412b87d503fa19540a2905e822f000400b847f07f642dc07084191e960e1c11a806f024e38642e185d70bb6163421b87e91d1a417c3ce8655027103b6000845508fe0fec85b841b08fe0fec20c833711ba3d2c2ab81bf01da0b0c281409d802e000423f83fb216e022c0a78625050e09cc22a8f4b0832237408183370052182c00084550c4a058408b809d179a2f242148b86813b00040be814b055235ac27285b3013a091a0bec0011aba09bc6b084e50b6602741824161800218945e28d510296352a0a7c10b1e96050c0e28123026b005c143851882171154000410580020fec7fd40ef802e07140a1828704e6336a070c10b0f3d008601089a8812f005c4b6402180422654433810501de147433682148043041407783eb0cda000409a8161089a025c01080e0826b120c30540e182c204d407081811bbd0386070818117fd038600b8085029609c46ec8dc718721fbc070808b03ae0c1209acde5026a37b204bc001089a14dc17c80971bca37b4093813582963022082c8f9000203bc22a8105021b00042d3821d02460432082c867132a0f9c28e8269041d03be00b896d000211443128105132a17cc09a84891ab603bc000847f024608747b6858b0b3104d616b8c1f13322f044c340ef8002114423f84210be603ba082c00108a2074c24484b51e9604d407b814e81c7003454480171406302c539400d951226340be808b01c6005c0008a03088e11f4244827f05ae17cc22d84b7001a0f5c7b187d1151e05543428681039a077433886990c8e29d479d9059085a0412071c01714060b5c071417d811605a600b8a0302b7003446c40ff802e203a071c0170002280c13d89470aae09fc17a909b0d0a06c43388cab1c8a29fa00bc001053e005a043c7eb0009006e135842e802f022c000801702b60ab46be817d003610cc0438f7d14e5021e00b815b01c619843348dfb0d722df40438a890582123466789cc81c7005c3b2817c802f00040718017058e03fc0c485f5087a028445840e382fa03ec00b82c7010f000407f815b14fe17d404340178002056c07f817d0bea)))) (q (q (ReplayFast.packedGroup 6 0x1bc01cc0a7007204340c985370aae09b201cc279005208bc0538279005201c4077814d00fa14dc04a80d309ca138c02e8b9f04760b0c08e803880fb064c077405d828630ac0a5805d0292085c04182b30a3d01760a1814b185601f401081d518261ecc53380b70022147c0758179019605ac02e8da701ee33946ba866d16e606e406081ea82d7032c0108d911a9633846b7866d03ce06e45ea81eb01822dca02ec0cb0042358c336805d19be004c0dc81a516e501760f1825908460304280805c81973af4065414b843208b4662414398560fa40a482170106175c2ed87d70149032e1108d78810b044c04580850372032a042c5c702260214065c0550229021618889790976267a038c085031d008601080710196022c3f58005026b07345564021826a2d0403880af029a064c04181490fd6033c0e98537012a05ac4d0802103e504d60388135045e00a209ac07100620b2413c83471af501c603880a7829206240728083029a0432050c2c905d6052c0148d490e122f12038caad00e205e404385d70b12028427587b307d6058a050c07102f2176c2eb808b026a107c0504071894201c46a880b70c5501c60a1825d03aa06a43d9825f03b2022c12386550a3e0fa405b80710182029c6c88c990852369a053c1591352278c4478e4080e30044053808b0a6e04340388769012a15d413380d30051050e0eb84a0811b001404d808d09fe3f4209ac1c5028604d20b6c0cb015e05e404385d90bb6162c2c68059056e05ec23580b90f8e1e3c1f684350785019e5328a6b0ab6298a01ec10d019600f4033816d1b5a0a1c0b88d9882db0fac6d54067821a032c019803d00ce022c0b6818d000a075c09b825d1aed063627f81db01d22ab4725899e82db043406580af085205b407482d7155905b627f8005018f043406581d7026e02dc64a40679a9a0c1c6a9403d806610940574033821a352c01e80290196315c3c58d910066363c33b816c80672ff46c680cb00ce315c3c58d91048a1eb41c6837f0f6a2f546bd80c7091e00ca065c0e50311019e62b878b125a3642019c03309861844033403d9a96032c08680af007a12646c68dad1daa10540b883b7040236446c381ed031a0f7c53186ab0d3a0e842ad8a6a831b12046c383a9074e30dc6bd8fa10126323c0ab8f4b08d6162c18b808701820d2201ec10d0116352c0658a9b009a2044132818d077a124c01e8628831b26540268a9b088e022a086c0af01de0f9c01482970556212405783e700520b240188d7a81df02bc133810c815f03bc0c480e5031a02bc086c3e7005102be0a480830bb6175c0c480e5042e04346a88b73015e339411d81b704650636077818901ca0524041822d042600a408680d71c1e2dcc11a410d84e6362a07bd0990f6615d2077c0ef1b4636b409b8287021a369c04580f71a7a06341838d950a7e2ac20c6c0ef1b460a1c6d3808b031a111c33641a58182056207bcd5103b2001407b90991c0a19dc02181a11b4a03040e4418d81de368c5fe808b00522d04074804d012e0a4c6d28129034a03040e5811481df03bc0c68aac81ef42647628e0481df0fac2448d8b02d603bc609908c81df369c1498da501160a5407785490bae179404181590b1a304c5b78d7505b203da077c0ef011607646d3824f0106163460987b31aea19540ac8ce5037203da14ac0c104d5093e2ed81d901de093c7d180a485270fac6d384f51b150a4654d843515110a361358d8a85130b5c0264287826e3d5a13cc273058a362a13bcd910bd635ba139c2c905a62f6a042c27317aa02146bd427385d6052c5e941ad806e049205ac179035a078c05a84351b4e362c27a8da4808f0474023426d81aa05340c9808310923b1479340f79a3603da0a2c13901f605120f2d0cb0115011e02381e303ca1e52134c14d2191099e13882c917a9054e8418a9a8073088401c4017802e054a004c0170011098600b82bc84b7005c40d40ad802e02b2062c0170189049600b812480cb005c0324259802e1552000c31d0001095e27c800080ef01dc000425387b20002126c017136d092e1a180008493005c2034247802e0a1a121c63d000106b60d6800084830abc000423f802e417a11cc39f000108d600b8836843b08740004233802e1dda117c0170fdd089e00b8226845b005c3f44221802e201210dc0171025086600b8e8c840b005c1024217842e000210ac4ed0001084e00b83ee84232074000420f8efe0002106c0171b25043e00b810e8417005c2674209802e0fc2103c017059d080600b8c7c83fb005c61a4019803200020fcc985000107de405800083db2e6c00041eb802e1dba0f1c0170aed077e00b8566816b005c05a41d3802e2a820e8ccab0001073e00b9064837f41f400041a7a0b200020d2c0172085067e7f98000833b37bc000419b9d3600020ccc0171d1506567a880008327171400041899c3e00020c2c0170df9060622e800082fb116c00041799c3200020bac5bd000105862db8000829b17cc00041498b4e00020a2c01710f504e600b8a028253005c4fc4127802e21fa08ec01705cd045e00b8194822b005c508410d802e09e2082c01705d9040e00b896a81fb005c4b440f7802e25c2076c017143103a600b8a1481cf14b400040e58a620002067c01704e503062998000814716ec000409d8b7e) (q (ReplayFast.packedGroup 6 0x42c005800f002e006c10784c101ce04ec2eb84e903fa040200dc009025a008c005800f0116005c0c2824908da2e7c01484e50039003e0058d7d001e005c012808b01c600242198f7d001210cc4ca802b005a412c20986b31bf61af400484331fd6123400d8102805b302c07e402b934226740e6826b16fa06f42824025802e003c0058023011600140e6815d089612340128c0b0205009622381448047002c0fe81d6802f0604004400f8012060404580090016003c020801701c6266482582811b0a142c5ef890519d206140f38d54802f0024005800f0082005c14081b90a1633a448282490161005e6be80090866038c0158f7c801f002c6be80090866003c00b8f7d01c5003e045800b02920274072800f002f265404b8c0b1351003e0178009001635f421980e3209603ec05586830d75002e0be80098016005c004819301820714007838d0046029c045802101ee2e7c67080b708523102004c0170046003c00580af001203041c681c5011600846708429084a31043918ce680432e0c1864009815e029c0078179010e176c2c68009084a00840028025079a016477e85b102fe010a012c023014e002c048802d1aa500860578009084a10a40634009810e16340bc85db0bae029c0058021004a00b401881d703aa304c5338b6f026e307413b8db50012363a018c025000a018c6c740258046352a00bc0170219008e00580ce802f005c00580cf014e008c012826b005b0314045402581423542011c00f1b1a362c0a680830b16109c64684af02ee119a00bc4a9001f029c045800f021a003c00580cf002e354414680c4802f00a400782c9006235ec0c9800f0052212413c400f80160084067800f0326145406081c50116008c00b81b719aa031449e8f670da237ec5c082d9012d008e0a684890075003e014800b019e02bc00780c102f2021c7858399007a00cc2eb8589054e0e7421280571d3a00141f58163011603146a9816d1aad003e007808b001607140678021002e06dc6738cd5026e0a1c06281d71b79005e1198fe30229003e00581c5015e126445f842519c1002e02e8039001600b400780b9045a04440458b9f08da03043e6400f808e002c02e80a7002e014c0e9800f0196001426b815f03c5003e016803900a60864088800f004606640798177044e088c0e48025018200fa029c017008e00b4005803900ba029c0328b9f08da030402987cd05fe15b2032c3eb0195014e0028165011a078a00bc047005a05dc0058039014e017401082c320260ae415d85930b1a0a2c07885690106021c10e81110266176406080af043203840688b9f1d7a005c16b8d78808f00b40bb8209039e33cc08e87a11c5900b6005805d005a3bc40458005213201ec0f0862a805b00b405383ea805b002c02e8005014e0084029802d00ca4234023807a80cb019405c80a9005a0174053804300160f44033840f022d019e161814d0106163432a806708fa066a033c05d00dd0196016805d014e010c1619013001601940a680830b1a195415c81fb02de02f40338461033601be10f810880cf11f41344065805a0174053800500a6002c057807b1daa011e01080470136078404c402d80ba029c01c8043000a002c0108219045a036c3ce86550b1a020c0a680af092a01ec023808703ba03040b382250059011e75e80f8805b08b410c879d0caa16341458083046a24040e4400b8072029c02e800b043208b406b823f0f3a00b408c80430caa16341458083010e08d40608ebe808702ec002402d823200b201fc1790bb2119a016c00b043208b40ef82290456009406b879d047e029c0e9805d005a3c1404380470b1a1952016c039001608940fc802d010e145406b803f00de0084053805d000a01f4141402d8016089405381d3043208fc010822d03be08a4115802502ce035c3ce858d0caa03e4065802d02b1009609b814d043a11f4664400b80ce053424b803900ca0e341c380c1008601c406180df04623a6425b80d500160204012811900a500960408029007201740028021010a23ec6e883ad05ba0094354408580ba0014053802103f6032c0f185d103d606e46b2408184120bca012c2df004901c6066803f00df062c733406780720194060851500ba0014053802100e200e4032838708fe04842104065808601740f2404380ce021c2c480430e1203646ed81a10109010e053806702f2176c61781b3032600a405785d9008606c401c805d00de02140f881a10392038419a809500ca12641f581631b82020204ac1790bb630bc043858b0bb2051a042c193006602bc043858d02f2176c2eb80a700ba070c1f5821102c637042128081028238b2040c1931afa008405a811d1662195a033c043007203041c381c900ce175c2ed814d086e033401c80c10a2a017400280a70042399c03ec19f00e335f403e4067808600e406081c903420e1c03880850316019c2f185e70385019e01c838d008601c41c38085092e03040e481a10346065c01485af015a029c10180811d3212dc0618119012a02f411e80d305460b0c71686e708c620c41d68dd105ba1aac3288e9300ce3502069c05d000a029c08e80bb80a6078c0e6822080a7014c6ba4095891202b401080bb07a2053c1d68125023e04a2042c0830b1606bc01c80c10a2a017400280a7004201f6382808480e3) (ReplayFast.packedGroup 6 0x40718e6507ea005402580bf1246188a00ac01701c6025c03f81268003022c0008005023a00a441c4011800e06c40068011002a007c4cc40158116001c00685571ff207040018019002a025c4cf811305ae00742f7836d0e3a15ec13e82850dba25444b182f7139e04f41024015802e35f437d8007036200342e38f630cd6174c00a8260803f012c08a4011802e00440718e65002a049c07d80070362005400685c704c2208a00ac0070362012c0064011802e038c732800d0df6025c16b8003133e007447c89c2800f004400380030027022c28d800d133e056c0744011802e0044003808b002a052400f8de3048208e42eb80cf037e05d47ea902d002639ac3f8401f802a0524121808b001a266408a8e85088d005600b808b0df6004400685c7002a04e404b80e901da09fc72284bf003e19ba00ac0170df600440068015131a268c33689871c0211dc4e14015801a022c0aa80068023001c0128011002e009c166800d0b8e022c0148115002a03a403b82391afa008a00ac0170272005417b818103f20cf419a831f0faa0fd403f802a8023005c0128007004e00342e3808b11b20a0428d866b01d2069c6be80730251001e0088007004f025c012c2d70019001e00380110042090c2c48149001a267c04b8999003a3f8466e80be8043090c0a4800d133e044c00e81f5087100460458025005200941668007048616340a480110caa02240fd80050332027a008c021000e090c0a4817d019e001400b809f03aa004401383490355009601080070116090c0a4802519da06e401a8d1d03b635640e98030806b299c018c1591b7d009612181491de2001429187fa8043005c003814d02fa085418f81950a92090c0a480210316038c0e380308043005c09c831f0a92071c0c58126800f005c01a808b1afa00342e38021004a0b5c01b898d1332261c1958006806f003427e808a804b005c0458d7d001a171c04b8115004a25e2010c017011635f400685c70042025c01182391ff203a41f581d5039a00746984023841a01840364021802e008c04586fb1afa003401b89a311f206ec311899f0472008201bc2d700aa111c2a4848903a213ac2788481027e163c2c484c503220324232811d0ffe011414d4035811600344ca8289009a09fc02587af0372253c5468239125a180c1b64023802e00340118a73132a013417088a8804700bc045800d09fa008a018c08b001a22c40dd88b4805f00346058096801b26a46a28017005e35f4006808b154e06e43028fd6805f005c5448243029200340458aad154e0fd422c400d802e00bc0188557006a053412181950b1206c400c8d27001a0c7c7b186690d7222ec23c8078806b2a6c0248035005a02cc45d4035811600c40018037005a017c00a8a9b1ff2075401784350072098c002803480733fe40ea808b155a07340178e2f1a02278c778820b051e0ca201bc01700622a6c7fc800303aa00bc544808b086a04d46944031802e022c018808b12c206d48058a6b002e3d8c3358075001900ce0248aad03de2582018cd7d201601844b0402f802e06040be8068805b005c544402ba1a6049a014c24d05ae41da012c1290aa20452011c01701c6025c05981268013002402640218d9e025a00ec01d0885007e1fa86ee803b156c04581cd01da0b5c181400582560012009c1310009003e0b080048017028c0024003800a048c002800301463d2c002800b0006039409580e701460d04083400b800603941f380050016048c3e5400b800a000c07380a301ca04ac1a08c391c2e046c005805b01c6003c14c904b0435003e0278dc3053a3732001c005025e000a005c1730209000e0a48175029a000c007820103fa15ac444814902ea0534001800b001e07f410087a8801f000c0a481750bb6175c08781870306003c11681991d760954286400f829205d400185d7001e07dc005400f800a048c001814902ea176c2eb810f0236003c0ab809301ea143a007c14902ea176c00185d7046e30ac28784c1000a05240ba85db0006175c11b8c2b047610dc0c1810f025605340e4805103660e5c28687c51031000e00b80050256000c1cc814902ea053462b80050256000c1cb8013029205d42b7806b0bae07dc73480110691000e0a48175029a000c38887c5079e023c2864003829200140ba814d019e04ac00e8003011603fc00f843502ea022c06785d7006a008400a827503fe07a40078bf3174a31fc78880dc804300140ba85d704ae0afc3d28dcf1e223ef420b80dc803f00844ca4003819e0074123800301c6008421a8de7003e3002010c94f011609ec026401d803a00846b4826f179500861388297179d00765e68d6703fe35aa00dc17d0355005e002810b1abd003e0e2823300420a045d34009806e04a2002c00903020012005c5db0bae30ac05282511d02096a002c017000a002c045801b001e008c09d401b8012042c5398d7d132a10cc00d8a8c802f022c00b800500160f9c00e8009021600a401b8d7d001210cc28e8a4d00362974007802384be067200ec009021635f4219813b07ce00a401b8a5d0a3a293400dd04b20aa2362009ce790a19003e1298e59027500160048181003a003c00583e70052006c0028c130fd61ecc0a8808b002606b4103401d825a002200dc01b01160734531401b806e180c045400f8012))) (q (q (ReplayFast.packedGroup 4 0x7e00780488037004c08a800f8036022c00f800f1175006e00b80150116006c00780010016155c00284f30596107c0e6801907ce054c1488d24804310d4692400f80021454007401f801a022c00b80e301f6073444883130cc22ac46a284bf07ea1d1200dc01b00021454007808a8037004c5534015802a022c00680010a2a13cc01940158116003400e827f039a431c0008515002a437c25f80ec802b003400e827f039a431c0364013802e004c09c80150116146c0074015805a004e006808b07ea1402006c00d0115003e00e81cd001d004629b8000801f0b5c008400d8002003c00640119cde0db438e857b11e5003e4d480e70a2a025c4cf81bb134500364cc89a9001a005c4c680010016003c00e899f0496412c28a898708ee388c4d1400d9352268c00b898d0002261c1958515184a1b446fd8e6f012d001e0728000800b0304000c005001a025c16b80010022001c4ca8243004205240094007805e001600b80010022022c0068169000a0004008808b001a171c0ad804d048605241fa845901d1001600680010022022c2e3815b07ea10d420e812880033ddc00b80011afa1bec00381b1001a171c3768e3d1ec6025c05f86228003001c0e2800109ce001400d4001802e001c0e280770f66090c2c480cf0df606c400684e9063e) (ReplayFast.packedGroup 2 0x3a2008c0030002039c007c0091559000e00180108017005c53f40098026003c08a8017002a006c165800f0272022c2798001000a155c005841f039a006400483e70042013200dc01b01160054006800f003e005c00e8001001600140e6813909e6008c04483eb009e34aa011c017039a04e4093824d0761)) (q (ReplayFast.packedGroup 1 0x34001808b02b62a72001c0050003003400480030002039c00880e900162ab40c582e111610046001800101ce00240088a930006000407380091816) (ReplayFast.packedGroup 0 0x2001c007800901d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23720 : (runProg 6 (evenMask 217) (s23720,get4 s23720 0) p23720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h109 h117 h120 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23720 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4579 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u117 117),(R Z5613 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6874,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3321⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4990 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5782 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7217 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3614⟩,⟨⟨(R Z462 u12 12),(R Z5155 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u80 Z1640 80),Z6398,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2634 u59 59),Z7584,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3863⟩,⟨⟨(R u71 Z751 71),(R (R Z5366 u90 90) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1857,Z6744,Z1857,Z1857⟩,⟨(R u121 Z2949 121),(R Z7744 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4684 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R Z5652 u127 127),Z1112,Z1112⟩,⟨Z2188,Z6959,Z2188,Z2188⟩,Z3380⟩,⟨⟨(R u71 Z318 71),(R Z5020 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5858 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7268,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3670⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5196 u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1718,Z6490,Z1718,Z1718⟩,⟨Z2676,(R Z7614 u99 99),Z2676,Z2676⟩,Z3885⟩,⟨⟨(R u65 Z843 65),(R (R Z5411 u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u45 45),Z6797,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7762 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2253,Z7042,Z2253,Z2253⟩,Z3454⟩,⟨⟨(R u7 Z335 7),(R (R Z5069 u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1530 126),Z5986,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2535 121),Z7383,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3726⟩,⟨⟨(R u109 Z635 109),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1759 u102 102),(R Z6555 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2740,(R Z7651 u28 28),Z2740,Z2740⟩,Z4096⟩,⟨⟨Z909,(R (R Z5529 u56 56) u120 120),Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z6822 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3120,(R Z7798 u99 99),Z3120,Z3120⟩,Z4461⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4940 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5742 u102 102) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2325 109),(R Z7145 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3563⟩,⟨⟨Z387,(R (R (R Z5124 u56 56) u84 84) u120 120),Z387,Z387⟩,⟨Z1581,Z6190,Z1581,Z1581⟩,⟨Z2596,(R (R Z7524 u28 28) u99 99),Z2596,Z2596⟩,Z3795⟩,⟨⟨Z703,(R (R (R Z5311 u56 56) u120 120) u127 127),Z703,Z703⟩,⟨Z1826,Z6673,Z1826,Z1826⟩,⟨(R Z2848 u56 56),(R Z7716 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4162 u84 84)⟩,⟨⟨Z976,(R (R Z5584 u56 56) u120 120),Z976,Z976⟩,⟨(R Z2055 u56 56),(R Z6847 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3206 126),(R Z7830 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4527 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4587 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R (R Z5635 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2147,Z6883,Z2147,Z2147⟩,Z3331⟩,⟨⟨Z267,Z4996,Z267,Z267⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2401,(R Z7248 u28 28),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u80 Z1649 80),(R Z6411 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2660 u99 99),(R Z7589 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3873⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5375 u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1861,(R Z6754 u28 28),Z1861,Z1861⟩,⟨(R u121 Z2955 121),(R (R Z7749 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4699 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,Z5665,Z1116,Z1116⟩,⟨(R u43 Z2198 43),Z6974,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3386⟩,⟨⟨(R u71 Z322 71),(R (R Z5039 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u80 Z2489 80),Z7284,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3689⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1726,Z6514,Z1726,Z1726⟩,⟨Z2686,Z7628,Z2686,Z2686⟩,Z3966⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z6806,Z1928,Z1928⟩,⟨Z3071,(R Z7766 u28 28),Z3071,Z3071⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4732 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5712 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2268 u12 12),Z7090,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3495⟩,⟨⟨(R u7 Z341 7),(R (R Z5075 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1542 126),(R Z6002 u99 99),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),(R Z7494 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨Z646,(R Z5276 u127 127),Z646,Z646⟩,⟨(R Z1763 u102 102),Z6594,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2772,(R Z7689 u28 28),Z2772,Z2772⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5541 u102 102) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z6832 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7808,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4474⟩⟩,⟨⟨⟨Z164,(R Z4946 u90 90),Z164,Z164⟩,⟨Z1203,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1203,Z1203⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7155 u99 99),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3569⟩,⟨⟨(R u1 Z398 1),(R Z5131 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6350,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2607,(R Z7529 u28 28),Z2607,Z2607⟩,Z3824⟩,⟨⟨(R u7 Z722 7),(R Z5346 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,Z6698,Z1830,Z1830⟩,⟨(R (R Z2874 u117 117) u120 120),Z7725,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨Z983,Z5592,Z983,Z983⟩,⟨(R Z2078 u102 102),Z6852,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7845,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R (R Z4540 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4661 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1092,(R (R Z5640 u56 56) u120 120),Z1092,Z1092⟩,⟨Z2161,Z6897,Z2161,Z2161⟩,Z3351⟩,⟨⟨Z287,(R Z5006 u102 102),Z287,Z287⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5843 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2411,(R Z7252 u28 28),Z2411,Z2411⟩,Z3642⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5182 u84 84) u127 127),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1668 1),Z6434,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2664 u99 99),(R Z7593 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3877⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5381 u90 90) u127 127),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1865 u99 99),Z6759,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u121 Z2962 121),(R (R Z7753 u28 28) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4708 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,(R Z5689 u117 117),Z1123,Z1123⟩,⟨(R (R u43 Z2212 43) u59 59),Z6991,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,Z3413⟩,⟨⟨(R u71 Z327 71),(R (R Z5048 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1484,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1484,Z1484⟩,⟨Z2497,Z7308,Z2497,Z2497⟩,Z3696⟩,⟨⟨(R u76 Z592 76),(R Z5231 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1735,(R Z6533 u28 28),Z1735,Z1735⟩,⟨Z2700,Z7632,Z2700,Z2700⟩,Z4074⟩,⟨⟨Z864,Z5514,Z864,Z864⟩,⟨Z1937,(R Z6811 u99 99),Z1937,Z1937⟩,⟨(R (R Z3097 u28 28) u64 64),Z7772,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4917 u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5732 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2282,Z7102,Z2282,Z2282⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1557,Z6018,Z1557,Z1557⟩,⟨Z2567,(R Z7502 u28 28),Z2567,Z2567⟩,Z3775⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5299 u117 117),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1818,Z6622,Z1818,Z1818⟩,⟨(R u62 Z2789 62),(R Z7693 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5568 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),(R Z6839 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3191 62),(R Z7822 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4488⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4975 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1229 u84 84),(R Z5770 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2360 62),Z7165,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3575⟩,⟨⟨(R u65 Z427 65),(R (R Z5141 u84 84) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1606,(R Z6363 u28 28),Z1606,Z1606⟩,⟨Z2612,Z7561,Z2612,Z2612⟩,Z3837⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5351 u90 90) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1834,(R Z6724 u99 99),Z1834,Z1834⟩,⟨(R u57 Z2935 57),(R Z7735 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z1023,(R Z5598 u102 102),Z1023,Z1023⟩,⟨(R (R Z2082 u102 102) u120 120),Z6858,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R (R Z3234 u59 59) u64 64),(R Z4546 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2183,Z6920,Z2183,Z2183⟩,Z3359⟩,⟨⟨(R Z296 u102 102),Z5014,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z5850 u56 56) u120 120),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2459,(R Z7256 u28 28),Z2459,Z2459⟩,Z3654⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1695 65),(R Z6466 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,(R Z7598 u99 99),Z2669,Z2669⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1869 u99 99),(R Z6772 u99 99),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7758 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4720 u117 117) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z5696,Z1127,Z1127⟩,⟨(R u43 Z2245 43),(R Z6995 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R (R Z5054 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1496 u125 125),Z5899,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2507,Z7338,Z2507,Z2507⟩,Z3713⟩,⟨⟨(R Z621 u45 45),(R (R Z5255 u56 56) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1752,(R Z6546 u28 28),Z1752,Z1752⟩,⟨(R Z2716 u84 84),(R Z7643 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4080 u102 102)⟩,⟨⟨Z879,Z5519,Z879,Z879⟩,⟨(R u7 Z1981 7),Z6816,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3116,(R Z7781 u99 99),Z3116,Z3116⟩,Z4452⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5737 u102 102) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2286 76),Z7126,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3521⟩,⟨⟨(R u71 Z367 71),(R (R Z5114 u84 84) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u27 Z1564 27),Z6058,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2582,(R Z7515 u99 99),Z2582,Z2582⟩,Z3782⟩,⟨⟨(R u80 Z681 80),(R (R Z5304 u56 56) u120 120),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1822,(R Z6642 u99 99),Z1822,Z1822⟩,⟨Z2825,Z7703,Z2825,Z2825⟩,(R Z4140 u84 84)⟩,⟨⟨(R Z969 u91 91),(R (R Z5574 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2041,(R Z6843 u28 28),Z2041,Z2041⟩,⟨(R u126 Z3202 126),(R Z7826 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4984,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5776 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2367 62),Z7202,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3594⟩,⟨⟨Z446,(R Z5150 u84 84),Z446,Z446⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6382,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7576,Z2623,Z2623⟩,Z3859⟩,⟨⟨(R u71 Z745 71),(R Z5357 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1838,(R Z6738 u28 28),Z1838,Z1838⟩,⟨(R u57 Z2945 57),(R Z7740 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4228⟩,⟨⟨Z1044,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1044,Z1044⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6865 u99 99),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R (R Z3315 u120 120) u127 127),(R Z4575 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4580 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R (R Z5614 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6876,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3323⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4991 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2386 126),(R Z7220 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3615⟩,⟨⟨(R u76 Z470 76),(R (R Z5156 u84 84) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u80 Z1642 80),Z6402,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2635 u59 59),Z7586,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3864⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5367 u90 90) u102 102),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1858,Z6746,Z1858,Z1858⟩,⟨(R u121 Z2951 121),(R Z7745 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R Z5653 u102 102),Z1113,Z1113⟩,⟨(R u43 Z2191 43),(R Z6961 u28 28),(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3382⟩,⟨⟨(R u71 Z319 71),Z5036,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1447,(R (R Z5859 u117 117) u127 127),Z1447,Z1447⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7276 u99 99),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3672⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5197 u90 90) u102 102),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1720,(R Z6494 u28 28),Z1720,Z1720⟩,⟨Z2680,(R Z7615 u99 99),Z2680,Z2680⟩,Z3886⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u109 Z1908 109),(R Z6799 u99 99),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7763 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,Z7045,Z2254,Z2254⟩,Z3455⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1535 126),(R Z5990 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2541 121),Z7489,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨Z637,(R Z5266 u102 102),Z637,Z637⟩,⟨(R Z1760 u102 102),(R Z6562 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2741,Z7659,Z2741,Z2741⟩,Z4102⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5531 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6827,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3121,(R Z7799 u99 99),Z3121,Z3121⟩,Z4462⟩⟩,⟨⟨⟨Z141,(R (R Z4941 u90 90) u102 102),Z141,Z141⟩,⟨Z1182,(R (R (R Z5744 u56 56) u102 102) u120 120),Z1182,Z1182⟩,⟨(R u109 Z2336 109),Z7147,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3564⟩,⟨⟨(R u1 Z389 1),(R (R Z5126 u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1582,(R Z6194 u28 28),Z1582,Z1582⟩,⟨Z2598,(R Z7526 u28 28),Z2598,Z2598⟩,Z3803⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z6682,Z1827,Z1827⟩,⟨(R Z2850 u56 56),(R Z7717 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4172 u84 84)⟩,⟨⟨Z977,(R (R (R Z5585 u56 56) u120 120) u127 127),Z977,Z977⟩,⟨Z2061,Z6848,Z2061,Z2061⟩,⟨(R u126 Z3207 126),(R Z7831 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4528 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,Z5636,Z1083,Z1083⟩,⟨Z2151,Z6884,Z2151,Z2151⟩,Z3333⟩,⟨⟨Z268,(R (R Z4999 u56 56) u120 120),Z268,Z268⟩,⟨(R u121 Z1279 121),(R Z5839 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2406 43),(R Z7249 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3620⟩,⟨⟨(R u76 Z481 76),(R Z5176 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u80 Z1652 80),Z6418,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2661,(R (R Z7590 u28 28) u99 99),Z2661,Z2661⟩,Z3874⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5376 u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1862,Z6755,Z1862,Z1862⟩,⟨(R u121 Z2956 121),(R (R Z7750 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4268 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4700 u56 56) u120 120),Z35,Z35⟩,⟨Z1118,Z5667,Z1118,Z1118⟩,⟨(R u43 Z2204 43),Z6977,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3388⟩,⟨⟨(R u71 Z324 71),(R Z5041 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1471 u30 30),(R (R Z5866 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u80 Z2490 80),Z7287,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3690⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5206 u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1729,Z6518,Z1729,Z1729⟩,⟨(R Z2687 u56 56),Z7629,(R Z2687 u56 56),(R Z2687 u56 56)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5509,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1929,Z6807,Z1929,Z1929⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7767 u28 28),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4910 u84 84) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R Z5713 u102 102) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,Z7096,Z2279,Z2279⟩,Z3498⟩,⟨⟨(R u7 Z344 7),(R (R Z5081 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1546 126),Z6006,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z7497,Z2560,Z2560⟩,Z3762⟩,⟨⟨Z652,Z5292,Z652,Z652⟩,⟨(R Z1764 u102 102),(R Z6602 u99 99),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2777 62),(R (R Z7690 u28 28) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4114⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5547 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6834,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7810,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4476⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7156 u99 99),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3570⟩,⟨⟨(R u65 Z415 65),(R Z5132 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1603 u127 127),Z6354,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2608,(R Z7530 u28 28),Z2608,Z2608⟩,Z3830⟩,⟨⟨(R u7 Z723 7),(R Z5347 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z6702,Z1831,Z1831⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7728,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z986,(R Z5594 u117 117),Z986,Z986⟩,⟨(R (R Z2079 u102 102) u120 120),Z6854,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3231,Z7849,Z3231,Z3231⟩,(R (R (R Z4542 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4662 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z5642 u127 127),Z1095,Z1095⟩,⟨Z2162,Z6905,Z2162,Z2162⟩,Z3352⟩,⟨⟨Z290,(R (R Z5008 u102 102) u117 117),Z290,Z290⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5844 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2420 43),(R Z7253 u28 28),(R u43 Z2420 43),(R u43 Z2420 43)⟩,Z3645⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1672 1),Z6442,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2665 u99 99),(R Z7594 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3878⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5397 u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1866 u99 99),Z6760,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u121 Z2963 121),(R Z7754 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,(R (R Z5690 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2242,(R Z6992 u28 28),Z2242,Z2242⟩,Z3415⟩,⟨⟨(R u71 Z328 71),(R Z5050 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1487,(R (R Z5871 u117 117) u127 127),Z1487,Z1487⟩,⟨(R u80 Z2498 80),Z7309,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3707⟩,⟨⟨(R u76 Z596 76),Z5241,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1740,(R Z6534 u28 28),Z1740,Z1740⟩,⟨Z2706,(R Z7633 u28 28),Z2706,Z2706⟩,Z4075⟩,⟨⟨Z873,Z5515,Z873,Z873⟩,⟨Z1948,Z6812,Z1948,Z1948⟩,⟨Z3106,(R Z7778 u99 99),Z3106,Z3106⟩,Z4422⟩⟩,⟨⟨⟨Z88,(R (R (R Z4918 u56 56) u84 84) u120 120),Z88,Z88⟩,⟨(R u71 Z1163 71),(R Z5733 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2283 76),Z7105,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3506⟩,⟨⟨(R u71 Z364 71),(R Z5102 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1558 27),Z6022,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2570,Z7503,Z2570,Z2570⟩,Z3776⟩,⟨⟨(R Z677 u30 30),(R (R Z5300 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1819,Z6626,Z1819,Z1819⟩,⟨(R u62 Z2790 62),(R Z7694 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R Z5569 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6840 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7823 u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4494⟩⟩,⟨⟨⟨Z194,(R (R Z4976 u56 56) u120 120),Z194,Z194⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5771 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),Z7168,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3579⟩,⟨⟨(R u65 Z428 65),(R (R Z5142 u84 84) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6370,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7562,Z2613,Z2613⟩,Z3840⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5352 u90 90) u102 102),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1835,Z6731,Z1835,Z1835⟩,⟨(R u57 Z2942 57),(R Z7736 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4208⟩,⟨⟨Z1032,(R Z5601 u102 102),Z1032,Z1032⟩,⟨Z2083,Z6859,Z2083,Z2083⟩,(R u126 Z3302 126),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4670 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R (R Z5649 u117 117) u127 127),Z1103,Z1103⟩,⟨Z2185,Z6923,Z2185,Z2185⟩,Z3372⟩,⟨⟨(R u7 Z304 7),Z5015,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R Z2475 u64 64),(R Z7258 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3661⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1703 65),Z6470,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z7602,Z2670,Z2670⟩,Z3882⟩,⟨⟨(R u1 Z817 1),(R Z5406 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1870,Z6793,Z1870,Z1870⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7759 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4722 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z5697 u127 127),Z1128,Z1128⟩,⟨(R u43 Z2247 43),(R Z6996 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3445⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1497 u125 125),Z5962,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2509 57),(R (R Z7355 u28 28) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3715⟩,⟨⟨(R u109 Z629 109),(R Z5257 u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1753,(R Z6550 u28 28),Z1753,Z1753⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7647 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4083⟩,⟨⟨Z882,(R Z5521 u102 102),Z882,Z882⟩,⟨(R u7 Z1984 7),Z6817,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3117,Z7787,Z3117,Z3117⟩,(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5739 u102 102) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2287 76),(R (R Z7130 u28 28) u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3531⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5120 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u27 Z1566 27),(R Z6062 u28 28),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2584,Z7518,Z2584,Z2584⟩,Z3784⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1823,(R Z6646 u99 99),Z1823,Z1823⟩,⟨Z2836,Z7704,Z2836,Z2836⟩,(R (R Z4146 u84 84) u102 102)⟩,⟨⟨Z971,(R Z5576 u127 127),Z971,Z971⟩,⟨Z2045,(R Z6844 u28 28),Z2045,Z2045⟩,⟨(R u126 Z3203 126),(R Z7827 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4986,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5777,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),Z7203,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3595⟩,⟨⟨Z459,(R Z5151 u84 84),Z459,Z459⟩,⟨(R u80 Z1635 80),Z6386,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2625,(R Z7578 u28 28),Z2625,Z2625⟩,Z3860⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1843,Z6740,Z1843,Z1843⟩,⟨(R u57 Z2946 57),(R (R Z7741 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z1051,(R Z5606 u102 102),Z1051,Z1051⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6866 u99 99),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3317,(R Z4576 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4582,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5616 u127 127),Z1077,Z1077⟩,⟨Z2136,Z6878,Z2136,Z2136⟩,Z3326⟩,⟨⟨Z247,Z4992,Z247,Z247⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5785 u117 117) u127 127),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u126 Z2390 126),(R Z7238 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3616⟩,⟨⟨Z473,(R Z5172 u84 84),Z473,Z473⟩,⟨(R u80 Z1644 80),Z6406,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2637 u59 59),Z7587,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3866⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z5369 u90 90) u102 102) u117 117),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1859,Z6751,Z1859,Z1859⟩,⟨(R u121 Z2952 121),(R Z7746 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4696 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5656 u102 102),Z1114,Z1114⟩,⟨(R u43 Z2194 43),(R Z6972 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3384⟩,⟨⟨(R u71 Z320 71),Z5037,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,(R (R Z5860 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2485,(R Z7277 u99 99),Z2485,Z2485⟩,Z3675⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5201 u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1723,Z6502,Z1723,Z1723⟩,⟨Z2681,Z7623,Z2681,Z2681⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6802,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7764 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,Z7082,Z2256,Z2256⟩,Z3458⟩,⟨⟨(R u7 Z338 7),(R Z5071 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1536 126),(R Z5991 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2542 121),Z7490,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩,⟨⟨(R u109 Z641 109),(R Z5273 u117 117),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1761 u102 102),(R Z6566 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2744,Z7674,Z2744,Z2744⟩,(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5538 u102 102) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6829 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3123,(R Z7801 u99 99),Z3123,Z3123⟩,Z4464⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4942 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1187,(R (R (R (R Z5747 u56 56) u102 102) u117 117) u120 120),Z1187,Z1187⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7153 u99 99),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3566⟩,⟨⟨(R u1 Z392 1),(R (R Z5127 u84 84) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1600 u91 91),Z6226,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2602,(R Z7527 u28 28),Z2602,Z2602⟩,Z3806⟩,⟨⟨(R u7 Z719 7),(R (R Z5339 u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,Z6686,Z1828,Z1828⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7722,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z980,(R Z5586 u127 127),Z980,Z980⟩,⟨Z2074,(R Z6849 u99 99),Z2074,Z2074⟩,⟨(R u126 Z3208 126),(R Z7832 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4537 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z5637 u127 127),Z1088,Z1088⟩,⟨Z2157,(R Z6891 u28 28),Z2157,Z2157⟩,Z3339⟩,⟨⟨Z269,(R Z5002 u102 102),Z269,Z269⟩,⟨(R u121 Z1280 121),(R (R Z5840 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2407 43),(R (R Z7250 u28 28) u99 99),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3635⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1654,(R Z6422 u99 99),Z1654,Z1654⟩,⟨(R Z2662 u99 99),(R Z7591 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3875⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1863,(R Z6757 u99 99),Z1863,Z1863⟩,⟨(R u121 Z2957 121),(R (R Z7751 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4271 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4704,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R (R Z5669 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u43 Z2207 43),(R Z6982 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3390⟩,⟨⟨(R u71 Z325 71),(R Z5043 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u80 Z2493 80),Z7288,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3691⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5207 u90 90) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1732,Z6522,Z1732,Z1732⟩,⟨Z2694,Z7630,Z2694,Z2694⟩,(R Z4052 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5510 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z6808 u28 28),Z1931,Z1931⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7768 u28 28),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4911 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,(R Z7097 u28 28),Z2280,Z2280⟩,Z3500⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,Z6010,Z1553,Z1553⟩,⟨Z2563,Z7499,Z2563,Z2563⟩,Z3763⟩,⟨⟨Z657,(R Z5294 u117 117),Z657,Z657⟩,⟨(R u43 Z1773 43),Z6610,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u62 Z2780 62),(R Z7691 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u27 Z926 27),(R (R Z5548 u56 56) u120 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u71 Z2012 71),Z6835,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3181 62),Z7812,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4486⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4951 u90 90) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1210,Z5768,Z1210,Z1210⟩,⟨(R (R u109 Z2347 109) u125 125),Z7163,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3572⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6358,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2610,Z7537,Z2610,Z2610⟩,Z3833⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1832,Z6710,Z1832,Z1832⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7733 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4182 u84 84)⟩,⟨⟨Z989,(R (R Z5595 u56 56) u120 120),Z989,Z989⟩,⟨(R (R Z2080 u102 102) u120 120),Z6855,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7851,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩,(R (R (R Z4543 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4663 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1097 u30 30),(R (R Z5644 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2173,(R Z6907 u28 28),Z2173,Z2173⟩,Z3353⟩,⟨⟨Z294,(R (R (R Z5009 u56 56) u102 102) u120 120),Z294,Z294⟩,⟨(R u27 Z1353 27),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7254 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3649⟩,⟨⟨(R u76 Z574 76),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1692 65),Z6446,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z7595 u28 28),Z2666,Z2666⟩,Z3879⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1867 u99 99),Z6761,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7755 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,Z5693,Z1125,Z1125⟩,⟨(R u43 Z2243 43),(R Z6993 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3417⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1490,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1490,Z1490⟩,⟨(R u80 Z2499 80),(R Z7322 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3708⟩,⟨⟨Z599,(R Z5243 u117 117),Z599,Z599⟩,⟨Z1741,(R Z6538 u28 28),Z1741,Z1741⟩,⟨(R (R Z2714 u84 84) u120 120),Z7634,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4076⟩,⟨⟨Z875,Z5516,Z875,Z875⟩,⟨Z1950,Z6814,Z1950,Z1950⟩,⟨Z3114,(R Z7779 u99 99),Z3114,Z3114⟩,Z4442⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4920 u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5734 u102 102) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2284 76),(R Z7121 u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3512⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5111 u84 84) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u27 Z1559 27),Z6026,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2576,(R Z7512 u28 28),Z2576,Z2576⟩,Z3778⟩,⟨⟨(R u80 Z679 80),Z5301,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1820,(R Z6634 u99 99),Z1820,Z1820⟩,⟨(R u62 Z2792 62),(R Z7695 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5571 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2023 71),(R (R Z6841 u28 28) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z7824 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5774,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),Z7170,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3589⟩,⟨⟨Z436,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z436,Z436⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6374 u99 99),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z7568 u28 28),Z2619,Z2619⟩,Z3854⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5353 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1836,Z6735,Z1836,Z1836⟩,⟨(R u57 Z2943 57),(R Z7737 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4212 u102 102)⟩,⟨⟨Z1038,(R Z5602 u102 102),Z1038,Z1038⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6861,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 Z3303 126),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4680 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5650 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2186,Z6926,Z2186,Z2186⟩,Z3373⟩,⟨⟨(R u7 Z316 7),(R Z5017 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z5854 u56 56) u120 120),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7261,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3663⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5192 u84 84) u127 127),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1704 65),Z6482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z7603,Z2674,Z2674⟩,Z3883⟩,⟨⟨(R u1 Z823 1),(R (R Z5407 u90 90) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7760 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4723 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5699 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u43 Z2248 43),(R Z6997 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3446⟩,⟨⟨(R u71 Z333 71),(R Z5060 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1498 u125 125),Z5974,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2512 57),(R Z7357 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩,⟨⟨Z631,(R Z5262 u102 102),Z631,Z631⟩,⟨Z1754,(R Z6551 u28 28),Z1754,Z1754⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7648 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4084⟩,⟨⟨Z887,Z5525,Z887,Z887⟩,⟨(R u7 Z1986 7),(R Z6819 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3118,Z7791,Z3118,Z3118⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4934 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5740 u56 56) u102 102) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2288 76),(R Z7132 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5121 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1569,(R Z6130 u28 28),Z1569,Z1569⟩,⟨Z2585,Z7520,Z2585,Z2585⟩,Z3787⟩,⟨⟨(R u80 Z692 80),(R Z5308 u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1824,(R Z6650 u99 99),Z1824,Z1824⟩,⟨Z2839,(R Z7714 u99 99),Z2839,Z2839⟩,(R (R Z4148 u84 84) u102 102)⟩,⟨⟨Z973,(R Z5580 u127 127),Z973,Z973⟩,⟨Z2052,(R Z6845 u28 28),Z2052,Z2052⟩,⟨(R u126 Z3204 126),(R Z7828 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4515 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5778 u127 127),Z1235,Z1235⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7205 u28 28),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3596⟩,⟨⟨Z460,(R (R Z5153 u84 84) u117 117),Z460,Z460⟩,⟨Z1637,Z6390,Z1637,Z1637⟩,⟨Z2629,Z7579,Z2629,Z2629⟩,Z3861⟩,⟨⟨(R u71 Z748 71),(R (R Z5362 u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1855,(R Z6741 u99 99),Z1855,Z1855⟩,⟨(R u57 Z2947 57),(R Z7742 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z1054,(R (R Z5607 u102 102) u127 127),Z1054,Z1054⟩,⟨(R u121 Z2117 121),(R Z6867 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318,(R (R Z4577 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4586 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R Z5634 u117 117),Z1079,Z1079⟩,⟨Z2141,Z6879,Z2141,Z2141⟩,Z3327⟩,⟨⟨Z265,Z4995,Z265,Z265⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5786 u56 56) u120 120),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u126 Z2393 126),Z7247,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3617⟩,⟨⟨(R u76 Z477 76),(R (R Z5174 u84 84) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u80 Z1646 80),(R Z6410 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2646,(R Z7588 u28 28),Z2646,Z2646⟩,Z3868⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1860,Z6753,Z1860,Z1860⟩,⟨(R u121 Z2953 121),(R (R Z7748 u28 28) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4698 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R (R (R Z5660 u56 56) u102 102) u120 120),Z1115,Z1115⟩,⟨(R u43 Z2196 43),Z6973,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3385⟩,⟨⟨(R u71 Z321 71),(R Z5038 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u80 Z2487 80),Z7283,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3677⟩,⟨⟨(R u76 Z586 76),(R (R Z5204 u90 90) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1724,(R Z6506 u99 99),Z1724,Z1724⟩,⟨Z2682,Z7627,Z2682,Z2682⟩,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6804,Z1925,Z1925⟩,⟨(R u121 Z3046 121),(R Z7765 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4730 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5710 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,(R Z7088 u99 99),Z2259,Z2259⟩,Z3493⟩,⟨⟨(R u7 Z340 7),(R (R Z5072 u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1541 126),Z5998,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R Z7491 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨(R u109 Z644 109),(R (R Z5274 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1762,(R Z6574 u99 99),Z1762,Z1762⟩,⟨Z2745,(R Z7688 u28 28),Z2745,Z2745⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5539 u56 56) u102 102) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),Z6830,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7802 u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4945 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1193,(R (R Z5748 u102 102) u117 117),Z1193,Z1193⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7154 u99 99),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3568⟩,⟨⟨(R u1 Z396 1),(R Z5128 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6254 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2605,(R Z7528 u28 28),Z2605,Z2605⟩,Z3823⟩,⟨⟨(R u7 Z720 7),(R (R Z5341 u90 90) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,Z6694,Z1829,Z1829⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7723,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨Z982,Z5591,Z982,Z982⟩,⟨(R (R Z2077 u102 102) u120 120),Z6850,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u126 Z3209 126),Z7844,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4539 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4660 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1089,(R Z5639 u117 117),Z1089,Z1089⟩,⟨Z2159,(R Z6894 u99 99),Z2159,Z2159⟩,Z3341⟩,⟨⟨Z270,(R Z5005 u102 102),Z270,Z270⟩,⟨(R (R Z1310 u28 28) u30 30),Z5841,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2408 43),(R Z7251 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3641⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R Z5181 u84 84),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u99 99),(R Z7592 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3876⟩,⟨⟨(R u80 Z800 80),(R Z5380 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1864,Z6758,Z1864,Z1864⟩,⟨(R u121 Z2961 121),(R (R Z7752 u28 28) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4272 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4706 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,Z5687,Z1121,Z1121⟩,⟨(R (R u43 Z2210 43) u59 59),Z6983,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,Z3412⟩,⟨⟨(R u71 Z326 71),(R (R Z5044 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1476,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1476,Z1476⟩,⟨(R u80 Z2495 80),Z7289,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3694⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5225,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1734,Z6526,Z1734,Z1734⟩,⟨Z2695,Z7631,Z2695,Z2695⟩,(R Z4060 u90 90)⟩,⟨⟨Z859,Z5511,Z859,Z859⟩,⟨Z1935,Z6809,Z1935,Z1935⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7769 u99 99),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4914 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R Z5715 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2281 76),(R Z7100 u99 99),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3501⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5086 u84 84) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u27 Z1554 27),Z6014,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2566,Z7500,Z2566,Z2566⟩,Z3764⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5295 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1788,Z6614,Z1788,Z1788⟩,⟨(R u62 Z2781 62),(R Z7692 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4119 u127 127)⟩,⟨⟨Z940,(R Z5550 u127 127),Z940,Z940⟩,⟨(R u71 Z2013 71),Z6837,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z3182 62),Z7813,(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4487⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4966,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1222,Z5769,Z1222,Z1222⟩,⟨Z2348,Z7164,Z2348,Z2348⟩,Z3574⟩,⟨⟨(R u65 Z424 65),(R (R Z5138 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6362 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2611,Z7557,Z2611,Z2611⟩,Z3835⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5350 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1833,Z6722,Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7734 u28 28) u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4184 u84 84)⟩,⟨⟨(R Z992 u28 28),(R Z5597 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2081 u120 120),(R Z6856 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3233 u59 59) u64 64),Z7852,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩,(R (R (R Z4544 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4664 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1101 u30 30),(R Z5646 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2177,Z6918,Z2177,Z2177⟩,Z3357⟩,⟨⟨(R Z295 u102 102),(R (R Z5011 u102 102) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u27 Z1358 27),(R (R Z5849 u117 117) u127 127),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2454,(R Z7255 u28 28),Z2454,Z2454⟩,Z3651⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1694 65),Z6462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z7596 u28 28),Z2668,Z2668⟩,Z3880⟩,⟨⟨Z811,(R Z5401 u90 90),Z811,Z811⟩,⟨(R Z1868 u99 99),Z6770,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2965,(R Z7756 u28 28),Z2965,Z2965⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4716 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,(R (R Z5695 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u43 Z2244 43),(R (R Z6994 u28 28) u99 99),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3441⟩,⟨⟨(R u71 Z330 71),(R (R Z5053 u117 117) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1495 u125 125),Z5875,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2501,Z7329,Z2501,Z2501⟩,Z3710⟩,⟨⟨Z620,(R (R Z5244 u56 56) u120 120),Z620,Z620⟩,⟨Z1746,(R (R Z6542 u28 28) u99 99),Z1746,Z1746⟩,⟨(R (R Z2715 u84 84) u120 120),Z7641,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4079 u102 102)⟩,⟨⟨Z877,(R (R Z5518 u56 56) u120 120),Z877,Z877⟩,⟨Z1977,Z6815,Z1977,Z1977⟩,⟨Z3115,(R Z7780 u99 99),Z3115,Z3115⟩,Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4925,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2285,Z7124,Z2285,Z2285⟩,Z3519⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u27 Z1560 27),Z6046,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2581,Z7513,Z2581,Z2581⟩,Z3780⟩,⟨⟨(R u80 Z680 80),(R Z5302 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1821,(R Z6638 u99 99),Z1821,Z1821⟩,⟨(R u126 Z2816 126),(R Z7696 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4136 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5573 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2030,(R Z6842 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3201 126),(R Z7825 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4980 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1232 u120 120),(R Z5775 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2365 62),(R Z7178 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3591⟩,⟨⟨Z440,(R (R Z5146 u84 84) u102 102),Z440,Z440⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6378,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2620,Z7575,Z2620,Z2620⟩,Z3858⟩,⟨⟨(R u71 Z742 71),(R Z5356 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,Z6737,Z1837,Z1837⟩,⟨(R u57 Z2944 57),(R Z7738 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4216⟩,⟨⟨Z1041,(R (R Z5604 u102 102) u117 117),Z1041,Z1041⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6864 u99 99),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R u126 Z3306 126),Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4683 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1109,Z1109⟩,⟨Z2187,Z6950,Z2187,Z2187⟩,Z3375⟩,⟨⟨(R u7 Z317 7),(R (R Z5018 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u76 Z1439 76),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7262,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3665⟩,⟨⟨(R u76 Z582 76),(R Z5195 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1712,Z6486,Z1712,Z1712⟩,⟨Z2675,Z7604,Z2675,Z2675⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1893 u45 45),(R Z6796 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7761 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4724 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5701 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2250 43),(R Z7000 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3452⟩,⟨⟨Z334,(R Z5066 u84 84),Z334,Z334⟩,⟨(R Z1499 u125 125),Z5978,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2518 57),Z7365,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩,⟨⟨(R u109 Z632 109),(R (R Z5264 u102 102) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1758,(R Z6554 u28 28),Z1758,Z1758⟩,⟨Z2735,(R Z7649 u28 28),Z2735,Z2735⟩,Z4095⟩,⟨⟨Z897,Z5527,Z897,Z897⟩,⟨(R u7 Z1987 7),Z6820,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3119,Z7796,Z3119,Z3119⟩,(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4939 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5741 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2289 u107 107),(R Z7133 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3550⟩,⟨⟨(R u71 Z370 71),(R (R Z5123 u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u27 Z1572 27),Z6178,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2586,(R Z7522 u28 28),Z2586,Z2586⟩,Z3789⟩,⟨⟨(R u80 Z693 80),(R (R Z5310 u56 56) u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1825,Z6666,Z1825,Z1825⟩,⟨Z2840,(R Z7715 u99 99),Z2840,Z2840⟩,(R Z4150 u84 84)⟩,⟨⟨Z974,(R (R Z5583 u117 117) u127 127),Z974,Z974⟩,⟨(R Z2053 u56 56),(R Z6846 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3205 126),(R Z7829 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4516 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4988 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5780 u56 56) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7216,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3613⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u80 Z1638 80),Z6394,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2632,(R Z7581 u99 99),Z2632,Z2632⟩,Z3862⟩,⟨⟨(R u71 Z749 71),(R (R Z5363 u90 90) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1856,Z6743,Z1856,Z1856⟩,⟨(R (R u57 Z2948 57) u59 59),(R Z7743 u28 28),(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R Z1072 u117 117),Z5610,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),(R Z6868 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319,(R (R Z4578 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23720 ok23720)
