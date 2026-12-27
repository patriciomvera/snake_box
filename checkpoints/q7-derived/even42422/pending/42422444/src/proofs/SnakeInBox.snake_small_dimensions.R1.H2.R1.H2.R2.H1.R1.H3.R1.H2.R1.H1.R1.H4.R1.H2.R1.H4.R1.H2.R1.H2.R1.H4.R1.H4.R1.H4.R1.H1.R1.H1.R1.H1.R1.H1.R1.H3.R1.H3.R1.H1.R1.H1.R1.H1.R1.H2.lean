import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36894 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060024331) (lf 7010438369321756573716) (lf 90117)) (node (lf 56628540153895) (lf 15033172008) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 1144039658134208564) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 1103500666028621846) (lf 2023669) (lf 2023669))) (node (node (lf 614411) (lf 100059182333963) (lf 747680004737122326) (lf 614411)) (node (lf 12819226795) (lf 13422608456) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 9150539925943575281722) (lf 48933972369429) (lf 48933972369429)) (node (lf 16779215036) (lf 134701583302698) (lf 16779215036) (lf 16779215036))) (node (node (lf 46732801122323) (lf 954868683179196480) (lf 8191237162221244547104) (lf 46732801122323)) (node (lf 34638576050203) (lf 1008911876090232872) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 1053958868151615572) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457321) (lf 765688905285599240) (lf 3457321) (lf 3457321))) (node (node (lf 12819112095) (lf 94564845453336) (lf 999907975236206640) (lf 12819112095)) (node (lf 106115691421881) (lf 8412697176895033917484) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 138002265882632) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 104465953177608) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204359) (lf 109960223064088) (lf 7010501419716539875348) (lf 1204359)) (node (lf 1333088032240467976) (lf 128654404042796) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291233317385788735498) (lf 8265006136212335362102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 1130522264061280282) (lf 2007157) (lf 2007157))) (node (node (lf 647215) (lf 837764092583575563) (lf 891795194960723990) (lf 647215)) (node (lf 3557187619) (lf 139652607492186) (lf 3557187619) (lf 3557187619)) (node (lf 1098997070630109332) (lf 7822320312737077985344) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3318163) (lf 134703730999344) (lf 3318163) (lf 3318163))) (node (node (lf 3691175955) (lf 1026937269984591883) (lf 855785095276511268) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 1117012562409111592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 9150612004428334268512) (lf 6510321755) (lf 6510321755)) (node (lf 3391797) (lf 720658405899026440) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454623) (lf 1116992771199516696) (lf 972886383511928902) (lf 123708011454623)) (node (lf 13624713411) (lf 954863182198259764) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 134699570036748) (lf 15369543845) (lf 15369543845)) (node (lf 3424613) (lf 999907975236206600) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630618117) (lf 425995) (lf 855785094202769428) (lf 4630618117)) (node (lf 8633913991695816810634) (lf 105565330604086) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 9371900852629469298742) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 137999715532836) (lf 974951) (lf 974951))) (node (node (lf 7600842271574581133446) (lf 125353386082356) (lf 882806692369694746) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 94561490010152) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 1026926275002662976) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 138003608961118) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 1144039658134208523) (lf 891803990382477350) (lf 48929945329673)) (node (lf 69823216705591) (lf 1008900880973856812) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479630) (lf 138001863581764) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309887) (lf 738678302235164680) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 1026930672914726936) (lf 999907975236288582) (lf 11208532131)) (node (lf 14295802051) (lf 1026926274868150324) (lf 14295802051) (lf 14295802051)) (node (lf 13355992207901063921738) (lf 1130496974890811412) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3482023) (lf 7453151215494289850380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 15033171979) (lf 8191327227616722354196) (lf 1368199)) (node (lf 95119232770189) (lf 128655343566906) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 9371999931821271629878) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1121531563521802424) (lf 134701314867238) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812111379) (lf 100064887095350) (lf 747685504442744864) (lf 1812111379)) (node (lf 135801968320663) (lf 139646432870440) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 1144024264971436104) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195163) (lf 972886379418288198) (lf 3195163) (lf 3195163))) (node (node (lf 981886983952621706) (lf 16643981336) (lf 8191246172719034187814) (lf 981886983952621706)) (node (lf 105015911309471) (lf 9371783753541599313964) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738332016672) (lf 90168208162824) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490121) (lf 90165322481672) (lf 3490121) (lf 3490121))) (node (node (lf 55528894308389) (lf 1144037459110920216) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630151028807) (lf 1117009263874179124) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925295) (lf 1130491477466808342) (lf 1925295) (lf 1925295)) (node (lf 3219847) (lf 828753600296828940) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 136348502523915) (lf 7969669061156398088212) (lf 155659)) (node (lf 88859811120685952419553286) (lf 16643981352) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 1144042956669141044) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 1130491477735243802) (lf 2007219) (lf 2007219))) (node (node (lf 1663115) (lf 116557292929064) (lf 765694403246637078) (lf 1663115)) (node (lf 1564847) (lf 119860995244116) (lf 1564847) (lf 1564847)) (node (lf 48933972254741) (lf 8634058113476532584506) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902398014) (lf 1130511270018580522) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10182981044251920580612) (lf 1053947874981527616) (lf 909815091028377632) (lf 10182981044251920580612)) (node (lf 11585104751532957843482) (lf 1117002666804314152) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 50033349713947) (lf 9372062998708729348180) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 720657306387382280) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 102258474123288) (lf 891817192172601406) (lf 14966579355)) (node (lf 106115624304824) (lf 9371927868729675431980) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 118755510910984) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 12348686344) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 123154362794008) (lf 8191093040436098662420) (lf 1335435)) (node (lf 58827831877675) (lf 12482723892) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772246211) (lf 8043681236124437119030) (lf 15772246211) (lf 15772246211)) (node (lf 958517) (lf 1130496975696117792) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 1053936877918584843) (lf 8191327228716233981974) (lf 1302673)) (node (lf 12282388643) (lf 136354475212896) (lf 12282388643) (lf 12282388643)) (node (lf 6376071191) (lf 9371846814931498893376) (lf 6376071191) (lf 6376071191)) (node (lf 3383707) (lf 134704670638128) (lf 3383707) (lf 3383707))) (node (node (lf 86871553228934) (lf 1144030862645379156) (lf 999900283352629284) (lf 86871553228934)) (node (lf 12685107373) (lf 1117015860944044072) (lf 12685107373) (lf 12685107373)) (node (lf 6510338139) (lf 1144037459110969440) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 101165136265224) (lf 3522869) (lf 3522869))) (node (node (lf 123158188531870) (lf 981886979388424216) (lf 118759604551760) (lf 123158188531870)) (node (lf 14161600707) (lf 100062403674164) (lf 14161600707) (lf 14161600707)) (node (lf 1612353544697692198) (lf 137998105182220) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3359079) (lf 999917870841004040) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 12483354682) (lf 972878684514615316) (lf 10000375941)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 9371927874227233570870) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 1130507971080994852) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 136348502523956) (lf 999900282681540634) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1026915279751708712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967257) (lf 8412670170690432434248) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 1103500668712976446) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 11543085080) (lf 891813892429758502) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 1116987273641361452) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621381278) (lf 81371712356360) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506497) (lf 882793492458504200) (lf 3506497) (lf 3506497))) (node (node (lf 11476983971) (lf 981901273039798296) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 954873077803057204) (lf 15369576645) (lf 15369576645)) (node (lf 13355992207350703931434) (lf 1103486372243030036) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3473779) (lf 6051207673089068548108) (lf 3473779) (lf 3473779)))) (node (node (node (lf 22541666230281) (lf 835595) (lf 6051252714582900473878) (lf 22541666230281)) (node (lf 95119165653132) (lf 116561118134336) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 8265006138411358617658) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 1103486373450989606) (lf 1007707) (lf 1007707))) (node (node (lf 5570256915) (lf 900822189115768890) (lf 101165807566880) (lf 5570256915)) (node (lf 9076626847213796245654) (lf 1026920777309929512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930389) (lf 8412697198885266473044) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 1103500669518282826) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 100059182333976) (lf 972870983906361386) (lf 2214846491)) (node (lf 140200551833759) (lf 864785693300752428) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958062240) (lf 138000118136840) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342667) (lf 91262686642184) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 128649974824984) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 119853613269044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139653681889454) (lf 1130496975025029142) (lf 139653681889454) (lf 139653681889454)) (node (lf 3441021) (lf 7969759128750899150860) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 1138712) (lf 828750302298767380) (lf 548899)) (node (lf 100066766635142) (lf 102266124582956) (lf 100066766635142) (lf 100066766635142)) (node (lf 13490512069) (lf 8043618185729653817398) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 137999044444186) (lf 2023603) (lf 2023603))) (node (node (lf 9731940485) (lf 123154362794024) (lf 999881586956959766) (lf 9731940485)) (node (lf 91880723694654925561987088) (lf 128657088397396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 8634085135074296856634) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1148555360443547838) (lf 138000118448170) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 116558232961156) (lf 981894678989979720) (lf 7305658340891777351716) (lf 116558232961156)) (node (lf 103916399648923) (lf 1026937269984591912) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825607806998102042) (lf 9371954915616207143002) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440941) (lf 101165002031112) (lf 3440941) (lf 3440941))) (node (node (lf 8191210140627843104918) (lf 6845530136) (lf 999903583229689918) (lf 8191210140627843104918)) (node (lf 106115490054304) (lf 9150593961442522431532) (lf 106115490054304) (lf 106115490054304)) (node (lf 13134604257418382426180) (lf 666609718516678668) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3318163) (lf 104458973855752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 136348502523928) (lf 747678907372978196) (lf 1597603)) (node (lf 96218878664867) (lf 14630469684) (lf 96218878664867) (lf 96218878664867)) (node (lf 13624713357) (lf 8633977046484216512566) (lf 13624713357) (lf 13624713357)) (node (lf 2023543) (lf 1130514567882424352) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 105562176487476) (lf 7453223280784909303834) (lf 1433739)) (node (lf 837769598262853778) (lf 136354743648356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6375923735) (lf 954868680964603968) (lf 6375923735) (lf 6375923735)) (node (lf 3260681) (lf 138001461477438) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768341) (lf 1144034161180262490) (lf 891802891542118436) (lf 18143619768341)) (node (lf 35738356244535) (lf 128649974825000) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701903) (lf 1144039658134224996) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 82468740972552) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 954868679756480536) (lf 7969885257028256448574) (lf 1335331)) (node (lf 1613893) (lf 900822184887795764) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 1130485979774369812) (lf 2040037) (lf 2040037)) (node (lf 3359083) (lf 6051198665889813790732) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 13422878792) (lf 7305793440084505690132) (lf 13221666949)) (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 9150593966940080570422) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 1130514568150859812) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957257) (lf 837769595309211702) (lf 828752502127362080) (lf 5435957257)) (node (lf 105015777091735) (lf 1144008871808172072) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901657) (lf 9371900862525073948744) (lf 8120901657) (lf 8120901657)) (node (lf 3227925) (lf 1130512371275055172) (lf 3227925) (lf 3227925))) (node (node (lf 10404224882845061103626) (lf 12885426200) (lf 999900283486847014) (lf 10404224882845061103626)) (node (lf 106115691405487) (lf 8043600165833586163756) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690051153) (lf 134700240912392) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195205) (lf 972865486348091400) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 1117009263874179096) (lf 15235113123) (lf 15235113123)) (node (lf 14295801989) (lf 109958008471604) (lf 14295801989) (lf 14295801989)) (node (lf 129207851638955) (lf 81371712847892) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375481) (lf 6272586616372495335436) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760533807327459983364) (lf 16643981319) (lf 8191075027137100775446) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 12885737536) (lf 1433647) (lf 1433647)) (node (lf 679955) (lf 7822320309438543102010) (lf 679955) (lf 679955)) (node (lf 2056411) (lf 1103492970520854566) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 981886982677020730) (lf 891813892027105312) (lf 14161191059)) (node (lf 12886417590) (lf 1144014369366392872) (lf 12886417590) (lf 12886417590)) (node (lf 123159866671304) (lf 1008922871609426004) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195173) (lf 134705073340496) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 125351036780568) (lf 104465953177648) (lf 2080595991)) (node (lf 9371810785588751483038) (lf 900814490319781932) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859683) (lf 16845832200) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 91264834125832) (lf 3342673) (lf 3342673))) (node (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263121064070) (lf 1026943867054456884) (lf 113263121064070) (lf 113263121064070)) (node (lf 974899) (lf 138001058545686) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 8191210129628363997196) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 100064618266648) (lf 8191075026037589147668) (lf 1204357)) (node (lf 22542605918217) (lf 119858310889516) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9150422830154240180278) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1130512368456482842) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 136348770959400) (lf 999900282413105174) (lf 253969)) (node (lf 11215908654132547092496) (lf 125358956118106) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307530389) (lf 1116994970223165498) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227907) (lf 134702925594672) (lf 3227907) (lf 3227907))) (node (node (lf 1677910035) (lf 1117002667811340360) (lf 101166076002340) (lf 1677910035)) (node (lf 105015911211163) (lf 1144030862041055272) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868874) (lf 9150639022727563657306) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244337) (lf 909808493555515400) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293649) (lf 864791188308672536) (lf 972885284000301124) (lf 53330676293649)) (node (lf 5570601027) (lf 9371972904725949218860) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076771388835266596) (lf 1103472078054785036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 107757508788232) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 11543085063) (lf 101165002260500) (lf 2483101701)) (node (lf 129205167055019) (lf 15704342580) (lf 129205167055019) (lf 129205167055019)) (node (lf 13557596300) (lf 8412670160794827784246) (lf 13557596300) (lf 13557596300)) (node (lf 8121147447) (lf 1130494776941264932) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 116553870114827) (lf 765696602269892634) (lf 1695879)) (node (lf 11363716796102272647188) (lf 17046683750) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104419557378146326) (lf 8412724209487914467392) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3195149) (lf 16443179088) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233367) (lf 1053965467167572064) (lf 999889283538616356) (lf 48930482233367)) (node (lf 35738356211743) (lf 837764092583641132) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195679) (lf 137999045009434) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473723) (lf 101165404733448) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 1116998268757737496) (lf 972885277557784644) (lf 2886000675)) (node (lf 11953868501719538221060) (lf 1053944574500094004) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16644866248) (lf 738671711003901972) (lf 16644866248) (lf 16644866248)) (node (lf 3539307) (lf 828743704692031500) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 14228217940) (lf 7969885233938512265236) (lf 188423)) (node (lf 11068262641749675245580) (lf 116560715481146) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750363153) (lf 9371972910223507357750) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130777) (lf 1103503965503078436) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805715085) (lf 981884783385329718) (lf 8191093047033168429088) (lf 10805715085)) (node (lf 100617327796375) (lf 123151745187880) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 9371954905720602493000) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 1130514570432561222) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 15033171992) (lf 7969876236634862157862) (lf 120409073901723)) (node (lf 140200686117047) (lf 9150404810258172526636) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332689952801) (lf 137999044263944) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 90163174998024) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275619) (lf 1144034160575987736) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1008922871206674484) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 1103500665894404116) (lf 7315693613) (lf 7315693613)) (node (lf 3473785) (lf 720652911562194956) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1138699) (lf 94560953106443) (lf 828752501456273430) (lf 1138699)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 8265096210403906191418) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 1103500667102363686) (lf 893021) (lf 893021))) (node (node (lf 12013756563) (lf 1053944574500093963) (lf 999900283084193824) (lf 12013756563)) (node (lf 136352328261814) (lf 1026922976333217832) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454554312) (lf 1026937270118940756) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211559) (lf 666609712007053320) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 819749693805658136) (lf 118759604551728) (lf 6375596055)) (node (lf 35738356162593) (lf 954857685848326188) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024067) (lf 138001863180296) (lf 6913024067) (lf 6913024067)) (node (lf 3473749) (lf 12348424200) (lf 3473749) (lf 3473749))) (node (node (lf 1368103) (lf 12885426216) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1144037459110920244) (lf 48933166964805) (lf 48933166964805)) (node (lf 811091) (lf 1103492969447112726) (lf 811091) (lf 811091)) (node (lf 3473791) (lf 5903633724897170210836) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155653) (lf 9060122635) (lf 7231799298206673846292) (lf 155653)) (node (lf 56628540203047) (lf 15301640232) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 128649974825012) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056437) (lf 1130522263792844822) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 102258474024971) (lf 828753600967917590) (lf 1155211)) (node (lf 1433771) (lf 128656283091016) (lf 1433771) (lf 1433771)) (node (lf 51132995625029) (lf 8265123232001670463546) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089087) (lf 138000118186026) (lf 2089087) (lf 2089087))) (node (node (lf 29138736029701) (lf 1008911878707740736) (lf 891800692518862880) (lf 29138736029701)) (node (lf 32439015923739) (lf 1026926274868150312) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905995) (lf 1117009263874326612) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522857) (lf 76969035268104) (lf 3522857) (lf 3522857))) (node (node (lf 14966595743) (lf 1116987273641295896) (lf 118753162035248) (lf 14966595743)) (node (lf 106115691421857) (lf 981879283612598316) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442819) (lf 16442327048) (lf 15772442819) (lf 15772442819)) (node (lf 3424599) (lf 107764488110088) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335431) (lf 116557292929048) (lf 7305649324896429572116) (lf 1335431)) (node (lf 1333091880732508168) (lf 136350985551916) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14698537163) (lf 8412580088802280210486) (lf 14698537163) (lf 14698537163)) (node (lf 991349) (lf 1130525562596212762) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 7969885235038023893014) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 125359358771296) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 8043681241621995257920) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3449251) (lf 138002265882672) (lf 3449251) (lf 3449251))) (node (node (lf 3691241495) (lf 1053958870097805396) (lf 891813892295540772) (lf 3691241495)) (node (lf 9224218816401005428890) (lf 1144034160575987752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 9371972933313251541088) (lf 6241869909) (lf 6241869909)) (node (lf 3424565) (lf 738672804676943880) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454609) (lf 1144014369366392856) (lf 999907981276201030) (lf 123708011454609)) (node (lf 14161584323) (lf 981884780365135924) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1130507969470382092) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 972888576092618760) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 1138740) (lf 882806691967041556) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 109963377180726) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 8412697182392592056374) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 134702523777060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 125351036878859) (lf 891813891624452122) (lf 1187857)) (node (lf 34638307581975) (lf 837764092583575592) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 9371972915721065496640) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 1130512370872401982) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233353) (lf 139647037456486) (lf 972868784883105830) (lf 48930482233353)) (node (lf 69823216705583) (lf 1026915279751774252) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008928926708908190) (lf 138002266234954) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 747685501624123400) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 1053952271081603096) (lf 8191327255104513048646) (lf 11476967587)) (node (lf 15369543875) (lf 1053947873035026484) (lf 15369543875) (lf 15369543875)) (node (lf 13355992207901063921706) (lf 134700106907668) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3359091) (lf 666609716033650700) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 15301927012) (lf 6272586621870053474326) (lf 1630343)) (node (lf 103915460059277) (lf 136351925076026) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513262256791027728) (lf 9372062982216054931510) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2056315) (lf 137999849750566) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 1116992772206690358) (lf 7969741125347505913888) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 900819985864507432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 9150639012831959007304) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244315) (lf 1103503967784779846) (lf 3244315) (lf 3244315))) (node (node (lf 981886983751221386) (lf 17046683672) (lf 972868784883367974) (lf 981886983751221386)) (node (lf 140200551866551) (lf 7379562415175108132908) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944727638820388896) (lf 137999715434504) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162443) (lf 972867685371379720) (lf 3162443) (lf 3162443))) (node (node (lf 55528894341157) (lf 125351171489816) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912811079) (lf 1144030862041055284) (lf 6912811079) (lf 6912811079)) (node (lf 2089167) (lf 1103472078725873686) (lf 2089167) (lf 2089167)) (node (lf 3375485) (lf 7231871351402665394188) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286731) (lf 139647037456395) (lf 8191029990041315360788) (lf 286731)) (node (lf 88859811120685952352403462) (lf 17046683688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460469257547055112) (lf 1144050653250650164) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056439) (lf 1130493676758532122) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 116553870016523) (lf 7453250300183650320406) (lf 1155085)) (node (lf 26941189365801) (lf 123159530176596) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 9150566947541339553850) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783967) (lf 1130512369530224682) (lf 17114783967) (lf 17114783967))) (node (node (lf 10000416900) (lf 1116998269764829248) (lf 972865486348484640) (lf 10000416900)) (node (lf 11585104749883086422042) (lf 1144024264971190312) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961290) (lf 8412724223781565628506) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260715) (lf 738671705165299720) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 109955995041816) (lf 909831590682116158) (lf 12819095703)) (node (lf 869299194305118368) (lf 8412724198492798189612) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930162520133) (lf 138003205521416) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440987) (lf 118759604551688) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 125353386082328) (lf 747678905225494548) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 12885426228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772377291) (lf 8265042165009354391606) (lf 15772377291) (lf 15772377291)) (node (lf 2040053) (lf 137999447097376) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 100064618266676) (lf 6051252716781923729434) (lf 1433745)) (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (node (lf 5973270551) (lf 8043735284817523802176) (lf 5973270551) (lf 5973270551)) (node (lf 3178761) (lf 134705073340464) (lf 3178761) (lf 3178761))) (node (node (lf 100065692762246) (lf 1026940568519524363) (lf 8191210142822503530532) (lf 100065692762246)) (node (lf 12953559213) (lf 125351171489832) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 9150639026026098540640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 855766396733407240) (lf 3359031) (lf 3359031))) (node (node (lf 1008911880453079184) (lf 1008908577555300376) (lf 122058139484240) (lf 1008911880453079184)) (node (lf 15235342531) (lf 1053942375476805684) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 1103500665357533196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408231) (lf 5534689831825006821388) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 12482723851) (lf 999900282278887444) (lf 11074117765)) (node (lf 26941055131661) (lf 125356540198966) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8412724203990356328502) (lf 13893198023) (lf 13893198023)) (node (lf 17114783927) (lf 1103489671851704356) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957261) (lf 136348770959412) (lf 6125057710773940551712) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 94564845453352) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288921) (lf 954873079011115080) (lf 6510288921) (lf 6510288921)) (node (lf 3326223) (lf 1130522266477199422) (lf 3326223) (lf 3326223))) (node (node (lf 50029859659795) (lf 426008) (lf 909828290939273254) (lf 50029859659795)) (node (lf 96114251527134608588390430) (lf 1144008871808237612) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144036915530023070) (lf 134700106678280) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522881) (lf 891800691847462920) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 1008922871206674456) (lf 12013854883) (lf 12013854883)) (node (lf 13490495621) (lf 981894675969933364) (lf 13490495621) (lf 13490495621)) (node (lf 15772442827) (lf 1103489670777962516) (lf 15772442827) (lf 15772442827)) (node (lf 3506547) (lf 6272568601973985820684) (lf 3506547) (lf 3506547)))) (node (node (node (lf 40133852274697) (lf 15704342535) (lf 828750302432985110) (lf 40133852274697)) (node (lf 103365704237196) (lf 119859653066816) (lf 103365704237196) (lf 103365704237196)) (node (lf 5704933395) (lf 8412580091001303466042) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 1130507971215212582) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 954865381221548043) (lf 891800691847594016) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 100062403674152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 8634058127770183745620) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211553) (lf 1130525565817438282) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 102258474024984) (lf 101166478917674) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 9371810775139363586092) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101313184) (lf 16442064904) (lf 15101313184) (lf 15101313184)) (node (lf 3178833) (lf 101166210138120) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565637) (lf 139646433280024) (lf 125905692565637) (lf 125905692565637)) (node (lf 927851487757353094) (lf 1053962166686400564) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007735) (lf 134700241125398) (lf 1007735) (lf 1007735)) (node (lf 3473789) (lf 972854491231944716) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060024344) (lf 7305631310497920057364) (lf 77978150488493595035746308)) (node (lf 100067236438150) (lf 105564659515436) (lf 100067236438150) (lf 100067236438150)) (node (lf 14564270279) (lf 8264979114614571089974) (lf 14564270279) (lf 14564270279)) (node (lf 2056419) (lf 138001058578458) (lf 2056419) (lf 2056419))) (node (node (lf 11611021453) (lf 125353386082344) (lf 891813891356016662) (lf 11611021453)) (node (lf 11215841098488869093392) (lf 136353669906516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 9371954898024021098554) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 1130525563669954602) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 1008916276754251848) (lf 7969741127546529169444) (lf 116558232961156)) (node (lf 103916399583387) (lf 116555078336552) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 9150612001129799385178) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 855765297221763080) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 128649974415384) (lf 891820490707484740) (lf 1318945)) (node (lf 1597507) (lf 9371954890327439704108) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 1103463281961631756) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408225) (lf 972881979022753800) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 139647037456408) (lf 828755799856988180) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 15033172020) (lf 102816082665643) (lf 102816082665643)) (node (lf 1654980) (lf 9150485880549023481910) (lf 1654980) (lf 1654980)) (node (lf 8523817079) (lf 1130522264463933472) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 109960223064116) (lf 7969732114849716273178) (lf 1695883)) (node (lf 29140480991253) (lf 139653278580836) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986536471) (lf 9150539929242110165056) (lf 7986536471) (lf 7986536471)) (node (lf 3293449) (lf 138001998348358) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 1026943869403299936) (lf 7969885242734605287460) (lf 13745439023113)) (node (lf 35738356244527) (lf 1117021358502264872) (lf 35738356244527) (lf 35738356244527)) (node (lf 8523604059) (lf 9150639028225121796196) (lf 8523604059) (lf 8523604059)) (node (lf 3359035) (lf 972859988789870600) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 981890277923356696) (lf 972881979022901310) (lf 2617548835)) (node (lf 46734143692867) (lf 981886979388424244) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876169) (lf 1130488178797658132) (lf 1876169) (lf 1876169)) (node (lf 3391851) (lf 6124985642184786214924) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 13422362635) (lf 882786896194338836) (lf 13221798021)) (node (lf 59926672416805) (lf 139650191573046) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695943) (lf 9371954895824997842998) (lf 1695943) (lf 1695943)) (node (lf 206716307161204) (lf 134701180911652) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288604689) (lf 864791193073483830) (lf 7305649331493499338784) (lf 3288604689)) (node (lf 101717107859607) (lf 100059182432296) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 8634058121173113978952) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277077) (lf 134703328395332) (lf 3277077) (lf 3277077))) (node (node (lf 10404368998033136959498) (lf 13422362648) (lf 7305766428382346068006) (lf 10404368998033136959498)) (node (lf 106115691405471) (lf 8412535047308448284716) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690051105) (lf 82471626653704) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227973) (lf 999887084514967560) (lf 3227973) (lf 3227973))) (node (node (lf 8338730055520019054755) (lf 1144030862041055256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 1117002666804314164) (lf 15369543813) (lf 15369543813)) (node (lf 1126029114627145898) (lf 134700107169812) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3408249) (lf 828747003226963980) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605864921497911300) (lf 16644104312) (lf 6125057705276382412822) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 128655746220096) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8043681238323460374586) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 1130514568285077542) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 1008908580172857402) (lf 909828290536620064) (lf 10403111059)) (node (lf 136352328261814) (lf 900822184887795752) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 8634085149367948017748) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227941) (lf 138003608223824) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 136347495235608) (lf 108863999754288) (lf 4228112411)) (node (lf 9371810785588483047582) (lf 8633977040986658373676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 134702925594632) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 972868784883023880) (lf 3375445) (lf 3375445))) (node (node (lf 125355399856260) (lf 426024) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263053914246) (lf 123152148201524) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007715) (lf 1103486372377247766) (lf 1007715) (lf 1007715)) (node (lf 3383707) (lf 891789697402585100) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 102263641554968) (lf 6125057704176870785044) (lf 1335429)) (node (lf 26940786663433) (lf 123156845821996) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 7379562420672666271798) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 1130514567479771162) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 139647037456424) (lf 7969849206241004863510) (lf 253963)) (node (lf 1466419) (lf 14630568026) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 9150639005135377612858) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 138001460478000) (lf 3252619) (lf 3252619))) (node (node (lf 30238650343447) (lf 1144024265575612488) (lf 891802890870849572) (lf 30238650343447)) (node (lf 102816351084699) (lf 1026940568519524392) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021967331868826) (lf 9371999951612480929882) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309873) (lf 81369229328392) (lf 3309873) (lf 3309873))) (node (node (lf 10625612834976808763408) (lf 954863182198259736) (lf 999906881764573252) (lf 10625612834976808763408)) (node (lf 5033746499) (lf 9150638997438796218412) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382180388) (lf 1130494775330652172) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3539297) (lf 972885277557686280) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630585349) (lf 11543830572) (lf 891794094777827348) (lf 4630585349)) (node (lf 129205167022243) (lf 16643981364) (lf 129205167022243) (lf 129205167022243)) (node (lf 1605772) (lf 954863183406465078) (lf 1605772) (lf 1605772)) (node (lf 8523800679) (lf 1103475378200330276) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 119855827861556) (lf 828755800259641370) (lf 1433759)) (node (lf 1387172460461588500) (lf 136355146301546) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12618104422855913029654) (lf 8634085138372831739968) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3244301) (lf 16845832272) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 1117015861950873696) (lf 8191327236412815376420) (lf 48929945346057)) (node (lf 69823350956087) (lf 900814488306352172) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 137999716098084) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522875) (lf 891797393312530440) (lf 3522875) (lf 3522875))) (node (node (lf 3422871587) (lf 1144019866924613656) (lf 999906875724660804) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 1116994970222805044) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 1130493676355878932) (lf 1925227) (lf 1925227)) (node (lf 3195245) (lf 7010429357724455305228) (lf 3195245) (lf 3195245)))) (node (node (node (lf 319495) (lf 14630838362) (lf 8191246162823429537812) (lf 319495)) (node (lf 11068532857727317475340) (lf 119859250413626) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 1053942375477198902) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130745) (lf 1130525563267301412) (lf 16712130745) (lf 16712130745))) (node (node (lf 10738606220) (lf 1008906381149601846) (lf 747685502295261216) (lf 10738606220)) (node (lf 105015642742935) (lf 125351036878888) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 1026930673049174088) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293463) (lf 134703462613062) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 15301640216) (lf 7453376409769309945894) (lf 120409073868947)) (node (lf 140200686117039) (lf 9371765739143089799212) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332287299617) (lf 134700912082952) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 101166075904008) (lf 3293511) (lf 3293511))) (node (node (lf 29140078370853) (lf 1026943867054456856) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528771) (lf 1026937269984591924) (lf 4899528771) (lf 4899528771)) (node (lf 1639370194860933164) (lf 972858891627593748) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3506553) (lf 6272631652368769122316) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106507) (lf 94567328481320) (lf 7305649325995941199894) (lf 106507)) (node (lf 4228243499) (lf 119860189937736) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 8412670162993851039802) (lf 14698569875) (lf 14698569875)) (node (lf 1711434936395595868) (lf 1130522264866586662) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14161240211) (lf 1116994971229945914) (lf 7305793446681575456800) (lf 14161240211)) (node (lf 16644571321) (lf 1053944574500093992) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 8634103163766457532500) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 720652908340805640) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 954857684640038936) (lf 891817184522125360) (lf 6375858207)) (node (lf 175926223028272) (lf 8634031084182186917932) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024035) (lf 134703462531080) (lf 6913024035) (lf 6913024035)) (node (lf 3490133) (lf 108856349163528) (lf 3490133) (lf 3490133))) (node (node (lf 56627600613411) (lf 13422362664) (lf 56627600613411) (lf 56627600613411)) (node (lf 40136939708425) (lf 125351171489844) (lf 40136939708425) (lf 40136939708425)) (node (lf 811059) (lf 1130514567211335702) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 6051207677487115059220) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 102263641554955) (lf 7305586274501646270484) (lf 286725)) (node (lf 88858040197222780681601030) (lf 835624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 139646433280052) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 1103503964563554326) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 105562176487464) (lf 7305658333195195957270) (lf 1269899)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (node (lf 51132995624981) (lf 8412697184591615311930) (lf 51132995624981) (lf 51132995624981)) (node (lf 1720444884832141406) (lf 138001058709546) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 46732801155093) (lf 1026926277217255488) (lf 7969885240535582031904) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 954873077803057192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905947) (lf 9150639019429028773972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162411) (lf 972854491231649800) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 1144008871808172056) (lf 999917870841004080) (lf 10671579287)) (node (lf 106115691389089) (lf 8634058105779951190060) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 16844980232) (lf 15772442787) (lf 15772442787)) (node (lf 3490135) (lf 108863999754248) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 116553869885451) (lf 738671708118220820) (lf 1597575)) (node (lf 1333091880732491784) (lf 139649520484396) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15772278987) (lf 9150449851752004452406) (lf 15772278987) (lf 15772278987)) (node (lf 958565) (lf 1103472079396962336) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 1008900883591462956) (lf 972859988790345750) (lf 1187979)) (node (lf 3959873587) (lf 15033221216) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070629994644) (lf 8265042170506912530496) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3514795) (lf 16442327088) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 1053958868151468043) (lf 101166076264484) (lf 84022336846697872777953286)) (node (lf 9224227823600260169882) (lf 1026943867054456872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 1053965465221382240) (lf 6510321749) (lf 6510321749)) (node (lf 3473717) (lf 747680004065902600) (lf 3473717) (lf 3473717))) (node (node (lf 105563922088080) (lf 864793387331960856) (lf 111063023091786) (lf 105563922088080)) (node (lf 15235326147) (lf 1008906378532012084) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 1103490769752735756) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506533) (lf 118753162035208) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 891813891221798932) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 116560447045686) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 8634058111277509328950) (lf 5302214727) (lf 5302214727)) (node (lf 974903) (lf 101166076616740) (lf 974903) (lf 974903))) (node (node (lf 1140957193) (lf 9060532276) (lf 909828290133966874) (lf 1140957193)) (node (lf 65425170161703) (lf 981879282806915112) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385241) (lf 9372062987713613070400) (lf 5973385241) (lf 5973385241)) (node (lf 3244303) (lf 1130514569895690302) (lf 3244303) (lf 3244303))) (node (node (lf 10330573015638421454856) (lf 1144050653854679160) (lf 855785095410728998) (lf 10330573015638421454856)) (node (lf 69823216705567) (lf 94564845518892) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144037465621479582) (lf 138003608412254) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3408193) (lf 87964151709704) (lf 3408193) (lf 3408193))) (node (node (lf 12013838499) (lf 1117002666804314136) (lf 999917870841004112) (lf 12013838499)) (node (lf 125908377182403) (lf 1116998268757737524) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355992207901063725098) (lf 137998641790996) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3391859) (lf 7969660049559096819724) (lf 3391859) (lf 3391859)))) (node (node (node (lf 22541666164741) (lf 15301640203) (lf 828747003898052630) (lf 22541666164741)) (node (lf 103915460010125) (lf 139650460008506) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 7379562422871689527354) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 134702523793446) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 1144014369970962486) (lf 8191102054232423186464) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 954863182198259752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 9371999941716876279880) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277083) (lf 1130525565549002822) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539877081226) (lf 94560953106456) (lf 999890383050244134) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 8043645201829859950636) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025179297) (lf 134701314785288) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 999889283538255880) (lf 3195211) (lf 3195211))) (node (node (lf 55528894275589) (lf 1117018059967332376) (lf 55528894275589) (lf 55528894275589)) (node (lf 6912794691) (lf 1008926169741606964) (lf 6912794691) (lf 6912794691)) (node (lf 2089135) (lf 1103473178237517846) (lf 2089135) (lf 2089135)) (node (lf 3391869) (lf 7305658327697637818380) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 1105944) (lf 7453178241490100633620) (lf 286739)) (node (lf 819750800901554310) (lf 11543150636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101460473106039078920) (lf 7379535399074901999670) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023651) (lf 1130494776270176282) (lf 2023651) (lf 2023651))) (node (node (lf 9887652990688889487364) (lf 119855827861544) (lf 101165136478230) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 125358553464916) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 9371927876426256826426) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783935) (lf 909820591472197674) (lf 17114783935) (lf 17114783935))) (node (node (lf 116558232961156) (lf 1144019867529101376) (lf 8191327234213792120864) (lf 116558232961156)) (node (lf 105016045559963) (lf 981901273039798312) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 8634085152666482901082) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309867) (lf 747678904554258440) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 116553870114840) (lf 104465953325118) (lf 14966579351)) (node (lf 106115624304800) (lf 1008900881376870444) (lf 106115624304800) (lf 106115624304800)) (node (lf 59930162520101) (lf 134705073340424) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473755) (lf 122058139484168) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 9060532248) (lf 828753600833699860) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 13422362676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 8412616117599299239990) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 134702523744288) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 102263641554996) (lf 6272613645666841002010) (lf 1695889)) (node (lf 12550824099) (lf 15301656676) (lf 12550824099) (lf 12550824099)) (node (lf 6376022087) (lf 8265096213702441074752) (lf 6376022087) (lf 6376022087)) (node (lf 3211529) (lf 138003608223792) (lf 3211529) (lf 3211529))) (node (node (lf 100066162565254) (lf 119855827959898) (lf 7305793448880598712356) (lf 100066162565254)) (node (lf 105565801365676) (lf 1117018059967332392) (lf 105565801365676) (lf 105565801365676)) (node (lf 8523620447) (lf 9372063005305799114848) (lf 8523620447) (lf 8523620447)) (node (lf 3408183) (lf 882787994900283400) (lf 3408183) (lf 3408183))) (node (node (lf 1008911880453079184) (lf 1053944574500093976) (lf 999917876880851032) (lf 1008911880453079184)) (node (lf 14161633475) (lf 1116992771199516724) (lf 14161633475) (lf 14161633475)) (node (lf 1612353544697462822) (lf 1103503963892465676) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3424615) (lf 5682263784414951669772) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 855765298430066708) (lf 13221601413)) (node (lf 59926672416811) (lf 12214648886) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 1008906378935009334) (lf 14966972619) (lf 14966972619)) (node (lf 139654621749430) (lf 1103490771363348516) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 2214731785) (lf 139647037456436) (lf 6272631663363885400096) (lf 2214731785)) (node (lf 101717107957927) (lf 1053936877918584872) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 8634031099575349706824) (lf 8120901705) (lf 8120901705)) (node (lf 3178773) (lf 1130525565012131902) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 12214255640) (lf 101166210482214) (lf 50031738740763)) (node (lf 96114251522628260181950494) (lf 7379517379178834346028) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 81372115009544) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 909815090625380360) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 1026937269984591896) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 1008916274136809524) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442795) (lf 1130512368053829652) (lf 15772442795) (lf 15772442795)) (node (lf 3539315) (lf 675616913140924428) (lf 3539315) (lf 3539315)))) (node (node (node (lf 40134926082057) (lf 15704580202) (lf 7305631311597431685142) (lf 40134926082057)) (node (lf 846771849111306380) (lf 123158187999296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 745555) (lf 9150449853951027707962) (lf 745555) (lf 745555)) (node (lf 2089211) (lf 1103490771497566246) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 981886982408585274) (lf 87966299324448) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1053942375476805672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 9150566961834990714964) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244321) (lf 134704670638160) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 116553870016536) (lf 972878685991010346) (lf 4228128799)) (node (lf 9371810785588751548590) (lf 7822320301741961707564) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123709958062240) (lf 16844718088) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211601) (lf 882796790993436680) (lf 3211601) (lf 3211601))) (node (node (lf 94569074278532) (lf 1117021358502264856) (lf 94569074278532) (lf 94569074278532)) (node (lf 927851487757353094) (lf 1117012562409111604) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974947) (lf 137998776008726) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 101164465651724) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 94567060045848) (lf 720657309608706068) (lf 1106053)) (node (lf 819750800901554310) (lf 109962706092076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270277) (lf 8412553067204515938358) (lf 14564270277) (lf 14564270277)) (node (lf 2056403) (lf 1130507970409906202) (lf 2056403) (lf 2056403))) (node (node (lf 11610988677) (lf 9060532264) (lf 101165136740374) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 139652204838996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 8634103149472806371386) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3187075) (lf 16443179056) (lf 3187075) (lf 3187075))) (node (node (lf 14228299908) (lf 109960223309896) (lf 7453250307880231714852) (lf 14228299908)) (node (lf 105015911276715) (lf 1053958868151468072) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 9371972930014716657754) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 882786895388639240) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749209) (lf 136347495333912) (lf 909834889216999492) (lf 35736342749209)) (node (lf 4765294659) (lf 1026915279886385196) (lf 4765294659) (lf 4765294659)) (node (lf 13134568224772871192612) (lf 1130484879725854732) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440993) (lf 999903577189629960) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 1105960) (lf 7453250299084138692628) (lf 872488965)) (node (lf 102815948431523) (lf 15301640244) (lf 102815948431523) (lf 102815948431523)) (node (lf 13557596300) (lf 9371846809433940754486) (lf 13557596300) (lf 13557596300)) (node (lf 8121147495) (lf 1130525562998865952) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 109955995041803) (lf 6272640667264605274138) (lf 1302663)) (node (lf 1387172460461703204) (lf 15704342630) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104422856315781190) (lf 981890278728876096) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3326217) (lf 134703731900490) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 123154362843232) (lf 8191246171619522560036) (lf 48929945346069)) (node (lf 35738356244511) (lf 1144050653250650152) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 1117021358502264934) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 999881586956746760) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 1008911876090232856) (lf 891820483728162884) (lf 2885984291)) (node (lf 55531042021443) (lf 1008908577555300404) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711983305) (lf 1130491477332590612) (lf 16711983305) (lf 16711983305)) (node (lf 3441003) (lf 6272559594774731063308) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1105927) (lf 14228185172) (lf 7453376399873705295892) (lf 1105927)) (node (lf 59926672416781) (lf 105565599039546) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827023) (lf 1026920777444524086) (lf 1827023) (lf 1827023)) (node (lf 1693419988264583256) (lf 137999715794980) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 900819990092513334) (lf 738678305187987488) (lf 5436088337)) (node (lf 135802102669479) (lf 116553870114856) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1008916274539659336) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 138001863278660) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 14227767320) (lf 7305793449980110340134) (lf 85232590957989897410068490)) (node (lf 140200686117051) (lf 819749697026965548) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690018385) (lf 137998775795720) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342661) (lf 747687700647411720) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 1008926169741606936) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1144024264971190324) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742821) (lf 81372115501076) (lf 7315742821) (lf 7315742821)) (node (lf 3424633) (lf 7453178237092054122508) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760605869319544422404) (lf 16643981323) (lf 6272631657866327261206) (lf 79791760605869319544422404)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 900822186901176378) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 134701315129382) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 1026922976333217803) (lf 101165807829024) (lf 12013723795)) (node (lf 136352328261814) (lf 954865381221548072) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 9150593983432754987092) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309861) (lf 1103503968992739416) (lf 3309861) (lf 3309861))) (node (node (lf 6375596059) (lf 139646432772120) (lf 111063023042608) (lf 6375596059)) (node (lf 9371806279240076607646) (lf 9150485875051465343020) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7181475939) (lf 138001460477960) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 999890383049900040) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 12214255656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1053965465221333044) (lf 1646665) (lf 1646665)) (node (lf 1007699) (lf 1130507970141470742) (lf 1007699) (lf 1007699)) (node (lf 3408255) (lf 7969885229540465754124) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 102258473893899) (lf 738671705970737172) (lf 1597573)) (node (lf 26940786647049) (lf 125355869110316) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175256455500754599946) (lf 7822284278442500816950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 137999044706330) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 94567060111404) (lf 882787995705966614) (lf 385055)) (node (lf 3691421747) (lf 128657491050586) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 9371999934020294885434) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 134703462531120) (lf 3260675) (lf 3260675))) (node (node (lf 2080579607) (lf 1008922873824018516) (lf 90165322580004) (lf 2080579607)) (node (lf 9224227824150620029098) (lf 119853613269032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331803290) (lf 9372063002007264231514) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326257) (lf 972858889278226440) (lf 3326257) (lf 3326257))) (node (node (lf 10625756950164884619280) (lf 1026920777309929496) (lf 909835988728627270) (lf 10625756950164884619280)) (node (lf 6644392003) (lf 9372062976718496792620) (lf 6644392003) (lf 6644392003)) (node (lf 15369789637) (lf 1103475376589717516) (lf 15369789637) (lf 15369789637)) (node (lf 3375461) (lf 108857020432392) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 81369229557780) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 17046683700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 8634031089679745056822) (lf 1695823) (lf 1695823)) (node (lf 1040503) (lf 134701180649508) (lf 1040503) (lf 1040503))) (node (node (lf 1695903) (lf 119852807651339) (lf 7453250302382673575962) (lf 1695903)) (node (lf 1499191) (lf 139653681234026) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9150593972437638709312) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 134704671424600) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 1144037459715145824) (lf 828755801064947750) (lf 18143619751945)) (node (lf 69823350956079) (lf 954857684640104492) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612367) (lf 16845283376) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244351) (lf 909811792090447880) (lf 3244351) (lf 3244351))) (node (node (lf 6644097059) (lf 954873077803057176) (lf 8191327254005001420868) (lf 6644097059)) (node (lf 13490495683) (lf 900825483422728244) (lf 13490495683) (lf 13490495683)) (node (lf 59930564976683) (lf 1103473178103300116) (lf 59930564976683) (lf 59930564976683)) (node (lf 3244397) (lf 7231790286609372577804) (lf 3244397) (lf 3244397)))) (node (node (node (lf 581639) (lf 14630469643) (lf 972858889278717972) (lf 581639)) (node (lf 11068532859376786243596) (lf 123157785346106) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513254010252492816) (lf 1144014369366786102) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775325369) (lf 1103475378334548006) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 1026920777309929483) (lf 828753601639006240) (lf 1204243)) (node (lf 135802505322663) (lf 128649974415400) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 9150611991234194735176) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408153) (lf 138001997496390) (lf 3408153) (lf 3408153))) (node (node (lf 837756402512576650) (lf 835608) (lf 891803991053746214) (lf 837756402512576650)) (node (lf 140200686117023) (lf 8043618180232095678508) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 137999446966280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424585) (lf 882795691481792520) (lf 3424585) (lf 3424585))) (node (node (lf 55528357437477) (lf 1053965465221333016) (lf 55528357437477) (lf 55528357437477)) (node (lf 56629748359235) (lf 116555078336564) (lf 56629748359235) (lf 56629748359235)) (node (lf 2089195) (lf 1103503964429336596) (lf 2089195) (lf 2089195)) (node (lf 3539321) (lf 7453223273088327909388) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 9060122664) (lf 7969732112650693017622) (lf 221195)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 954865382429720634) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056381) (lf 1103503965637296166) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 882793493264105504) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1116994970222805032) (lf 1531963) (lf 1531963)) (node (lf 52233044189259) (lf 9150611997831264501844) (lf 52233044189259) (lf 52233044189259)) (node (lf 3309863) (lf 738667307118723080) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 981879282806915096) (lf 108857020432432) (lf 10805829787)) (node (lf 175926223028256) (lf 9150539918246993887276) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772459235) (lf 138001997414408) (lf 15772459235) (lf 15772459235)) (node (lf 3539285) (lf 5369102344) (lf 3539285) (lf 3539285))) (node (node (lf 30239724216359) (lf 14227767336) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 1053967664244621364) (lf 48933703852103) (lf 48933703852103)) (node (lf 679987) (lf 134700241387542) (lf 679987) (lf 679987)) (node (lf 9059893259) (lf 6124994653782087483412) (lf 9059893259) (lf 9059893259)))))) (node (node (node (node (node (lf 548869) (lf 116557292929035) (lf 675621313334919188) (lf 548869)) (node (lf 88859811084653856798556166) (lf 15704342568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1117021358502264884) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 1130525562327777302) (lf 2007251) (lf 2007251))) (node (node (lf 1400971) (lf 109960223064104) (lf 7969741119849947774998) (lf 1400971)) (node (lf 1433767) (lf 139651399532616) (lf 1433767) (lf 1433767)) (node (lf 51133264076821) (lf 981886980193992762) (lf 51133264076821) (lf 51133264076821)) (node (lf 1720444884832141374) (lf 1130507971483648042) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 46732801122309) (lf 105562176798784) (lf 8191246169420499304480) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 109958008471592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 9371999948313946046548) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 675621309442588680) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 100059182432280) (lf 882809992917844030) (lf 12819095707)) (node (lf 106115557171361) (lf 9150566939844758159404) (lf 106115557171361) (lf 106115557171361)) (node (lf 1053967672365564066) (lf 134704670638088) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3359067) (lf 111063023042568) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 119855827861528) (lf 7969732111551181389844) (lf 1204363)) (node (lf 1400875) (lf 12214255668) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 7822320307239519846454) (lf 14698504387) (lf 14698504387)) (node (lf 958549) (lf 1130494776672829472) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 1026915282100977708) (lf 999881586957221910) (lf 1187975)) (node (lf 12550856883) (lf 128657893703776) (lf 12550856883) (lf 12550856883)) (node (lf 6376071239) (lf 9150485886046581620800) (lf 6376071239) (lf 6376071239)) (node (lf 3547567) (lf 16844980272) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 1117009264881107028) (lf 972878685588357156) (lf 819742003734659206)) (node (lf 12953559227) (lf 123152148201512) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 1117015860944093280) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 82466593488904) (lf 3506485) (lf 3506485))) (node (node (lf 123156108132496) (lf 954865381221548056) (lf 999910180299456586) (lf 123156108132496)) (node (lf 13624729795) (lf 1026920777309929524) (lf 13624729795) (lf 13624729795)) (node (lf 1612353544697692230) (lf 1103492968776024076) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3539301) (lf 122052099571720) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 101165002522644) (lf 4630814725)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9150566945342316298294) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 1103486373316771876) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 128651921014836) (lf 101165405175834) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 1008900880973791272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 8265096218100487585864) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 138001460625470) (lf 3260687) (lf 3260687))) (node (node (lf 10330573015638421438472) (lf 327704) (lf 882806693175001126) (lf 10330573015638421438472)) (node (lf 96111964126363120197550110) (lf 1053936877918650412) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 137998104625160) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440961) (lf 101165807435784) (lf 3440961) (lf 3440961))) (node (node (lf 15235063971) (lf 1144024264971190296) (lf 15235063971) (lf 15235063971)) (node (lf 14295834821) (lf 1144019866924613684) (lf 14295834821) (lf 14295834821)) (node (lf 109412288167125515646877738) (lf 134702523645972) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424627) (lf 8191020978444014092300) (lf 3424627) (lf 3424627)))) (node (node (node (lf 40133852209157) (lf 1106022) (lf 7453178242589612261398) (lf 40133852209157)) (node (lf 103365704237220) (lf 109964048269376) (lf 103365704237220) (lf 103365704237220)) (node (lf 696403) (lf 8043645209526441345082) (lf 696403) (lf 696403)) (node (lf 1007723) (lf 138001058676774) (lf 1007723) (lf 1007723))) (node (node (lf 3422773267) (lf 864793392096739386) (lf 828755800662294560) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 981884780365135912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 9372062992111659581512) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293467) (lf 138002265931850) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 3489988632) (lf 8191327237512327004198) (lf 1302559)) (node (lf 140200551866527) (lf 8265006130714777223212) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101313240) (lf 137999849668616) (lf 15101313240) (lf 15101313240)) (node (lf 3244363) (lf 765703198936973320) (lf 3244363) (lf 3244363))) (node (node (lf 88255274378863047984037892) (lf 1144039658134208536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912860231) (lf 1026940568519524404) (lf 6912860231) (lf 6912860231)) (node (lf 17114685615) (lf 1130494776001740822) (lf 17114685615) (lf 17114685615)) (node (lf 3416479) (lf 828755799320117260) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 196619) (lf 6051252713483388846100) (lf 548883)) (node (lf 95668720124038) (lf 100067101294636) (lf 95668720124038) (lf 95668720124038)) (node (lf 119310502125765) (lf 7822257256844736544822) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023635) (lf 1130496975293464602) (lf 2023635) (lf 2023635))) (node (node (lf 1206973497100812292) (lf 119852807553035) (lf 891795194289455126) (lf 1206973497100812292)) (node (lf 35737416572945) (lf 14227914836) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 8412724206189379584058) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114587327) (lf 1130514568553513002) (lf 17114587327) (lf 17114587327))) (node (node (lf 14228299922) (lf 954873081225707592) (lf 828753601907441700) (lf 14228299922)) (node (lf 103916399648939) (lf 1008922871206674472) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584816600607743361050) (lf 9150593986731289870426) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391789) (lf 81367081844744) (lf 3391789) (lf 3391789))) (node (node (lf 14966841503) (lf 125351036878872) (lf 972881985465417790) (lf 14966841503)) (node (lf 106115624272032) (lf 8634085127377715462188) (lf 106115624272032) (lf 106115624272032)) (node (lf 59930162274341) (lf 138003608223752) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539291) (lf 891817184522125320) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 128649974185995) (lf 7305658332095684329492) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 14227767348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 900819987877920822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007253) (lf 1130507970812559392) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 102258474123275) (lf 7453205266386399789082) (lf 1302667)) (node (lf 12550824083) (lf 128658162139236) (lf 12550824083) (lf 12550824083)) (node (lf 5570617367) (lf 8412670166292385923136) (lf 5570617367) (lf 5570617367)) (node (lf 3227913) (lf 134702926594110) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 1053962166686400523) (lf 882795692287361060) (lf 819742003734659206)) (node (lf 1564735) (lf 1144039658134208552) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1053967664244637796) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 891795194289242120) (lf 3424567) (lf 3424567))) (node (node (lf 123158188531856) (lf 1144016568389681176) (lf 891817185193279550) (lf 123158188531856)) (node (lf 15235375299) (lf 1144014369366392884) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 675621316220600340) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457383) (lf 5903624713299868942348) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 12885426187) (lf 7969849205141493235732) (lf 11074183301)) (node (lf 24741897609229) (lf 128655075131446) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 8634085132875273601078) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 1103492970386636836) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 139646432870411) (lf 738678303040503840) (lf 3288473609)) (node (lf 105015777091751) (lf 1116987273641295912) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 9150539933640156676168) (lf 5973286937) (lf 5973286937)) (node (lf 3195157) (lf 1103490773510832196) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 12482723864) (lf 972878685722574886) (lf 50031738707987)) (node (lf 106115691405495) (lf 7822239236948668891180) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690051161) (lf 137998641561608) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178821) (lf 87966299193352) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 1053958868151468056) (lf 12013887651) (lf 12013887651)) (node (lf 15369674949) (lf 1026930672914726964) (lf 15369674949) (lf 15369674949)) (node (lf 15772246187) (lf 1130514567077117972) (lf 15772246187) (lf 15772246187)) (node (lf 3252619) (lf 7305586270103599759372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79790579942186610048679940) (lf 15704342539) (lf 7969714098252183502870) (lf 79790579942186610048679940)) (node (lf 103365704188044) (lf 125357211287616) (lf 103365704188044) (lf 103365704188044)) (node (lf 680003) (lf 9371810782835944980538) (lf 680003) (lf 680003)) (node (lf 2056427) (lf 1130512369261789222) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 981886979388424203) (lf 882806692772347936) (lf 12013707411)) (node (lf 136902151184567) (lf 1116992771199516712) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454554312) (lf 8412724220483030745172) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277089) (lf 118755510911056) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 119852807553048) (lf 7453376411968333201450) (lf 6375612447)) (node (lf 9371810785588751548574) (lf 8265042159511796252716) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101264032) (lf 16443179016) (lf 15101264032) (lf 15101264032)) (node (lf 3244369) (lf 891803990382395400) (lf 3244369) (lf 3244369))) (node (node (lf 125355869642914) (lf 1144042956669141016) (lf 125355869642914) (lf 125355869642914)) (node (lf 109964519030918) (lf 1144034160575987764) (lf 109964519030918) (lf 109964519030918)) (node (lf 974931) (lf 134702523662358) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 972878683977744396) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 9060122648) (lf 7969714097152671875092) (lf 1138821)) (node (lf 26940786663461) (lf 116559775957036) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760746303684) (lf 837769593094619190) (lf 118760746303684) (lf 118760746303684)) (node (lf 2056371) (lf 1130511268944838682) (lf 2056371) (lf 2056371))) (node (node (lf 774698310208405636) (lf 136348502523944) (lf 972878684648833046) (lf 774698310208405636)) (node (lf 11215908654132681310224) (lf 123159932829786) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 9371972912422530613306) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 16845832240) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1053952273028038728) (lf 7969759141945038684196) (lf 1237015)) (node (lf 105015911276699) (lf 1117009263874179112) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1053962166686498906) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 891794094777597960) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293657) (lf 837769590141796376) (lf 107764488208452) (lf 53330676293657)) (node (lf 5033730115) (lf 9150611975841031946284) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 1103464381473275916) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490145) (lf 891820483057057800) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 327691) (lf 7969759133148945661972) (lf 1409359877)) (node (lf 129205167038635) (lf 835636) (lf 129205167038635) (lf 129205167038635)) (node (lf 1654924) (lf 8265096208204882935862) (lf 1654924) (lf 1654924)) (node (lf 991351) (lf 1103473179177041956) (lf 991351) (lf 991351))) (node (node (lf 1433735) (lf 116557292929076) (lf 828753601236353050) (lf 1433735)) (node (lf 1387172460461703188) (lf 16643981414) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12618104422856315781142) (lf 9371927879724791709760) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3178765) (lf 138002266783818) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 123154631278688) (lf 972867685371740196) (lf 18143619768329)) (node (lf 69823350956091) (lf 819749693805723692) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862875) (lf 9372063010803357253738) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440955) (lf 765696601867108360) (lf 3440955) (lf 3440955))) (node (node (lf 6644080675) (lf 1053947873035026456) (lf 7969885260326791331908) (lf 6644080675)) (node (lf 55531042054213) (lf 102261426962484) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040009) (lf 1103472078591655956) (lf 2040009) (lf 2040009)) (node (lf 3457387) (lf 666609713886167052) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73735) (lf 14227767307) (lf 891794095449096212) (lf 73735)) (node (lf 59926403915789) (lf 109963645616186) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 9150611981338590085174) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307144792) (lf 1103500666968145956) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5436219409) (lf 954863185621057590) (lf 7969732118148251156512) (lf 5436219409)) (node (lf 135802102669463) (lf 119852807651368) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 9150593976835685220424) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227927) (lf 1130525565414785092) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 14630469656) (lf 882796791798988838) (lf 120407194820755)) (node (lf 106115691372703) (lf 8633895976193365557292) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 134700509380616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 765702099425329160) (lf 3162439) (lf 3162439))) (node (node (lf 29139809902627) (lf 1053962166686400536) (lf 29139809902627) (lf 29139809902627)) (node (lf 8412670170696942895236) (lf 981901273039798324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 137998642053140) (lf 7315742765) (lf 7315742765)) (node (lf 3449251) (lf 7305631306099873546252) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869320014209030) (lf 17046757502) (lf 738672805482364950) (lf 79791760605869320014209030)) (node (lf 4228259887) (lf 139650862661696) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 9371846811632964010042) (lf 14295916691) (lf 14295916691)) (node (lf 1007709) (lf 137999850012710) (lf 1007709) (lf 1007709))) (node (node (lf 14161207443) (lf 1053944576446644282) (lf 972878685319921696) (lf 14161207443)) (node (lf 16644513974) (lf 981886979388424232) (lf 16644513974) (lf 16644513974)) (node (lf 136354476007624) (lf 9371954912317672259668) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162407) (lf 1130525566756962392) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 94561490010136) (lf 12348686384) (lf 4228112407)) (node (lf 1581121) (lf 8412670155297269645356) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 134703328296968) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 93461709930504) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642884) (lf 12482723880) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453701) (lf 1117015860944044084) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007667) (lf 1130512368188047382) (lf 1007667) (lf 1007667)) (node (lf 3441023) (lf 972854491232206860) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 105562176487448) (lf 828752501322055700) (lf 1138823)) (node (lf 1333091880732508196) (lf 11543560236) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12175328513094792527882) (lf 8043645207327418089526) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056518695862450) (lf 1103500666297057306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 94561490010123) (lf 7969876227838769135638) (lf 647199)) (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109380) (lf 9372062984415078187066) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293443) (lf 138001997414448) (lf 3293443) (lf 3293443))) (node (node (lf 3691192343) (lf 1026937272333533268) (lf 972867685371478052) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 1053962166686400552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 1026943867188707424) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375413) (lf 999880487445102600) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919787536) (lf 1053942375476805656) (lf 108863999836230) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 900819985864507444) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 1130496974353940492) (lf 15369789605) (lf 15369789605)) (node (lf 3391845) (lf 972886377069330440) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 1105972) (lf 972858889278455828) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 102266795671606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 9150539923744552026166) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 90168208261156) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 123154362794036) (lf 909811792090628122) (lf 1695919)) (node (lf 34638307680295) (lf 139654620758136) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 9371954901322555981888) (lf 6510288981) (lf 6510288981)) (node (lf 3326221) (lf 134705074077790) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233365) (lf 1117018060974129252) (lf 101166210220070) (lf 48930482233365)) (node (lf 69823350956063) (lf 981879282806980652) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 138001460928574) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277119) (lf 972862187813158920) (lf 3277119) (lf 3277119))) (node (node (lf 3422904355) (lf 1008916274136809496) (lf 972886377069412422) (lf 3422904355)) (node (lf 117111478853827) (lf 1008911876090232884) (lf 117111478853827) (lf 117111478853827)) (node (lf 58830516477995) (lf 1130494775867523092) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 7305577262904345001996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 15033491552) (lf 999880487445594132) (lf 1237127)) (node (lf 103915460059301) (lf 125356808634426) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513262256791076880) (lf 9150639002936354357302) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16711884985) (lf 1130496976098770982) (lf 16711884985) (lf 16711884985))) (node (node (lf 1543675923) (lf 100064618659894) (lf 7305658338692754096160) (lf 1543675923)) (node (lf 135802505322647) (lf 136347495333928) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 1053952271081848904) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490073) (lf 1103500669249847366) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 15704342552) (lf 7969885243834116915238) (lf 981871590588432522)) (node (lf 105015911309487) (lf 9150422824656682041388) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517664) (lf 134701180551176) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457353) (lf 891802890870751240) (lf 3457353) (lf 3457353))) (node (node (lf 29139809902597) (lf 1117015860944044056) (lf 29139809902597) (lf 29139809902597)) (node (lf 5302198343) (lf 1053958868151468084) (lf 5302198343) (lf 5302198343)) (node (lf 1925327) (lf 1130488178931875862) (lf 1925327) (lf 1925327)) (node (lf 3187075) (lf 7969732107153134878732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 100064618266664) (lf 8191093041535610290198) (lf 352267)) (node (lf 11745452199) (lf 125357748158536) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 8634031091878768312378) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 1130525563401519142) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 900825487650652224) (lf 7969876233336327274528) (lf 1220629)) (node (lf 34638576115755) (lf 900825483422728232) (lf 34638576115755) (lf 34638576115755)) (node (lf 52233044189211) (lf 9371972926716181774420) (lf 52233044189211) (lf 52233044189211)) (node (lf 3408169) (lf 747674506507681800) (lf 3408169) (lf 3408169))) (node (node (lf 10805829783) (lf 1026915279751708696) (lf 972886377069330480) (lf 10805829783)) (node (lf 175926222913568) (lf 8265123224305089069100) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 134703730999304) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 118753161773064) (lf 3359063) (lf 3359063))) (node (node (lf 56628003282983) (lf 14630469672) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453641) (lf 1117018059967332404) (lf 44535120453641) (lf 44535120453641)) (node (lf 111830139851395718072385586) (lf 137998776270870) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1105931) (lf 828744804740546580) (lf 1105931) (lf 1105931)))))))
set_option maxRecDepth 524288 in
private def p36894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c8c9559325059e379c7138d67026e2522992c2890cda19bc339932706e94c8e336867303160b441ba5283815202bc94153218c524c8297ac0ad0bd138a697a828925564a7497c932300324aa496492951c521a6c10d930d1aba35540278d4f02622522991d32526464a5602f818b25294c8e94e932525524b2414492ab25f24bd413a805b1c521a6c10d8d5d1aaa252409c8d8b0cbe0bec1bb92db8cda19bc96d85e89c5335a47148de9043604dc4b2469b851219b433781b926461a6a992c2890cda19bc9929327817a17a2992c02d05124aac97c92f504ea016c336866f0ce60dc41bb81ed261a21e49449323887a17a297ac289255619c4336867302ce0dd4168816125e94c8614f9300a5eb4bd46ef81691bc14c7e09280e501be36ca98ec0a3255e1c1a382c7df0e094c6e338866f1d1e48547455319810e0a04339866f0482091412381b10d354c5e0c092ab070a02ac0d2531581464c4e968928ca6231f3c37d530f9bd237046b4813302494c3610b821b1ac54c2e0c582d126094c2637693078f9e1aba982c05f02594c0e338866f1b0248546be52f380b6086c9795301856a490c18352ff8fe61cca97ec3a108754bee05e8374a5f3034c0678d5ca5ef18a415a92570ca54bd60b581711c114b5e38392d705254bce01b806e8d731f8435c5287a50e0a4a978c2bd251947962ff867b23ca1f0a354c6a90d114b9e76e92e71de54bbe2c9929f8bfe4a7c3ce52ed8fc21c1a968d2d10df54b9e22892e68eb7028c04786a18d821f7c35b4695943e28dc0f18aac800f1bdc37e86950d421aac3ad8006a5d71b140514007800e01ca3acc7cf0eb14ba602d805d1cdd4b9e338866d0a954b960168244a5c7016c339866f040a4a340d88e8305020912945c08525154b8690a8ee4a5bf386490a8e1aa5bb01bc0018124a5b710f414a52d9811a0a4435c92d78fc21c5a967d2cf01454b563e786d6a5a71b5c968c7cf0d894b3e36386d902490a5605186c9052a1c6e350871aa59b4b2c71181791bbd4b2e0b881751c0d001e00383e8a59301f403f8e0ea58f035c0678d84a58b020c94146d58fbe1b52961c0590072033409b92c180de028c942d2850d551b963df86e4a4f319f4339866d0152036493c52bf857a0ddc95d469b84ea016c339866d01464a2436283770d360db437d82bd04094a8695086f6a57b05c409252bb8522484410252b98fbe1bda95bc7e10dc14ad60e18244a56711342a547578fbe1d5a958c44100ba05d405186c10d2a1dac294845aa55f1f8436152ad8dd2067294dd29b0d914a0630b860b00be01841749280a55719cc3368181070a0dc2954c18724d54a9e0258096a54b049403792a38daa4a863ef86aa8d9f1f84367529f8fe61f0a94ec6730cde07de04381f6a3f702248fd529b840a4a6635086fca52f1fd43d9c7e70f654a561688126a5271bf405186a10d914a2e3398671251507de140824083df07bc00d81f6a52319cc33682d1070a0db2947c6730ce205860428160a51b06e4102528b81e60592944c291250f028c38a92858fbe1b02941c049012d4a06339866d016a02dc1ba527f8ce619b405480ab06e949f624e8110a4f7018414281c1041d49e61c88370a4ef18cc3439275a3ae1942939c063073e0fba938c01d006207b2937c63b24db1a1c354c7f10d521f8e3f1867aa4d719cc3389269810a05928ecc4510a950dbe31991d886db0dbc05d836ca4cf19cc337866d051217a4932c0bd06e11cc631783c7093d1a9e3538730a4c70c1c39986a90fa2194a921d2430e6549860e581cd0c3d497e10090868d4b1a943ed525d8c5e1a0292dc6350ca149663198722a4af1f4c92ac7e70e41494e34a876b08b9494632083e30969493e0c78371249b02fc2a4524b8c9218ac1778660a49318fc3445247832e0df2395c7f30e551c8e33286888d471c8c1be86a30e8d49163f892438fe61c7a920c2b7240319ec9008722a47f047c16447c78f8e17fa3bbc7d70eed1b7e35286dea47b01b42678f32a4770f8c0368f848f0f1fcc3c352398d461cbc16452378ee61dfe3f9877ea46b19cc18f8321055a08fa919d22f0c3d48c63eb8722a45f00b40178586a45b0744141823ea45719142659229823e12da913c27f047d48961e78432a44710ac21952218aba487e3ea87d70f29487631384c108ce123290dc1c304be08f290cc45123e1485e1aa831ea42b022422583a7085d484e085802d03e5484637b87df0e290c8e33983290645483e3398322a41b02a40568542a41719b4904c32b0d01481e05680bd034d0fae03183ea8db31efc36c52058c4a166c901c67b0f4248063eb87e8a3ff07140e3861ea3fb018c22583eaa3f7113421751f98c8e15028fbc455018147d6078847ca3e7418480584ab20b547c60c18542821b03ac08641af814e02d40d541a9835e02a40d451ef8c56191c33051ed817606aa8f5c7df0ed515166c085071b1d15062a280bd0a8147a633d837b0fca1f9c3a251e78cf61e1c8f2c7f30fc5478e1418240a3c3188c329859323bf1f4c3cfc7e70f3d477630a91db8c0e1a028ecc6530d0e475e3e891d58fe61fc232ac6230c6e134432a51d381f6057a8e8c6230c7219528e7c47508ee00ca8e6c6230caa17c415a51cb8cd60a941988304a393072413f8214a38f1484334852908da142a328c6230ca1) (ReplayFast.packedGroup 6 0x1e443864d9b80d2086410d8d9b04e209e4715c66f0ce639047418dc5810e4ad26cdc0690436193c33e8d9b1c5604f409b8dc51bda3b2c73d51eb81d6379a095c05f0255379e02f818d0251366e10c821b1c82366c74d838505f5366e6f38dc5026637b49458e1105f60bdc1bb82bd01c20cbc33786731b36377c04381c31c4f0a0c1224d9b82e601f46cd4de7865e185c30582f705da36fe02f80eb1b7d1d4e3e787528eb707bc0f981c304d501a60348e670eb63b2c6f38137262e389a765c0eb25291d6e0348e670c9e19f43ad80eb1bc239ee1c682fa9bc3017c6dfc17f02511d6e30b860b05da0bda034ce6700ca01a4036864f00ae36fc6f08141026604f473d8de71c4e4a2c9488e0d1cd601f40b98ecb05f60bdc1bb82bd1cc6087413b8e390eb63ac472f83011b370d1c0a887410f221b9a3adce0d00fa366c8f5875b1ced47ae311866d0ce62a1c52b882f24ae4cc2765cdbf028239ec0368ecb23d51d6e2098e6f08821d6a350c6a1014547ae516841508753b2e6df81331bce4a2c706813d1c4e4a44735817300fa050473d806900da015c3398e63043a09dc71c82fb05ee0ddc15e8eb11cbe0c045d8834708261d0473b8e6f0f2211043644eb1809609840e181ec9c171b0c0514e09814611848f586c09bc3038406f8e0d2516379a6efce8306023a6a6dac0870c0536ce710837e98c34c240cd4c4598c23112344c1370d1136c632782f699a7015c0628cd29a6f193c17d4cd3811a01c44f7d3070d75275e180822a8a1b148423685290a1926de2948d22935b01fc115421f905e087c38087d8905f188c69b4733851a0dfa2a3c33706f50d161a2932f0a8d1c8633e826e8c0719bc33987208a8f0d1494580850ce219cc3018547027a04dc9408db08c070d1441781890c060ddc94586710cda19bc4f789d7136e1ccc4d68e068e6719cc1a280850ce21ccc06e81628e671ccc15e8688936f19c433789d70cda27bc71a89ad8a5615ac4ee482fa51e0d1239ac7e70e691a2602b80cd02d6066c09292d50dd9180e1a2933b0cde180c76589b70d120dec10e928513251a263378673135a19b44f786630e8a1d2c3f3874d0e6a1fec18385f1267e1a22301d28b0a8e04f409b92a91b61151e9458de102664aa46da43458e664cec33e8e11068a38246ac821b1c26383416782d31c2a0e346ef81371d950d166ac933b1c22384c301865f0e66086c70682d31bbe19c433683450a8213dc7118413096238621a2d33b0a8e01b470883451b660874705804f0ce219b43378565022a388c2738ce50a66334a2a3ce112676087470583451b66013c10d8e0d0382384c0f985a11c2e00ec3998eb11c2a0b4c6ef817704ee015c338866d0cde27bc41789d70a66388c0c185650a8d180e708933b043a382c1a28db3009e086c70681c103e616843018615093e045298fc65f05f54c063b887430d7d3b2e336866f0ce63b2a931c04f02153ac61678eb0868b384c1a28d589c431f543a343459c420d14399866d0cde19cc5dc8c091786264c19b81331c2a0b446ef4e219c263564931834505f64a140a08e20a50b198c336866f0ce627bc4d689b7066e4c82931d33b1ab208747084ecb93de26b419b89b69c43197c7104345868a3562390c1c904fe09121a2c7331c260bbc07f8d39267619b433786731d9627bc4d6882f132627b41a287e70fa634da1a2c29f00ae34e439982bd2676198c3908735056a0c1c18581d703b608641a18345045a383438482d30f9e377c36b931e9d9704cc6ef82d31d63383410d8e109c6728e44cfc95f020a2a42399c66d0cde1ccc4cf8e3306822af2719c66f149d1a7e3c8869e9a7f194c68bc67b0fa61f9c3f247018f821c022a3c6710cda151c21e84511c3a386406883ff01464a140384c6198c237840a18d5498c304ec09c8d5c988b380c71981371b152d5e02f80eb02551a96352877a8e671ccc4cfc66f0ce62982399c6630cde345c39981d526422eaa399c7330cda19cc68b899f030e0dd4140866f267619f4331826717562d5c314829f03b64c024cfc2890ce219bc622866d18c219cc1ba818f0a66388a399ceb10cde345c5d58d3f267a19bc68b866d18c2198c14f83070e661fcc38f87d1056e34dc62f865f133e04d47654d378c66194a3c4c7e70f11345e69b863f054a4cec33183070e6e1cec3eb874d0e5e1fec16382010cc64924338866f0a66345a69bc2a50cc619b433793411a6e188c31c9262a6830a94337866d181218a4337866d2676198c33983070e661fcc38f93411d62384c0c38375050a30247338e97042e0ad29a0c6030cda19bc30a8c0913de0adc07f81051a0e197c250533f8ce219b433789ef0a66275a3eac7d70fa91b2636480a2a67b38549458df4a67719bc50347758fce1dd299cc62902620ada99bc629053e0ada99ad28d06760a5a999c63d0a5a1a22998c29f05694cbe0be928ea517061494552a9810a19c4339928181da058a742c0d925891fc63f987f124b138a6311829f24c537c67148df113e2399c10d8d708a8b15146ac4df18ce60a24336932f06ea38a4940929d0cde0b6c2f4820f087a115401692a925924b34336867306ea0b6c1b883771be201647428ebb04e6035c14a532f851219b43379326a65b09cc13a8e5ea65711542a353299d2612c474553258736004a714ce290512)) (q (ReplayFast.packedGroup 6 0x28c1cd9342a6bf0ffc03e80571b834a043444d9f815a01f402b8e831d0e397c13b821b01461b043ef86ab0e2a01cc1498035006e091c6cf92c51b814d762298edca6b711547795343a6861b0a9acc54b269d4d560418089086d4d4e2298eb2a6a319c43368673191a14b4641400f81461b0c3f086e10e0e1d94007534f82e605d476642098412028a9a6c2792519003e007841ca6971dac23053478fc21d92970c6710cde110c21f92e0a68b015c05186c10fbe1aac039800525254d0e3f0876508394cfe336866f264b0a242f44ed585b60dd237bc6710cde10be044842e8727022c21b4127811219c4337844d085e0e841c9802f004a09ec03e8c4900ae39dc7538ed50372086c01d83fb00e61aac3ef86930dee004c94680e5057a049c6ff5315880a116a96ed309033d4a9e336866f050e17a2929c4411d21007e72d801ea4230b0c36d4eeb84ee09f47314ed78cda19bc768c2830bd1396e338866d189238c622a854a9b37015c05186c10fbe1dac1ff845c9a8b033c0688ea6829f38c4217414b80ae4a3410d8ea2803f19c4337814f003e022490a844f085e3b941d08ed700760fec0a58ef29a874c1c384414b80fa015c06884411b3609c414382891d5a39fc766821b02e638d200fc14f1dd614042848d45003e01f402b86631de6034421f814b04e20a1c14482831d5a39fc7668e93043606e40b980a30d861b143f087cf0e0e1bec943822f251a09342df92dc8297052c6cd45058436389a0a5c14f1dd63bcc05984531dca0e6c1ff85051d9a052c7498d4326b24b2a713d2112519350e1ff814f1dd6034403e80571a8609cc7564d43887e1a220a5cc490cda19cc1ba82bd1de6034403e80570cde180c1228e7f0362070c72d8219007201cc35587df0d26004c0a593148a0b053c2298ee507fe02cc21f80d100fa015c0b985051d2609ec344c0a324a61b02282c0570cde19cc30182451cfe070c13e934d1cb5053e0a7828904e214149ad93448a0b053c1438271017e02c427f85050a0e05d400f807d00ae19c433786891a86485421783a11c4e39dc7538edd1daa086c067844900760fec71ad34b0145389e0ba807d00ae0344221935501463b44360840524a5350e02b86631a863b9c7518e7301a2110c0dc821b01464a4c36086c30d8a1f7c3f087cf0e2a1c1c37d8293045e08142eb857725b91a260a78283016e141c0ba8688829f19b433785e9029e141c229844f1db24d3c2589346829f19b43378eb7029e09ec2838175003e01f402b866d0cde3b9c068844301461b0c3f087070bd202cc05c8e34829f141c0ba807d0ce219bc0a78e2724f302242278025085d3ade22785e89c6b02b475b8e3504553ade0d881b9041e39ca71ac247086e025c02684329c4f141c0ba807d029e4d5c344ce272635053e77384431ca24d4200fc14d029e49e400f868905124c9476646899c0e31243368673264a3b341ba8371057a0ddc3448e3525563b02350c6a1011938c601280c0803f007c03e8e3104e20a247639353268938c633792a71c6137c61248df09c63007c2839279029e31243368673268e3b14144837506e20af41bb86891c624aac75b401f8a0e19c4337867306024d0c011801f004a02dc05c8245267d49e60a7814d24f24c94766828926b34c8c76053159de601f421f93591d2609e498a53599de610fc03e93191d594c9603e866f0ce60c0474980870c060a0c9ab82451cfe3bac0d881c304fa396c01c8ef300ae19b433780d1087e028c36185e90fc2114c34b93251dc949e602f934326b24d141448c492646141c338866f269e0224227842f01820e8493c843aa6b3017c9a1935904e20a249add3551d8d4d663378507269e4a9e22792a6a69f3b14144934ea5374a6c051534fa6463ada9a1c50706024d3c9a1828326a24d5e33980870cde0a0c12280310ce2113c21753518cda19bc76c84530bd14d3e180814d1c4f389c224850700fa3124338866f1ca20224227842f00620e8421d935101b24d5406082831d21394602b866f0ce63a3c77380870c060a0c0688e509c4f1124283807d0ce219bc339934f0112113c217803126a24d547138e90a6ab01f49a9c0d107fe4ac29a8c66f0ce609c413b82451d054d3e02b866f0ce638c47478ee7019a021c30182831ca309141ff8e73038609f4728934d8146086401c934b8d8a4c1c03953499b6a3a42365c6cb01454d1e70385071bf54d16338866f1d863b3490a85071d894d0e98d85071d254d062588dfa841b0af4106533f885e3a3a99ec5591c11106e983876e801f09ec180800f0022055420d822ea6771b040515321a50209dc74353178602156463452df8ce219bc223844925bd4b869708eeaa5bb0b1415f91e4a54f19b42f45293a526081a6d1c2491b464a9c7245211a4220a5a968c65f05e94ad63f38cb78f8a17fa608c6710cda19cc60883310676323260fc6710cda19cc60f8cb70682319a957c057043200e403752a5a60e1c6294ac6ed03394a4601a808ca50b04dc066821b04ea1b6a940c27b04e63a6a765c379052d312605e80bb1b351b6e02b86db0f221bf4102800d000a4a9236dc0570d661b6c96e4209a5a20822608c6710cda19cc624833718211cfe3df873e9cf7028c36087df0e2a0a5a6cdc66d0cde17a2034c0690436366c74b4e418026028c95786968e1b) (q (ReplayFast.packedGroup 6 0x152c0018ed71c1e06e41a285bd0b7e0204708821b019e34e402b86710cc619b4339800f1c464b7c94980a301ce1b143e786fb250e4a341148643057e323428184fd23c900360018c4900ae19c43378673016602e405f843d08aa114c6a2800f049a4a2c0b2802d01ba03b4122801f001a3a7c76c8df71b9a020409980a30d821b143ef87cf0d561b5c9798125041a39ba006c673017e02cc3388c49049a059401680b9041e003200fd28126423a0a006c673017e19bc0598671189209340b2802d048a03b406e928b000611540078d45087a015c775801f00fe028c36087df0d560fb40068ea31ce637ec14c8dce87db351473b8dff1bae3a9c14cc13325e5003621e8eeb000611540078d45001909360018455001e3514229843d1c22386c70e8e1904ee0032058cc49251d007e21e80bf0166015c00f8e5f1bd2020416180a325a64c3a04fc7570d55007e0018c490ce219bc3398e1b1d1e4b940b2400f82ee05ec703928b1c4500360408d9a80073514001800d0162003c337843d013e007c03e86710ce63a9c9538e7704361a6c57b8229163d003e0078ea6824f0de463340b1816200340018c490ce219bc76381271dba4854773844725cd049e006843d254e000c22284491dce049c779414b9822307a058c00d00d2494c98d84471cb63a4a034c43d1dad003e7488281001d00360068003189219b4339828906ea01a473b82db254e37fc9ae84b126b501a6058806904e63124336800d0ce604b61448375057a0dc41bb80e980ae1412034c00d051202c4001800f989219b43398375057a0dc41bb80570cde3a440438603253a091473b82470362086c13a92ba801b000c034807d00ae02c40078db52642028c36187e10e0e1b849a48ec70006007c03e86710ce60c044788155001a03841158247049609246eb8da91caa4a9c02780ad012d039e02b80a30d8a1f3c37d86c10fbe1c5410d933480d305cc763400f801e02c4001801f0ce219cc73b80691d8d003e05880030cde19cc73b8e911d8e09f40438283048a09040b981b1048e003a058cea70007000c2208e5b25c101a610d8e48801f01f402b80a30d8a1f3c37d801f04364a2410282bd1821000e0348c490cda19cc001828906ea003c95382cf26a5003e007933f189219b4339828906ea0af403e805708aa114c7378ee5043609d40ba931901464c4c745400f9d3e114c99f400380d2007c03e8057025a000c6da92a7264211542278453269e3b64761800f1d15000e034812d189219c4336814b26b201a4096814b00fa015c336866f000639ac76b821b04ea3a1c2f480b101564a1c123824b1b45000e034812d003e01f402b86710cc619b4337867304ee028c36086c30fbe1f8435586e10e0e0a641808c89191a000c0aa8405001a03a4073822b049a092464385770c76169c3d487ab0fe61f9c3ce87c50b2a17fc6428d3b0b42350214cc069025a09dc0a58ed71d161abc03183f5080a0fb41cf8e888297007c03e80570cde19cc05980bf08aa114c9a78e6f1d8609f410d80a30d821b143ef87cf0e2a1bec9438297048e304412082bd251a3a2a096c01f00fa015c33886630cda19bc3398e9b1d3e34f40b9921508a63b5c75192a71d06377c7758c89191a028c2df8c870d8618ec3f085a70dc21eac0aa87e701d2039c65b4069829619b4337932502964a9c62486710cda4d640a583ff00fa312402b866d0cde0a6494080a30d821b0c36287df0fc21f3c35586e10df61c6400183011cd6086c9468077057a17a405b811f025a37d2001c01f00fa015c338867318e60554001807300e216dc0348c8a8e3301f402b928101461b0c3f086e1044e007c62486710ce6377c476815501ba0394971429985321c6477582751cd51c6614c814b07fe19b43378ed10d5f01f402b80a30d8a1f3c37d86c30fc21b8436087df0e2a1aac00f8e5f1d0e086c0398003000a05541028331052d0a6674d8e8326ae39420a5c14b017e3124336867308aa0a649a78ed525950a662278455029636d405f8c490cda19cc14c837106ea0ddc16782db0d5e1c641398d9e8e33367c76087192681367e75684b11bd91abe1ec93291bd10a661ff807d00ae3704227814b1b6a007c03e80571d0e3a0c74782772685052e05f8c4900ae19b43398455029602740ba934f1cfe3ab41b8837504360ddc15e82991c4e3a4a14cc0bf016619bc3398245048206c412392ba8297115405f807d1892015c33686731b3e0dd415e814b1cfe3ab410d827501464c4c715414b8532089c0a5932d04f2398a0a5c299189219b405f86731b3e0dd415e837106ee113c03e805701461b143e786fb0d5e1c640a58e728e3301f402b80a30d861f843b286c10fbe1dac1ff801f0736108496d822908c215349a846af817e3a5c25893231bd90a6633980bf189219b46cf837106ee02cc1ff807d00ae19bc73d8245048200b40e182471c564d7c13a8e390072087403986af0f9e1c6414c535f8172312425892e3825237b2715c66f017e02cc3398c490cda0dc41bb8e7b0482091c02b80a30d8a1f3c37d92db189219b405f867306ea0af40598e631c5608649714e7b80ae3a0c72f8275043639ea724c30115ed367e22780bf01660ffc03e80570cde19cc9af8d9f048a070c7288e6b1d36392413a821b007238d2728c01f00fa015c7758e512687) (ReplayFast.packedGroup 6 0x199c2e045118cd21442285c6690a15165e31285968b3318942cc420580b60812116c07f0459054e03e815282ab01f40aa43e980ba0fa2046c07b0119107e040841e8417016c105420780b6081a092c05902491076040841c811f01ec04742b98c520ae215bc629056d0aee31482ba8923189c24844958c4e1252249c6270925123e313848e856b18a415a422f80fe08ba210c0810841194e31186528d0b199434243058cd60c12287c6690a1d0c2e335830a861319ac18443078cd60c1a32bc6230cad1236313848c8d0f1994343459b8c4a166a2c8c6250b21164e31285928f6f1f5c3e347ad8fae1eb23c1c7d70f051d763eb875c8e5f1f5c39747a18fae1e823ccc7e70f991c3e3f3870e8d331f3c34c46f38f9e1bca368c7cf0da11d8e3ef933a8d271f7c349474d8fbe1d8a3a5c74d0e951cee3a6873a8e531d3439447138e9a1c4a381c74d0e051e5e3cc87968f0b1e643c2477b8f321dea3b0c7990ec11ec63e087b68f5f1f043d7475f8f821d7a3d1c7c10f451ea63f987ba8f231fcc3d847718fe61ea23a1c7430ee11d563a187548deb1e4437a46ef8f7e1bba2edc7e10bb51a5e3f086968ea31f843a846f18fc21bc233dc7ef0cf51f963f6867a8f9b1f9433d47cb8fd619ea3e4c7e90cf517fe3e685fe8f871f2c2ff47bd8f9217fa3ddc7c30bfd176e3dd85da8d3b1ef42ed40138d3a004a34cc69900251a5e34b80128d271a4c0094765819a015c3b24d6d860205cc13d83469ad30a042ee83550489359e02d934c9ac7039402c92bc82a305a40a84d5d8c524cc2286c6690a19356633293329aab021c9164d4f810e489a6a3c08724350856030821484230184108421380c2084a122c087048908f6043823c847f021c11f4241810e0902121c08704850c7e339831e8d2319b434844a18c5e128228dc6710a35174e33785d28a3b19c428e451f8ce2147a28cc6710a3104be02f812e812f020c04b412980be04a22d1c62d0b45129631784a4893f18bc24f44a38c5e128a330c62b0cc10c963398324864319cc190431d8ce60c726a2c08523a5057e042815e82bb02140ae4163810a058a1f7c06307dd0fc603183f09a83000c9814d3d874e47f269dc061239134e60018d8e996f000c6c54c8380063612633c0031b0131860018d7c983f000c6bc4c11800635a258fc0031acd23c60018d6291db000c6ae47c5800635523b4c0031a9d1d96630806e82a301f407081508eaf160c0194741819e4bca38cc32b04cd1c1e4cf8bb88dfb05fc98246fb84ee034c1bc82908dc3085c14946d783060692369c76b08bd1b1e024810a8d8b060c2b281a687e7018c1f946c38306152a360c65f09ed1abe2b2869f8306152234dc5650351185e3c887408c071d0c3b4400f801e16f20a5c07b0192094401f808c8147004c34f86fc801f003c99780031aea000c6c086031b6a007c33e838d001e020494580031ada4be46aa8d5d00b205dc1bc92a91a9e037c098928f0312363c22380a30d821b143ef87cf0dd21b5c0cf8125057a14a40a54603801e4a2c30b860b05da19f41c682f08b7f037c09881248b7b000c6b845958ab6116a282c1e123c1003e00784fc80d3060c2b3400f801e01a4107801b1b6a10dc06c80830cfa083c0e08267012d083e143812780c2083a007c1271d8a01a46da92c9001e38bc0b48e9b01a636d400f85051d86017405186c30fc21d941cd92a708aa3b34283841c849b02a4056854a824f01a433e838d1b6a09340934545a63a08ba282c453254d140604391e280d301a427ec0031ab101a603483ed800635d214cc5090a024792096c0d9034901a6034866f025a0a0c336932680d319f4337812d010e0a0c3398241048a070c137829901b2008c775817300fa01a4060845325d20d1433982830cde021c12281c30482091c0018d67258e4c349434345800635b214cc12d0cde021c1418673048209140e182471dd605cc03e800300d235b40018d671aba4be4986805b06f24a22096c66d0cde04b4115c0bb264d04b6001812d1b01059636380a2824f000c33886731ad235b46ae85450602049a096ceeb02e601f40018d671b0a35a46b6805b01ae10fc18081b901461b0c3f087070456091c12582491a8e358c041804b025a036404b412d860219c43368e310ad6000c33886730a8a363c6c28d5d0ab2320a04eca3f06762952006c0031aba03546c24003816200341f680b1000502663df86d28007059404c809d001a000c62480570cda19bc3398e0d1c22086c0968087253a0a04122824706e20dd40d892be825b000c0b28099013a0034624866d0ce604b4707416598924a3c624800d068a02c414c80031c1a384413a816485333124947800d05320fb662483458cda19cc1428375059e000c70942999a8a312414c928f0006383413a8e10853302c40018e111c36383414c843f1c390a6610d80031c3602040068c4900ae19b433980a326321b1470787cf05121bec9788374849b1154953400f887a4a9a006c003001a02c470a400d801a003c106c44f254d003e338800d00063124336820d2566003a106c00d1dd605963378671242a000c6248057089e4d5c37b802f074249ac70b8e111c323834964803b07f6033c10d80730d561f7c36080a308823872073c2470525003600692a7001a02c47758003189219c43368e1b1c1a)))) (q (q (ReplayFast.packedGroup 6 0x4f5e0f181dd10f93fee811902709563fea9eac061024e00a406053d38fa61e7c2c853d18ce60c9c34053cf89d61cc2969c3b725a612442fc85fd0b324e9c15b52d38ef21df43d1872925a54f362fd82b8a7970edc9c9c5750b2117be2f785f127254f2632583590d214f1e0c0932e9a8f351c71153c5885610e296bd2d70b814f0e290852b0a154f062ec81dd051a09729dfc33b06f94e7e314939ea77b3dac8a383fb22914eee01a86a0a77307742cd53b78562187a998d3310abd4ed62db84f0a7671dec24653b18fa6495499b53af856e4eb639487dd0ca1005e0418017010e00a40f9826ca757139c24f53a98b264e9e3d18724a7030cac9c053a5853a0ada9d1c62306820dba9d0c3870d014e7e9008d5ca73b18b4340539b8fa649546ae53998aea164a9cbc089010a14dc28e538d89ae2166234848e90870224042938c90232044421810510b148fe322923ea72b119c262848ea727123c9c8c2b7271f1ca43be538d88e6147a9c5c017005207b29c4c083010e09b29c3c32b0106005c043802924163a9c13653858f961e8c2c853838f62170a90bd2170b854e06041808704d54df631c937ca47348e43fb537f8d4e0b229bbc72926ed4df616486510d4f1a9c3ee537b8d4a123a946d28d0f914de63cf87990be6164a9bbc7dd0ca54dd613f93738392049a9b8c5ed0bf212d2937c6650bae49ba0e8c1cf03a2187a9b7d1c7099214a43c487930abd4db603f82730d914dae0e08126a6d3016c0d98692a6cf02042238762a37b033c068911ca1ff43fc2aa855b220143fe8de855921fd4d960c3831902b94d8e31d8686a6c30604060535fa33210148d4535da08e1014821535b88a60fc29acc1c304794d4e1c2917a8fe31fc43e8534fa3be194a9a6c5750b314d2699780c1010a483a9a0cfc502763eaa99fc2f10cc14cee06c8fc2a13f1024202909ea66b013c088533388361172998c7970fc937d60228df4a65f021c14080c0a65b0a1410a40e581be03947d6532981f249a2993c6970d594c8e2d081f2a643014c019531d86564c6e049826a845b09cc0da824904594c660c280f3025d4c560c3831905020daa3cac5250aba1e4c3ca87750faa123c2f78650a627170c197822706394c3e9188746a61b0d3c153831c87170cbc1c553038402451297ec5730b254bce23384bf091d4bc63b8879ca5cf15cc977411581da0572087c1150032043a972c32f1ab14b8e1e384a4a5c311cc39852df85020dca96dc473093d351e1418d46a5b313a496152d78b221e843da52d385724b2e2fd8598a59314842af52c388e6128295fc5d5239114462998510a57b11cc25152bb866e0c22958c66f0d014ab623992a9879e128a953c52d0992157a950c7cb0f62171a94ec3cf0b454a4e39b9231266d4a4611b8322a51f10ac28c528d8eee123a944c5d70b8d4a163198650a50311cc28c527786521a0276cc5231db1494e2f280c0a49338841be522d8e26096a913c30d0d01486e2618eeaa42f1ec43e55213865e0df28fec67b0bd619428fbc2370639478e14f830aa3a7070c11f51c9810201fc76e4ef38faa1ed2775cd170ca13b9e772878a8717064c1c54ee58faa194276ec5750b8d3b66234850e9daf020c06c80c09dab00640f64ecd873e103c1f54ecb8b523b1e3d787bc869b0c041a64ec5a5fa10ba756c04f03e5027e1f4809f00e53a9e31681f29d4709dc1bc86c90c2e0d1a74fc03b07f60fa404f80709d370614079815c8a2b14546a24e978c3e47fc019857f03e93a4e0bb82c302493a460768e8f82fa057207dc15d02c203ec28c4e8b8d5601ca744c18b02511d5e2c287569d0f00bc1f94e838b0e187a1d5c3ab0752187a2a2c07f04f60c042a24e7f9bee0c1273dd311040939de0d992af1ce74a841024e6f88861d8a735c05f03160302731c02d0215395601a84051ca9397e29087c89cb702ec0d24e559aea01c21a9c353018138a60c78e289ca3177c0604e49833a023c35c86ea9c730e5434b4e2f874a0f5a715c45107e538a614491f69c4f11441f84e238afa174a368c6d10d7538761cf8e1988a20faa70bc29f0609385601881f29c270ad492a874506f5384613286809c1b0af41794e078cbe13d26ffc62b0d0137ee3b192ac9bef1cec2ff4df5891204226f6c247012d37a6144836a802702640094ddf873e0fca6ebd30700e5373e1cf83ea9b9b1ea438f4dc186ee06b26dac04b01b2099404b4da98d1e0a241b94da3a40616626cfc5a107ad1f0e3c287c29b37062c9824d8f85fa0ddc1b54d8b8b4207ba6a1cd4300e50e961d283a30c3d36160ba87629b0306040d24d7d8e561c7a3f9c273049206d496b822c8193032401f82510fe535e607581289aeb1ab435c808e9ae3104c1f84d63826e358a669c3f509ed0bae017812885c70b8c30882ea8e171c2c39f834693af01f495847f380f64b62350c07b0d411fbe02d92928413016c10446a98cca1aa23f6c6391c5103a613a80e8800f017400347eb82d64b0a3f4c07f13ad1f9e06893148fc309dc76547df80f6334a1b7c66506dd1f5e02792128b7f05ac2df47cf82d64a123e6c07b25211f1e02781ec8f83199493b47bf8cca49223ddc673242d01ce02b807280df015c037407580ae01d2038c05700e101de02b80768b93199c2e445c58cce17122e3c6670b8d170e33385c28b83) (q (ReplayFast.packedGroup 6 0x11661fa879b28f213bc012801507ea51e41eb85a107fe0ff422b845929023d8c871868f00c23dcc0d9805f1e6601547c98177058609f47bf821710024a6aa3cc3fd017202d4a0894810a864b0ca3bc021002a042aa35c7d328a7495415a542f83c235729d8d3b10cad508e0f185d90b3550461fa94058f3613da43fc0b5014e06b4a1e46d1811e1b44084479b816a029c3cd887f280a197ca3583f5285e06b4a0883ff07ee3e0c24e943d2841504632f806300c24524a1188130b62502ca08542f87ea018c012801528a650bc7c2545387ea009400a83ff07ee514aa3ad44f1f09516e3cf87808f271dd43c985250abd027e0088005013d501643f865f11be21fc03180150046501427585b110265084415881703e6078489153b98bb24ee21c8c32b07215016a0288df0f3616dc0318025002a2084a17c3ff080a16c41eb9192a80b237c05c80b500c23dac7c6942f280a1522a29d4751f053c560318f1507fe10148284f1580c63c5c1fb8f14a87b017ca2948dfa8b621fc32f88df280a1e6c05c80b509d61524428943d07fe3e3246fc87f0cbe1e6ca2d88df28d60ffc202806300be424c8c98133093a4112a35c87f28b613ac42848df90fe516c27588df28d6235246fc87f0cbe018ca3588df07c63e12a35c11f10fe197c02f8f28a8b74ed443f544f87fe10148c9541787fe468a43fc5b110fe505ca358061002a008c0f9944f222608748a1544f843250d610d911e90ff21fca3b541d820a1252a0bc87f28d602d40539417035a3d442db9434a82f017c799924b283a492c0308f73002a008ca0b947890ff51ac3cd806100be0054011948128b6513c925887f1e663dcca0e85b128f307cc7b182171efd21fe925806300c2017c1ff94852146457c1c2942f236201b4161887ea89f02d4053806300c2005401181ad289e0ffca3f915f28f2204aa27c3f500c63e7ca1080b5014e06b47a880631f3e0f8ca27548580c601841ff947f290750bc8af548180c63ea41ff91c2a8ff018c02f83ff214604dc882547da55e1aac1018762a8f7119c24654798b6208640f99132a8ef16dc4434e13853a384aa3ac5b107ad41ce25590729d3f0e5474f547180c601847b79467a22208748a0545f80c601841fe84091edd505e2da9416a887085c10c8f7ea83f4e9c15a5407a54a0a4a853c0b500be42941618da923651e6ea0f879b28d6429a871c0b9016a1522853cfa51026005401190a70432501c89b50a78b6251c23cdc5b128ce517c17880b5014e06b48539459283e005401181f321c651aca3a8fa500c2017c10c8891110a21f4a21856120de1e4c3cd813324aa1d2c15b837d05360cbc176547580be41f47b1813721ad51ce10d8141203951be79381351e1d51ae2db946ca1c7005401181f321c651ac2658891117e078449950e380c2017c7b99087026e438aa33d45f283e018402f801500460bbca33946f1ee6421c2d881f32226450c10e941ca8e3205c4098061002a008c0f9882b03c2444aa35c06100be51aaa37c06300c2017c00a802328da16d40f9946f1026205c41581e120e612ac888546f802a008c0f9806100be132c46d8891117e24cc08f81e120e551ae7aa813b20e5519ea2f82ef28ce51aaa36d46d0996133c489546d9052131c4105459817202d4a2c546ba83e3e94a2f941f00be4294177941d0436460aa31c10b2585429ea0f90a7238922561f18894a14f017ca3190a6a8d31d441dc5467a85e132ca32c8db126a0804448542f902650bc40c546380c612ac8e0546180c6017c7d48f3509563e82a2fd41f28b6517602f8063235a468c2559098a8b702e405a866128b3191c2a454579f1604e47945453a8a2514c788805f28ab04c4794545380be3d1ca28d451026e04f47ff5451a02204cc835544f920e065c49a544d9e6204c478d544b8042005408854498ce21a02a23c1332129511609b90f8a87f017c79a94451ea5507ea0f80b9016a1524a1f544582623c7aa21c891032e2212a20c0b5014e069a91bc525246d50fe32f91aaa87b018c8d1543b86f650e63a587faa86f495415b5435922620840cb88fea86704dc09e9006a83f197ca0f5431834e0e32a17c201105950b6406819710bd50ae1aa9429864e0e32453c8171aba206a44ed3d71019224e449889d03b607844535427a71e4cdaa12c06100be0d8c15382eca83f16dca0f542380c6017c8498f85026e43c2a0fc0b5014e018c8cf941f035a504ca10c82d07c62082a0fcf8900c2453402f9095280a507410d9176a83b204c08f887ea83701847b5913f043a443aa0cc21b04324462a0bc8d504022452a0ac21b1025504e02f90951f1204dc87a541180c63e14a07c219224550360318f85043645caa05c0152813008c0f947c38c821f0c92854078b6207caa02c06100be0d64171523788ce500c91b922aa807041497947ef84ea1fba003c007040d500630c861d03a54ffe122823f054e4ff6194831ea7f7061409453f989922a8a9fbc45b1baf375c3b753f5817a02b40d653f3815a02ac34785e8a7e3141c0aa53ef81b2025a9f6c3af0c3d4fae00d810aa7d30f5402785a2a7cf065c9248656a7cb068c2b553e38f964f863d885c08f1b1ec43c653df9d8a10da9eec7910e3d4f6e09482eca61b0c9c98653d9946a256c0828a8ca7af20fc082885491274f5c44981db1181) (ReplayFast.packedGroup 6 0x17c842914101be017c0318061210a03443fe8055275a01bc35586d51bda454c13b81770ec610fc7f2843122b537b602f806300c242141c28d9f035e0af42b2812502f245826cfc38505e91bc60a8806300c24574a0a917c8ddb054403186cf1d9e1bb2367c06328e243ac0de94710d9e0542073c0a7002a039c04b46cf80c6017c83680df01fe521c03090df0e821ab437886cf0d7200dc084847f2206018403190df0436033c1fa80a7004a00542028d4d1b3e0f5c86985890366023c0f38ded1fad50360318061281a4522a50c54d294151c60a881bd027a20329d6d3ad00c651c4a51c219223552862ac929aa8db029c00a8261012d49f603f81b90d2d415605a8f3b814e069278ac0b500420c340ae415180c606f402f8f2f1f0a05440988f4b00c635ec376cc610dd702d405386ed0d0105460318f85016a029c0a886eb0ddb0e1c0d2415180c63e7478a854d1f0a06f47a580d502a21bae0318d7b18c21a020a8c06300be3cbc0b580df00c23dbc05b80b500aa067437686eb25aa4adc2df8e93057a3e3c1c0836b05fa0c340a88f3a8da300f406386d09e2b3c540de4f498c32128a3b0c6510ec2102a78ac06300be3cbc1fa946d1f3e13dc3cd8f9d1e2a51047a54f158262156441448bb80c63d247a783f71e9506f60de88bb1e29414613a86d29e2b51dc78a500784ea401a796c05f1e5a0fdc7984f159e2a3c6a817c05f202712c43e2500784f23dda78bc10b202506f678b8405037a018ca3b9056a00709440464f17837a22ec031947720a135263ec8656837b06f445d83fb0962017ca3b9002912b0fd4a10806d112922ee45d8021002a49f478b8d49037a017c25890069e2f35241ff81bd00be12c47834d49837a018c6a490571e2e15342ac944120253c5e0318f17205e017c80281790886034402a90550da540ee0d98204a05f0184031902f04ea40ea82ac06300f602047df843120a935266a488baa93f1ca415d549d9e2241141ff9046a937526c7c284072325526e20083f91f051a96352848ca933194c92b82b6a92f32dc6c38680a55702e405b80250dee4aac00748bba8ee018c45d949720b2102482b549788020ffc82e48bb80c622ec78b46a180c61a84a47d48f080252461ff91a8a91f4684a45c409233d3b3e76d84051d9d517e2ec81e3057644469d3859a9cef086473b4fe5a75a033c031806122223f9401c8251284b1f344f7806ea75b086ca3853718fe220ba350c0631f0a3e2c1fe8f8887c309d40d982510d4202341f086bb2622081a87dc2170fdd416e030827504e63d9a826d377274940c601280150c5e18b41eb46d38ec61b4a6f8cdf118213c7e325942490b3148c42c41bda8ee06f278cd3ad266d375687a83ff21e1353687d83ff21f9352624e944a99a717c415b47658fa649549d2446f80c601848af945f22b906f623781bd00c63c5c3b28d4c88df06f40318f1720ae102420280d11e2a0fd40318f1700be401482d90590aca404c09b90450cbe0184817883109ea1ff402a83cf105618dc32887d30fa21e7c3bf9371096a165c2378471007206cc99392ae837b06f43b28cd31a91374610d88909a930fec1ff8d4920a53536414806d112135266a4947f20493526030903104322242669c1bd08020ffc3b2805f20be411c82e865f0aca405406694331ba237540309031208e017c80380550ffa20c41f184af09660f7c32887d1291a24fc13e904d0f82522a0decf1f0eca0fd40de879b28da13dc78e41bd80c23c3402f8f071e2201546698f0909563c7478d8f1508820fdc06a865f07c612bc25981bd1a9224fc03d80811df210c478c4d4980c23c3413a8f0e927f05ac0b286c90dde4a64a4741bd9e3a3c4432f8d4d00c23c346a481b3037a5234785879d0fa216842cb8651127d523e0b5820b057a047c17c8377033d52360de81bb0f51504632887a90fa1334e2b288bb9e3a0ff478d47658a9a1d943cd84c728ee334c78e48898aea17542c9482d9062496c41647958cae10343b0c7610fb51d96a0888892536008ca46840129221e5432b87d30fb61f7492a87970e9615842ae85210eca0754a4982bb11764b6c45b476580c2523c3b250a78ae616423b2c0cd00c2017c8529163238a44dc09b816b00721d941bb90a706f6525613e9210a14f01848b1805f214a1f3c15e90a6a923523420083fb11124a6c3cd8061004646e4a4894938b423ab2a48c897291f44dc10c9162a91b131c94d8063237d522e3478832a07b495415d4889a536018c82b929b07f610048298889079e40f4a059024a07b40f40309031043200e482f805f200e1e6ca458377112e195c3ed87970ac250cc0b58764a91701848188275019e086402f9007016a06bc80a943302d61f3c90882bd1b524132444c40107ea0fec829806120621e6c6cf902504322222a44d19f29030fec8cb4d9f804a00546cf4889912e1e54444547f8b42502a94dd47f25361014204845907ea1e6c05c80b500c6017c27b9481214641642a18133258620c441186570a4a1a9490e547f816a029c0d380ff2536102422c83f50f3613dca3f88310c6e195c3e987d124aa1dfc40b82b70bfa12d2a43c06300be41b40999012a90b20043b154798c661a12a02c21910254a6e263806308b250447cf5259870a06b2871c33724b111661fb83ff07fa0fd422c94051f35))) (q (ReplayFast.packedGroup 6 0x1bae37586f3141a078450e46f383b6077451a46eb93e2280c0f189f28dd31ba465684c319791ba625f84c919651b0611b82668d43013404b446f898a132c2688cf4837b48240d2419f8c6a15cc9e9865282a3130c264891c81930a748f2406b80be01ac0a880c9033e10041ff90a4833f017c79983fd1e61051635d86f303cd03260a8882900be01ac0cf80c928fe3c8a064c05f02a220a479880c900d6197c0de8f2701ae11040308f25097a015402181b3042e204c44b880104ea0f8c1ed86370fde081c32886f90fa21f6c34b877f0dbe038c0a2816f096d067e02f8f2d07f60ffc84e415180d6018c0a8819f0d420fec1ff846f0d8235342b286e9237511be0a8806b07ea11ba374c4b100d51a860cf8151037a032435081310cbe1d041fa84f50c5e1bac45d446f8dd213da0cfc151097a03240de83b1033e197c237813110621e54414c89500d511be0a880c90cbe06f40cf882911b60ec425e846f081a1d7c3ec882c88df06f4035819f1052236c23748298192054432f819f097a01ac0de947f127e04cc6b08829243e20b26b0c13300c215942589165280a44e249fc151033e01aca20856509623e9a46fc52308d21232414c4bd105212c42b048db82663d3a3a0d2ab11d91ba6258879a8d8306f409886a180d60fd4a1041b5a4ea1a120cfc1bd036a04c4a5080d502d6067c22fc03d1c910e4e1e784f4833f06f40da813102a2032432f88310c4652843fe80d502d601ac22083ff097a037c02a83e307b612cc25786510fb21f443ee87010e960e4c22f80430d421b049b488df0dd209f41bd819e8d8301847b446a187ea05ac0989031016e018401186c1163e3bfc350868120b61d04131823c8d8306cc87d445f80c201547aa8d61291a3d6413a893e87271ff402a81d5102608948288220836b0fd40a880c90d820e4c03583f502a203240de81b520624aac37541b587fe06d402188da836b0ffc77d84311e9a0e6c1fa90310cbe110406f81b507c3489427a41b5810223b47a280d70a9a117c340876d281606d21c9c39301920fd48188d9f02a206f403580c907fe01847a18dd1019600f402a83cf1e8a502c7a0880d036609d410b900307c21aec08d8e7a9ba30fd47034d9f804a02e437b86ea8d4305ac02a86a10339237e06a816b08821a84967819f05860dea46dd47f1e8106d60308055268e1a5c20f85bb11b6237c0dc81b51ea9237e0308f6703663d5a46dc0b70046098c11f4741814e005419480968de307b42d146ed935a1c349b646cf857a4c52350c6e907be1d8a237c3fb07fe00dc06f806300c201546a690e108de3f6403d80c528fe43540d992af07b64c9a237c46f28fe4352237c06121c200dc02a81b308624424876808107364c9c3a0445988fa187a0a8c1bd02a204cc40641af8f3620c20a8c151095601aa0a8c151035e3d447d294a10ade20a20d7c15100d606f47d283f708823e6c23781af0d421b3c0bb84591f251b3e06f8055259e01ec0408f0508623e8a350c0d71efd11660b88f3f1e2a525a0d7c06b1f4a06bc06481bd01be0544220845900c23dcc05a82bd05863e4c6d48566835f032403581bd01be05447d2844108b206ba237c0611ee609d47bf445980c23dcc02a83851efe3e4c13a80d7058605dc3fe92ce83fb183c30e82ec82a306f406481311ea2361c65b93a1037a04c482a8f50819306f4064815103fa04cc09a8f8a83fb0544035805f1e52100484b4151837a0324035805f02a23ca41ff944682a306f407f80c9287a01ac1fa80b5014e04cc2588f8d0aca06b446f84f68193032402f8f2900d612c40a880c900d63e24350806100be3e342b284590f3624ec23788db05c60cbc0fe446f8f3624ec7c6805f1e5201847b582c31f0207f69b8868f127905460648f8900d611040de805f1e5201547a387fd02d60354a50815125aa16fc6fd80611ed607f4409415180be3ca40b5929481930324067806b07fe45da064c06b07fe018c03080c929124534957947f2249032635680c902a206f403583ff0d7200dc218808f1fd905460de806b07fe017c84a80df00c2453435686ab006e01548d2808107364da493e912522d651b421b40c980d60fec1ff919680d7018c0a8806b0192513c8cf40e7a7a20572064c1bd00be018c035909302a204cc0309149002a008c8cf80d101921aac957932322450326035815100be018c84986cf0192467c06880e70aca468c0bc844322e6018c030914900aa086c13a948481cf05440358063037a017c8498133233e0344030914900aa039c8d18179088645cca0682750e82521435540e780d6039c031917281cf0544031806b233e149c94d80611ba24522064c15100c6523c035c15100c601ac064917f081245f2064c06b037a054406780c902661bb4237821b04ea1d04359871b01cd1bb60648133019e00dc031846f0e821ab435c808f1fe610247fa40c980c6017c8518409214101ae1fa86ed206206f40a886cf00c6318402f865f28fe4eb4378813300d6423c83d80c91b3e3f3a064c05f00c601840999085006e06cc13a80c920060ddc35d93111c1a08126cfc0b5014e00540d29209012d1bc60a881bd0d9e018c376947f275a197c01b805f0de2034403786ab0daa37b4a0a908f01be3a4c9a9917b035e367c2b282bd230205e40924ded80c651fc32f803700c2) (q (ReplayFast.packedGroup 6 0x1194303860f0c3232ec11386810d22097c131832f0502091400d8cf122ca168c1d883c9176e123490e84bf17992ede3bc87730f624bfc2e485fb0aee0c145db5165844e189c6cbd15314691a961848cbb0a36456c51c86190c1e181c23284271b2e1a9273fc4ed0acd1a9633882270d021a4412f832f1cfe168c2d883b1154e2aec55a84bf0d4a496a73fc62714c22abc55a866b053e19042b98e7e9b4b0f242d14d978d220a048ee824504c6006c678c567087610541eb8cd58b6213d265dc51b0c0e19c493b4c91879610ea5dacab315462ac426a8bb51495323e6478cf31a0e341461e84c91769323e55e8c8f154d1d963b291d0991f2aec26a8bb5149d1df63be872927492ee692491d0976b35648eb91d0930f07ac2d14309930e0c224cdc7d5105d261e4cd8986935748c415b499b863219c419486810c021a448ad49958f6e1ed24c8c6230c4e2f824c3c56b02fa0574016891d8506091246dc17d01811fb63cc87d3105d0c6e314915315450c264c391730292108c338808906363a6c4c4899522ca26443f6862d0d020cac12f8d9706123b4411384190d22191c306864b0b460ec41e484ef19220bcc46d91e30e6e1ce43bb87b10b9215dc678921d19a9236e63c89ab11b62472184c227176a2ee45ec8bf5177e36945fb899b17f218cc19b83090e761fec343499b8c4e1a44318864b174a2fcc15291cb0aee119c6fb47ed88463b444ca8419044e05240448423131245948bd916b0d22192c4cd8c910c52454c6478d2118961fb465c4c91992234ac65d87ed189d45ae0448423131245944c9915a91b7236c26089bea2b7108c7685141820a2562459c06b116544260358850a0631254765d38f057537765ed8bdf0c4a454a6e9c62922a5261e18d8989132a261a6e4c66722122a326d6c1971295352e0e4827f0489266e1958d4a932b006c00c8245017605724c4c0ab01520914016815c930f26448b9843b06363a6c0a484230ce202248b289950c5a0f24340832b1b2e261c4c48da51da21a4432584ef05e6377448e89d1134e26c43f6899a9b4b3b444c9c6470d2126264c38d970112459474d814913123b424c8c0ed0225262634886470506192c12284ef005a044c6d24987945e365c04491651d363b443138bb90d22191c14186310c960914277802d02260bcc6e489931312259c4c38991054a15dc10084671d952656044842322ca45cc21d831b1d36109c33883d722d60cac6cb89951ba63b4431486910c8e0a0c318864b048a00b4089841505e637748a0891d133e4f644e886671b59377646d84c913a1374e21181491d3602248b2842707ae365c4ca8ed10d22191c141864b048a00b408984151b4b0bcc6d28dc989ae24726d2c951129a253c4b087ed86621fb24cac22708322ee44ca8bdb22b62f7a4caced10c4e2ee43488647050618c43258245118e00b4089841522820bcc9ec891d132636b44ca4d9782fa06aa6a5c26f038607ca18dd173084e19c404482470652056c18d8319046a1a046a580330876014c1374d4b8c02005402f806102260bb4031806100be015421d903107ea365c6a593d71b4936b62ea8eea9b4b018402f87df108a35cc6b282c31aa1352e6ee8dd31b9236f46a58443019605ec13e93ba9b2f36946d684b11b2d45ce211809322e545ee5f88bb922b62fd28bbc23302b203028b9c2630ce245ae044916521f743ec340516585024d940c38021018145865ed8bdf1772456e3129108a2a7199c884c5d52211450680b905d0ab24182247c48f0bfa0ada884c575254143fe33290fd8c663baa68bcd170cad43ee30090ed8d223b4280ac4bd202a15542ad90ff0912406280ad0152376155c87e50eb8c6618e45d74bc1978617545e04bb98cd6199c5dc50df89a613545e9505f8cca199c6044bc5978a2f0c5e08bc7250a15d477985c6a02b122482f85572029231e26a84d71329230646085d5118d428606893f6a13b138c9f3454582e615123f6c66b0fd91656068859488bf031c22f434d84f60d3283dc4531d0d03a606780e89ba3186c6e8505b8a4a500a828c523271940be0ba93f0a00717549e5451188da144272ac0cb1ca91fa613d87e88fc3034c3f047df806a1f7a1b7c62306dd35860e58d60905b10fc4164ff38baa4d327f6c0f327f51efe19d87be9b53063c6d44e1b8a4a4bca2dfc0590b7d1f3606287cc8f770c9c3dd4e0f80fa020470d807f26ae383a7f2c0b500c6318433880b90cda40bc2a58d388a2b062428a4d558b9a355277fc07b00fe21bc41e8eff10c93f661d084a29faf146c30e920e9f9f01f403f91e29f4711547b4c28301813d9e2288ecc9eab184418e4f4d83c6096a79fc4e70acd3cc63ea86529e5b070410a4effa392078c91687b89df70a9c1724ecf820a4e5243cc1e110f139ee27486609c931e842c94e0d9dce471a703c1dd0bb24bf26fdc79f0dfd37b6016801903e5374618f8325065235526cfc2870425358616682109a9f07041084d4d9de61942003c0cf000d24fe30e82e88df74a8c038409f84921bea003c09f000d2476a288f8a91b75144794945102723d1a3cac0350f2916562048594917706cc13e820483e3070c0f8489788e6146a44ac189022906d631981b4905b0e5c20e482986ea0dcc193920e8fdf07246a74795818a50923a0d4670436528a379c17f0259) (ReplayFast.packedGroup 6 0x456e2bb93e29faf18d432945998c4e1f243d085990ae62ad27aac62715722aac31a8ddc9e77078c6e4c29d056935a61d693ec9773527c33d4923864e37fa378c031003a1bc248fc5770b81217e19382a7069e0c7a378c3af07421bc242ac67308320ca401286791bfe21549dd93c718f2044c93b832f0c0e18b428d83191eaa217c48f8923124e235c2ba86391ad2170242fc525109a217c43988451b9215ac0c98bb890ab108c213802527a60ca4044915b1fae05649a68f3b10aa4d4a79dc5251e754d36339934d27f718b49044f3b8652022479d885f26a74d4c1568f5506394fde03588d48bdf4e9c15c448f8bde123a9f8c6271a2d4f9e1d78586a7a711ec0ad851aa797078497e53c78ce60d5463c53c38c221eea9ddc363275b192c348538d8c523baa3c9c52d0f26386a9aec4bf1a414cc62969330804b4d7c0124f558112113c9ae41c59eaa1a42012c1c5065200949c6818727594e36194938d063907161948025038a4eb6907938d8c1249da0e2c329038a057c0128ded04cd4dbe18e818702bd07160e2935f8c5a49da460d35303d2099a0e2c089004a108c1948fd702b24d3479d88c1038a21b43148863106a07849b641c58112009421183291fae05640ad842726a6099c0e2935ea6db199c2ba85d526af480c2c95349853a51aa79dc3290ad649dc304831d1e764d72460ca2f004a0ca49a48a390ce637fc4c8905f11822fc42ba85d50f96099c3d181d50b25230633983291bfe26449a4905f26ae233446088c921fb12fc87e5357804a0ca4044842708463f5c0ad815926ae4d7e18e935d85124c6a9abc329055a20fc9a9c033012a09aa9a6c423065219cc0449209263a181c304826704d6146c18e809502b20d44a0480c0a69319cc1948423004a022420c811318f20d9493b931b0c4221b443193238cce15d42ea93e2a6374c6c06052ff9f9e212a94dc0a925354bce99b82b7053a305296ac62f24ef19cc93b52afa4ae195a7ecc0890066042c7ec52ab817a0dca950c26108754a6e0af80ad005e10ba772c6331dc94a561958dfea4fb1ed43d09392a4eb128c922c0ed021548f6311862517fd48b61e3917701da128a90fc6710c5e49da8f1c06b123524660358918a39701ac47f491780d6245a8bbc3c722ed47263118629119145de08584a2862b056c11a91770066024c1e8843a84670ca411992790bc61a44217831506ce0e849a48093087546ee0c38370a32303fc15b517d853a0ae28bdc105056d36ce6d98650a2a7089c8a94edd8baa3b728b5c2fb1c8518fe31f833b0d0d4596017801d0221365e1d7842e84bf199c2bb8635256a365a012c02504be458648e803121f7113c2174ee78c66135477387f09337266c3fb50eda48a1a1a80ac2e71e630614079815e9bbb1354775448f8ca21f4c92a8775091d374ea3586568fdb19943f64dc9897a159a6cbc7d30ca535a679887b499a71e643e487d32462334c3294c099576135432887d30f123022683d1e70fe11e363c687f099e3197c7a34ceba6ba3c4265dc7b5191f48c415d4c7b8e3e0ad2604d1c715392fd608f923c978b04144b14025889e00925dad03d0fa51fc623493c28e73123425a83f70ab90c6e0d2856a832304144a84117a61e0dfa012cc7b04be10bc1d783ad004a18b476881170c221a349fe41178ce6045a012c23504be10bc00e81f30049045e30f83150d21044e339836718f1009620c825f0e7210bc01283a1005e00740898c7b0ce60ca46ff826f011208cc04980c1022e0ca4339856b0d024f1c3f84117865209bc0498235046619cc113811703264f1c9ff8c7905e606445da831b0c52454c54c936f15612ed65398abd176a3434627833b0a6646425daca9d26de2aea0c8ca3314624dbc51d4117844e045c0c8832f06ce0d845e28629176a37246838d0519d62f046794bb58c52323c8a98bb4978b26441138d9717d62fd46038c09178314ac9b84117846a0ca41198673044e045c0c593fd27fe31e414d8bc10c522f146e48a90978b18a45e28cf122a62a8c80a8ab1156632ec5254cf18c52454c5374bc594e62af45539015157632ec5274bc1932233c46ee8bc1178a40545194bc5a2a630045ff8cbb174d2f065e08bbf202a2f12678cbdf17862fd46038bab1812405465dc33b26f932069af8f8a98fb00740f94c7b86320ca433990fa98f31a44638c6010d011ce611a8329089e10bc017873918e235a47684c71a7fa184487647f18c124ff239cc31902be05f41c646a5a43e195a184d1e32486357212fc3090a361194303860f0c3232ec3528423084e19c420c825f22b517263f8865084bf352c11386810d220fcc12f8263065e0a04122801b19e22a448b08dd318f6168c1d883c90b6231c470b87390f6217242bb8a8e98e331e463e8c7115ea320432084df07c61d043b04df78aee37da63dc6290cce31ec8b28cf8a2c32f742bb864122c217242d187b507921eb45dbcbc907c6169a352c3090d4a2edc8ad4c998aee17222e3c7b70f6a171a5dbccbb0a361864307860708ca109c3388419176e089c340869104be098c1978281048a006c678916b0b460ec41e485b1193212fc8b9c4c30982335a64cc48d0ef21dcc3bd87b125fe1f6c2e48e170bda15dc3288c98a2d7189c8a9866714be2ab48b2c29f1c2e15dc3208df6976f106433884270a36))))) (q (q (q (ReplayFast.packedGroup 6 0xb0642a859927760b042e289950b662d3c5bd8c3d199a0a746dc85b11a0936e62668dd303b62c525a7d3bb169e285c6dc8a8e9de713d42b34db98bae10642bb86430b821ed491887ad1b92076c2d383e3160934061f184cd28292d3e20c8b4f1876309c2eb85770c822de61f185c10f6a1eb42d349958b32171416093bb10aa26545bd8cfb1a0230f40f18dc91b721c924cac629277619cc20c8667176e264c6ff830d0a361194779829d16f2175c5ef8cf90aee26525bcc66716ee2de42ea8575132b190c4ca4ef388322d3c5ef8c38976f10648a98bb686cf05641b3851b0c1e1a425efc5d70aea500a5dbcb7716fa2de42ea85751fae2e8677985c08f73078ca1245c5858216649dd885508322cf45ef8bdd1742175c2bb86430b821ed43d087ad0b8a2f6c2d98bb68b8b2f747038ad4858316649dd88550f7216cc1608a391442293c54184c10b8a16c455d45c5853a374c0ed8a068583189c9a993bb0832199c16085c5142629c4a438a408b8b4eec20c948f0b6217129f6c525149117162eb9497053a171455b85770c8652122e2c29d0bae199c31c94850aee2a0426093ed271a1f4c3ee852524aa1ecc3a58aa51b9217142b582492809521633386272909525e5288a4d148618d426c857707c65056a0a86508ee31dc43e8548f943e283c50a857707c6523c2d88a228583199c31393bb0832283451b8a27145a175c2bb864308ce0f8c26085c10f6a1e0c3d687b709720b042d7548f8c864fb4a0ac7d9281b1ebc2d347b98b324eec42a87b9147228845578ab5149e484e2ec81e30ae64ea46e447b9a6a64eec20c94150cce189ca4485d50aea17043da87a10f72284c5388a4103c6190c14e93231fe6120c3db47b98baa15d42e087b90e961ed43d087d50c4e4c8c292940d1436523c2b589930326484aa47ca1f1446283c3218652a913199c3138a1d155a292ca43c5d70aee190c14e94858b821ed43d892310f6e1f2c24282b6a8e315cca12c63523c126564ca85c0a78f0a7432187a89c7f4f1c9d24add968e2ff42ec81ef15ba07741468e3f23d14d365a1932326992d0e2ea85d716852ea631a8ba89eab13545f9459990aa10642cc94250c5a16cc9e88a79152a285c5488a2f14d2175c2d88a9328e22a2c2b3856b097a064c7aa5471883218cc26f86510fa61ecc48f8a8ea84b166442a8419145e285c5489153951a175c0f185750b2650945474f558bae18cc32887d30fba1ecc3a5837f0b8217142fd82491ba536e63d18e071629248e9d382ba8f0b1994319938c8b3316642d98db90b3216c449147398f2e1e143bd863d0e71248e49188550b3216cc20c8f5522a619e42928a7d15522a9c26c86330ca21f4c3d9891f1549454ea38915309b2135453e54718cca189c20c8abb2883288c2eb87cb0f62247c55b51538c6619443ed87970fa21dfc3e987750cca4e348a985d7154e1ce454151538c6619443ed87970fa21dfc3e987751436285439cc4670a5a1ce27aaca2515562afc55e85250cce175c7aa49238b3216cc82f89231b7333542b3492390aa283451c85d70c4e106451985250f961ec4a3648638efa386a2ccc8550ce6218c2cc94411b7237749f881e322a62aec4918a72a2a7176420c857522a551062b384bd08325104a388a3914422aec2ec81e31cfe2a0c4cf92d2a8e3159c25e856b0baa15d4a3894851cfe500c50a8949020a1bac96954858326288c0f188890f4e1d2ca3fc733141151c62ea946d0f6a1e843758888a8db247c51b544188322abc51a8a1d0bae4f64a2086eb0575510639287b1123e2ab29f8c6731446248c5094ddd8ce628ec4918a2a9b7329bc9ff8ab08b33218c42a8db9155e28e45538abd14422aec292866503c617642cc83b70b6e2a0a6dcc8551b721064a208ddd27e214940f1914105765214392546b8aea17542c98aa5284b1e743c8891ea7e3078c2ea86670c4e521a965c10512a537763139425143536e63138aa3143a14942eb8a350dd607bc9ec8db890c72154a3688631bba159c25e8abd14422abc332863303c617649f886510fa61e7c92a82bb056a122c9654ddd9bba2abaa23c1e326934d248e84ddd954e2af4510852509aa19942ec93f090c7108c42a808928fe37742b384bd28e2218aa01c1e322a7511c44448638ad629bc43194029bbb51fca3688551bba130c8a994890a4a2aac50d8a490c66078c14e946b0ca152262ea86670c4e1f2c3e487a30faa496c50f940d83c622228a9c6270832454c0f1936d0a4a29b48a0940ca90f1f2ca42c7a31111454e3138a1314364c342929152a8ff51b442a947f0ace15ac25e8193290a51c62ba85d50cae1f4c3cf9470a90b2acc50e86330ca21f743a58733140551fe6ee84c30baa199c9f885251556286c31981e30ca21f4c3cf92551fe6122c15d4ddd8cce189c5518ab3143a14946ee546da8da28e2a38c6eb0b2551b642a9415883228d45069467282a2222a33c5750baa511e3ce87910b8151063138a33284b149499154218a4a28caa0ac1dd13e536e615d87290cf6043c6dc5403864e4f449f29402a81b4c341138cbb1db950269c88ecea80718240d080c106a2500a669c5d519a550160c9837ea8070a0c18e53ff8c564f429f6c4d923a1377631985d71bb94f8e3149322a7c3190c3128d3ea78f4f843925353864e4f1a9a6c66717f6) (ReplayFast.packedGroup 6 0x11cc28d8ce90846109c160892327a602243a2891911811d163a286290cce1064a20474588e6146c211842727a602243a2887311811d1653a8473079e128c07f84190f1a2adc2bb86790e8a4eec71f8a508e8b2adc5118679157e3b9c24087450aa651fa3c6c3cf08e6128c5d0867901fe10645c8878d1976247c693478d83b62ca2160c923004a11cc28d93d3011210641608427084626ac3c683cf08e6128c07f849f097a19e428d862f187a340477387d30ca243f63198b6e9dcf49543d982bb123e287c0ed8a048f1b11cc3c688c0935711cc28d8ce9145a28dc2bb90fc8583248c33382c1135523061948315118126ae0128473079e128c07f849f097a188c773938d0f9217c44d54ee7804a0f3c239849f097a188c3e487d524b628da160c5d7004a11cc28d8ce90582287c50a8d078aee43ea680c673244e1a4261ec60d0c624a7432881d517692e862b58e8508752dbe31a8ab89247009423982c116de28ec61e86791562288c0f18923083211cc28d8159174211cc28d8ce909ed248e24f92c3076203fc4914c3d85822dbc51d862918792e862ba8ee696df341c33c802508e6146c6748419174234043e98b6f0cae384e26f84e312a534062ba8e12974311cc28d8ce914fe18dc55685771a012dbe8ad85670582341c8a9802508e6106428d867919d2456c24f83b1258603fc49181e3174213345b7515b897a2e862ba8ba10cad3fce0ed8b249247248c7f95153804a11cc28d8ce9145a28d42ba90fd946e43ee31a8d009dcf15ac0d280d908760ec496b4d078582341c012900308e6146c67486230cce1f2491887d50f42353477384bd093e0ec43758ff29a9b29fc6a684bd09be159c55150038baa175c50e4ee79fae1a548e64d4da71a473431a86949a0f0b0420c8b43146e199c311915a99d30f1c9168caf89462ede024843a96ef02b418d4851a7520aea3c6c01500d648b442842c1a43e0092119c473038b014c02784a2804b08cc54882c1176e265416081c50f1a2edc012823305822d3c5c7844f085e0eb41d783650c5210646748993065e18a43339323195e2ddc58885d7051a47a2674d32319fe32bc67c8c3916ee0cec9374bb7a3ca00925d5c91f252e4d8a1b2c62b0ce60a9c324861e838b0714227842f005e17a419380bb06a20a0c0af83208227175c3cc4025804a0b041b2878d004a08cc0898bb6971f2e3c54440258582341c1198a93175615d42ea80250832159c25e8d4d19d1384e3d985c099d308cc54a4bab84662a32012c2330f1a0b045d58024989f48849424c098b824a5ca3c4bc3854e0c925d5ca8908324f8c5c7c52115152b762ea934f2725009616082330f1a199c6748cff19fa33bc2908add0bae00945bb4add8c6613249c6478d846628ba240c91f252e2dfa119c2c109020d941198481038a4eec31382c1171e264c773832f0f1a044c56e8a731442293c3758a07051a384a56ecadd17852e3e24082c102262d3c1608481277608cc089878d1756189c5578b8f1a6a317c68c8b9b0ae6190c33484690bb203225c7c2c1090208cc0898637171e2aba5f5c5d90f312e3e9dd84190f1a302454e8d25171e400c6274bab97d62ff45a38c0718062eac801c6690bb24f82773c2c11dcd07161608113038908ce160823309023b9e0898b4e98f331e49c94d11876e400c63cd3b30f4908ce24082c104660d960898994846712049dd82c10832044c1b294150c4e08ca1b2d4150c4e10649a64233a6465222089c2c124f219cc044832924ee178c63c81130c020d94119931a838b0c9c1aa81c5089e17948a9842e9a1b106499147f1a4064e4a240c2c11a221204160878d0fe200944ca47f18582120420c8d0d157a19943c68627154e2a745108aaf0fe217648f34d11969e34361608481153a148c0124cd38e5250923c6c5230a4a3432240c2c1090226545a7841919a617543c68d110aea175431386eb28d6164c292879d21f643f2688c6271a223b9a3c6ca33147a28c43c6946c99a7199c3138aa315662a6450e852519a5120624091e58c5649da240c2c10902341e9af899489030b042408d07169d30f65118c3d156143f650c8c3d15313b9e5598c3d1449341e24082c10832341c2b384bd004a19e42918a99153e15d46a6c6331a9a17026dcc7a10e8d341e16080251703148c550448185821204a02899496ff18ec3424b7b853a5042244c1dd23c11206a0282c10832521468384810a46199c31384891b7217543f187870fe22aa2244c4690a46199c31386331dce2dfc2ea857516f61f243c291e509121e8487e4b7f9716175c26187848903120433c85251a1e2dfc685863303c615d48f04481953e199c3138633170217542ba8b7b0f921e1424087a10f6e122487ec2b31fe52e065c08d0b0bae13543c24d07a80643f45a186670c4e521c6838bf6a90f3b9c51950fda8062d0c333862717ca43f45f65485883234443139323156550962f882b4a82b148c2928a96a80b0b04a0280250a462a5aa02c5250049500e291852517c9344629185251a21123e082848ea2a700c411f50fb8f0e1fc2625c4d5189536e633386271a422e5c6898cd38bae341a5a7c44f169d30f60f1936c96f7199c3138cd2969f10bc762856b003a4fba4cac6f121f512569c884948fcb1ce43f2485583c22b422e2c52d0d09166632482ef05c9)) (q (ReplayFast.packedGroup 6 0x388432a54858c8a37346e4547f932650142a1414f8112053a8bdc29d22f521560f18854974307845d0485590aa2d2aa36c573256951ae2ba85c2991f078c647825aa8a70784a2947f18cce1fc2a31c7130f4d259e0ee8966a8a737249d39398a883078ca1dd41f273150962bb8b94a7071f2c2ba9382a61f491c98782b6a81308042d4540588aa264aa01c53d084614729f8c44d0a854f9e2278d69085d4db6312936ca72304149c853e380920442895c67322554f8626384cb13794f6e26084c5137d4f4e2708ccea79b03dc0954bab9756471a9e1d395096e04c42af50ff8c4643fa9d9c46d0a5248aa9c6c7ef26bf0b3c18e5221a442147a96fd20f25be0c7a9a7c02d006211f29a6c10528114c6e0568548a6271e643fa8684a2b70d548ad50518fb21ebc2d4474f820a4142247c4dd091d1a4e349874f0775486e31b921aa5af04144e251918bc6150a61ec66718793bae8c88729056a17dc2f88eea89af49e426b84db19ad33de67b84df19a14a5e62884d3186532b614e8639058d32866508caca1bf0a341bd4bcd979a2f4c5fb84d317c12f365e690df09be2f225e6cbcd09b22f62650c4df194130de61b84d9185549e64ef89c509a6274293ac423086549be0358820a47b47f418e5173a2e612fc709846f13a145ce8b9923ca48314b491b523d99ea133466352358c6648b631c863518b9489e09482e2975318e45d45221889a152290fc52d0a522fba68bc6231a2d0c8618f8321010e47f2909c085010e0c82902c45523e1480e26884cd137d47f615682af0065456e190808722b547a63149240a3cf4f0c7ec51cd8cd2199c68c51918fba47f28adc355246a0a0c1905153817e150a895c31d1aab355430f4fd986aa1a42773c57726264d8a674c4650bfa33a274bd43b0d0d37761a782a727b534d60ed82b49a4314cca3c4d1b81fe4eba686c52d1a0313240da4ce9a322128a657d1ff03d9323e6478710987b19943348d1a98070a9c1b1831e97fb0a9c1b1831c97bf076c6e44793897e1e4a5dfd2550f012ed625a8bab8f061e2a5a3c2db0649245e4178785a3c21f4c2fd9452862b17c4a0f419f976a195a012c025033e0b020e6c4d113b9067e01281cd0d2a00943dc80250c5e073493b84730a36056406489230ad6159c25e81a50156036421d83b1079e17a49dd8d010c620c546018c07168e067c5fe43158f0a19443e9879f155e508c51041cd819228e40e6802508e6146c3398dff061a264c18880c90f7218bc93b85b127a602244368aa7157a2abc5108a7303c6245c18a81a912be03fc29681970946436487c83d10cba3a5a48bd3cf150634f455a81ef098e1e361f19132862b29cc55381a912be14b40cb901921b208cc08541cd804a11cc28d80c90c5e0734680831508e6146c67485b88f0b34cc5cd8d352426317a3a2d3a725f90c561e784a3093e03fc25e8a39187a2aea0e6c0c9004a11cc28d8ce9122e108c21393d301121e34553874508620c5451c83b1157a073426484c719c5067e2ec819e839b19940e687851a662e6c2ec81e324091e163c28b4f955e1764510431586520c541354745804a4f4c23987448f1b11cc1e7874589461b1c21d41cd8cf22ad45578a2115762a0c2b9863b03c61d12064c0250192073434ac4e90acd073601281cd05811206236850a858349e4227842f006200bc00e83ad1fb1073606480250c5e11cc28d81cd0c8e34020e6c025019218bc93b85b12006073406485b1083212041d882c127261e743c8946c858330045f882c117f5120601280c908e61ee40e6851b0b6218bc3398681061a49dc327841924ea006c11993e706ca120451e8ddd0d2a0cec5a7448197f22efc5d28d0d17e5073601280c908e6146c65783d127a6073432c9462839b00940648473279e34f433993d30f72146c3178681062216c4240830d24ee056432784190c3e4f9c0e381cd0f1a06a409482ed1a422d3c34a833b17be4fc234acbab0d2a14b48954d2192c6289453b8a871572065c0f183e321a51e3623993cf0f192d9e0f181e1158d1e3609482ed15561e346908bdf16cd348619d8bab1549120620c84811545343619d8baa995f11cc6579274969f0b04526478d989a1e346154481955a2acc160c52d0901032601282c1169e032265dd231279926562958b7e819300943179277019234345fb82c10cce2d242eb8bed0a4210644ca923d1975343606482c11a4235343148d0c9c7f078c0f08ace9a43009496a8d209a9b2aa42908a9e9a4318a406482c10cce10644ca8d131a422e5c29085d719771f8c3c391c68193009496a80c89687483c18f8281047d032601280c905822d3c3118667083226545a189ab2646188c4d587e30f0e2f9c8e38bf0935728cc2908a308f7318bc9e840c9858200943178b4f019217542ba9277135632ec2908a190f722a6a65dca1b0f722a923a2c4df0e8a164a5d0c1e315892e4629089fe819300941608b4f0c46199c3178b91277649dc4ca900315322a8c5568a4b0a4215dc31a80c90f923bac23292310faa12f43988d4c969f18bc5a74b91858200943179277172226548018ab327f21e125c8c02525aa26545bcca990a422a8a5bbc6231dd52d3e93b8b4e9357188c6864923817a2dda460c61b06390b06012862f27a20b023c6c63d0aea2de23a2d1df0ca10b061608a3b004a) (q (ReplayFast.packedGroup 6 0x192c45584c90c6219443e8872b23ee17f425782caa3ef18c40a88489099223cc32588ab0ca21f443bf922b102d340632588ab118a21f6100887c91e71224466852d1a020546244815111921e6c323852d1199054647991f7264e192c4718151124e017c010801510620444279811f020a40220cdc19b261201c2993c48911e647dc4a28939124e149499387f50eea3b3c41853278c621a128fbc79b0c8e51648fb525f834e50f28fbccd91d1718043078e8a99b312242968cd8a10f14b4419489ba4be226a479c48900c6018402f806b10e61e6c3238649126a24ec275852d127a250c44d820111e6421a745c0e70a3524f603180610a5a12c42548943113608048af493b8a5a246a49cc52d1289039e05a802101cd24d629688e49267018402f861b0c1a0ba2489c66b053e1ea2481c03926d23a2a448d32700e512264488489127601ac2db891291e7129c84248bfa6f61942244c06b122616cc4998489126a18d4a1886530fa6495445f87d90f5e240c2b9893928ca16a245fc329117e50bc4794939aa0224e42ee893d06de0cbc19b88f3054e47daa18c489016a029c1959503127a0dbc1979430aa071224195893500d6244c2d989330ae618d405a80a70bba24e4a8087ab0b5251941ac9430aa0317543cf87b325fa2296a3581d5044e099a244c93500d6244c2d989330ae618d445285d9091153fe19491f69e933d242d1415182a2249c25f893a814706cc05188ba869b05cc1a654af8baa52baa35c5d528d55056336939c971f50545c751618b9e45829c9c5d527251b0619486c0991b19946464c9d8cca3272a3ec05b28f90a663348298a59f01649674ea382da3a8aa39c21928e553f6202803b00e1045e08b933697d718945f553798c4a4de29c8cecf053e4e42a7dc289132553e629d856aa493492432952538bc6494aa7bc4230a3153d6336868086b70d741ad80c0a9e7068c1c654f18a6e15aaa77d0491f1604cc84b44398106022421c54ed810a022428f4d099a7a10ca673cce7098234225d8c337176153ae30d860d05cd53a695b86ac932f0cdc4cb4ca5831e0dc2613cc27194947b609382e2998b02ac8f64c6398c6331296fc18125bd43b619b90ed1ab9515616b861ea8a351447a394551e214f7611494bd27ba170aa6ec3cf08753276335866719393236334866b19190f161e28475094545b61138e16a2d34f4c0d65117a2da45e41258fee9fd70224a6e4fe9831e0c7a7efcfdf22d23fac127911e9fbf3f7c12482511fd13f7e7ef824b222d539e19b830683ef0d1400781f711e153962928562a51315dc114928898df076c63754e3851a0892a70c6f1085d090e0e18242a9bf061c934430984520c2276ac02d1da953761d08032a9b74c9497dc28925f55366a6b90171e3a04dc80454d79d123ccc09e906e9d1304c40998f509be30abc097428185020912603cc07169107de33781f71be11bde37b800e9a1f0ba474482e4986f14cc2968d0e984f30dc26f8c268d471a8c15a49918c522642a6ac285024d318e64f833118c5532619b837ca83315f42e981c325e93756213843299db37547a34c3388da119c6764c2b80d633dc4434c27984e30ac26a8c32a6ff18cc9bf928496132c2458b84d31651426e84d904e984b53246125203866e3032637cbc71aba31ba67bccf71eb650648874e139c26480aa68c1db299f0a3412c54bd83b63572a5ac2e9296303dc30f53d3815602a41b84c07977608a460352f58ba6178411e4c6d855231b293cc061016e52f25c9c0ab25e9097e311825e89af52d426b4b89972614a45c44cf799ee533a636c2ab006530966368341184933d68a7912704323e2a26bc4d724f24f4c67a529783160dc267bc21d042e3daa66cc93d0a5224c24dcd4b1137132f6236853324a132ce293899a994f534466c8cf6994b4a5c61f4ca19942329c65984d31979328665084d909aa3292a68cce71a12134c6964cd989b2135466c509ba9a2426aa69c337060926be19889aea9a304cc7c949d58a5a14cc4ea53e1897e4f824ecc52913b1533e89f94191ef1533615883a4a997014408854c986760cdc60c54c78c925312077c0ef01e2187a3c9c1050f25531615582e4a98706041b854c1a73620baa5fc1b90a89349e59482011a4d52f602f80b506e20b8aa5dc2fb244d2dbe329882f16dd266e4cd947886a70d441a954b9899e25f24dcc9b9196552c626194b09393130c4e4485183c621424e7c4c3139d52c626889b0939313444e449d193a21314a5854aba95610da4dcc4c5137152de2668ce492f7130c268897a939f13444e754b5898613345b64ccd8986133466654b38566124a4e8c9d1099e333aa58c4c11389260e5be84c51305444688882b4922f078c48b54af8aea17020a7c44f029d48a6299846d245152b60368f62a8c7518c12e54ab889a3b12a54d3470ed9529e276856ea90b1894a4253c3a786195218ac3150b2552961e38432a94318e4a5054a38782128a775c6251dd54f0e3e987d10fb61dd43bf8797278552862ba85d50911172631985c89a9335242c94ee59ab23b943fb548583c60a74a42549f832e047c835549780da3d6aa47c5d523bd52262ec85d517353bae0f18eea9a931e8c6a4527da4fa51aa9ccc1b90ddb09cc3764b7b8c722dea8efc65123be4e62a43c1971ea204cc8374e2186fa) (ReplayFast.packedGroup 6 0x2d4053805f06ee4c3c0d69486822f0a7c3358629099218dc32b8f190fa603fc92a87752586357441181d50a4a119c90d947b256a163c1d885710b4620aa084c637078e037e25e864f1e3213cc07f92bc813301ac0d78489016a029c02f879b022e20c440b8819099218dc32b93c91e3e1f4c3e887dd035a207c40d92550efe1d2c2388f191aba037c021833309e611fc08486cd01321b5435880711ea616fc79a433380c2017ca309167215244343e78e7706660dea08bc1af00ea122405a80a700be132c08b945d28c242a409b910d035a0e1434841178f36472403581af091202d4053806300c2017c02a84f3066a12b4471880927923c7c48581ad0f7623ec0cb80ff093a19ac08b90711ea643948839101266e086c06784af023212cc01d83950e3e523444844ad866a122426586570c6e21143e99255091201ac05a80a700c601849e48f1f035a1ffc07f849d1e32239c402819708e20adc15d8db31ea643948839101054608741ca8902866b1224265879b239202d4053806300c2017c02a88c9100622ac32b863727923c7c3e887db0fba22c40d688ad0f2e1d2c0cb87ff0cd636cc1be90710ac23d4c8729107093a09dc0678335095e046422091011c16523401d8e38835f06bc2a884ac8aaf12bc3d44551897a12242a88876895b122425688c9119a14b43cd44ada8ee12b40d7848900c6018402f86290cba191414e811f00d6155c3cd852d127613ac4948467020a416c6d790051ffa1dcc3d485a51285155e256865d023e02e405a85490912017c49c855721311976a3b84ad035e02e405a85490912029c32e8939034e1ffe02f943f0ffe406409b900a8fff04cc09e90708f77122405a80a700be06b4485943f032e406409990708cbb12243cd89350cba197c43f465d816a029c177925e8aaf0af417b452f8c7a48e46ac44ad8aae12220d7c0b9016a1524244805f28ee06bc256852f0aaf20c4843879a8a5f132ca7744ad80be1324a779087235906be244852f035e12b42a8c52d036912b625681af891214bc2a8852d099606ba2a8c52f28ee02e405a85490912018c02f852d0f36518485491f3026620c2297d477119a122405a80a700be20cc26594d9032606b429789450cae1f4c3ed87750f2e416c49492c319b24b24498452f89121e6c177855112690dfe25484a70aae41b203ac37f0c8e1e6c03a84890996421a1bfc48900ea132403a848902a3132c418407580ea05441bf852f0f361eec32588e3091202d4053805f0cb91eee03a81510a5e02e405a85490f360dfc24480a7106206b40cb82fb21f1197641881ad05ea527a297c52f02a221ca2b1c06300be468425890968a5f01d40a8852f06fd1546296894300c2017c49e889a8a5f1924244852d0c8e239405a80a700be06b48438197023e41ac32e906e86ff1224485879b0c8e14b4486415180ea0dfc40f88b102a2122432786310a5a243432588d305ea0a7468d887e86ff50b40a8848906fe1544297848902a214b43278075016a029c2b181ad05ea504c40c45638c9621da297c15109120dfc2a882bd0c9e01d405a80a7035a0bd487a437f8c62122432887dd0e960dfc3ed87970ac6035c02a837d04ee05ec22187ff00d61a22238c7dd0e961f6c3cb81990ac2066e06b837e81bf037c23884b682a301d440681510d06029c05a81ad0c9e02e402f854903360bd412bd099288a3e320cdc151016a01d432780610042172419794ba82a301d405380b5035a122431880b900c6018402f81510c96250c4868549119a202c419819700d641c487291071ea636cc08c83e50266086c0678903033d054603a80a7016a06b4406864f05ea008400a810b287901d624481510992183c03a81510c9e008400a810b094245dc27b40e7878e13da03ac0e700ea12240a881b50c6224a42338525278620ca073c1510c0202e405a84ad0336150c07386110f7618c432887d30f661804307851f083210ac9058256858f19ac33388f684af2124433886d251220ea0cdc151091221f425680750e7a066c30780b50042057428d419b8c96029c00a852f0656025c422806b0c6219443ed8797058e157c2ae80d50fa21dfc1bb829d26924ebc021825702da216c23684b724560b0c0cd42c78a42216a12bc29d0c62192c32887d10e560b249a4806b0fa6495416393390cd214845bb868d1fe23e5412b87de858f2364496829d111a0b1a297c6011fca1a020cdc06103363dd2256c4c9091101d643e848902a201d429784ac8e7b18049e8452f8992192c318860f0ca21f4c92a8845002a008408f806b10424e948bb889c897314a408f8826860f0a7c18344ad895a122203ac48900ea12b6296887686930f1c25140758a4e122429480751d1624b203ac4890a5e0544264868310fa188c1bb863100be12b432887d10fb61cac3bf879709720f8c462829d05964df42d2820104062dec33586771aa64ebc1a480370e7a4c1c03a8073027a03442b148c58c962112256c4890a52149c2568e8b00c6017c03090850c962364446c201111921f624491f711e6054426486310ca21f643e887af0e5621f4680864b1156231431882cb0bf616a243ec631118a192c45584b110fa132432887d90f5e16b2993c2a5058d47de479864b1156018c030805f1a0247dc842811f102d4c2623384b4a3ef12240a888f31a02)))) (q (q (ReplayFast.packedGroup 6 0x2e2c66c8efd04923c0a66cc24b049e3d62656c087010a2fc61b18bc2974f022404385d297173c047ab82511eed2dee27592e296cf00c401782b096a713dc96d4b41879e3d224ecc5d528a5261e52e852514b1260e01784790eab147c3aa8518928b2a4c2928aa8928719e4431493d8a4a2a3249dca5b0a462962190c03302b60c8249cc0870112388a1eac3d5130d24d62c081e9253924c61ff8ede925b03440678ea492534a9414b41bb836606ec15a491788821172488d4690d59243e55981e11415240e31c93771b9123fe56c8bf103ba2d0247dc0531c2a0f5a47bcb671fe62e2a479c1e1141123962fd82b490db176443648e3a53e164246cc40708123b4a468c09304dd23362b9938491930344a7e48c5838606da456cccf25ae2f4a3f8c5d50fe122ae31c9248914f2a4c0828a3a914b00b410a489b93aa27644f0430b84520c2a44ac1e1298122463219408911b060c0be91e690ff0d54193838890fb0da409443ad875a144c217487781fe21da43dc2e505d2062ca5a812890ef4cdc25e92ae90e7147c44a851890db078c18a48679ec21004898486383c20c52426c3cf093d1a9e1a08639109a1a9c417485b83123fa2426c201264d212601a8152908b015c42241f78cfa099c0fb484580b2017479742918f760874148483f8c66176448b483b8c5e5122419c52b28f120c6028849e90570d041528304904f03b4078851a90470314039482186b61a4240fd439277d206e5968adf03c62b3a40cc1db03ba2ffa40bc817174e076c5a9481783c2077459b4145807e09440a2814a8d7b1bd435e47bb80721eea40ac03900e1204ea2b8143026e425a03ac813028601d2409cf6302723c8a405c213024e0b54930480981de042a402d1ff1d59200e075805102151ffe0e8823c8ffb13ec0af4291a54a0a423ddc21d00dd1e6e05884fc8f0b00d40384755831205723a3c18d26091cbe16d82d3071d1cb603f807d1fa11c76018802f299917be2f794228e171d5435f46cd954a25740cb8a708cbb2a1c53e852b14f516fe5248a0104022a922d7c151042603dc05d812e8ac7084c05d93048ac3112c1d383f28abb29dc555819712c5154602c805b059512e6215851e896f14dc28d44b3820a50da18ac4b30bda0c52259c7850ca512b6067940700e511c63148b7a879b10fc22e41f580a607d21cec4c91dc90dfe4bd898286f73b1c2d342ff8f5e1fe20dfc2ff037e1c2c4d643338aea1e8c3d888a50b250b26195838c836f014c7f541af8c4a4e0a003c275000d06b60be815d00423b5a0a9c0571c69054693082108247021c041826910f5042606b829308ba1d0c38e40e181c205a40a940df87061a0204cc5af0aae0b2a03ac13720f901560d780750912018c02f809900aa037c3cd91ef0a4e1a44084837f02121e6c15e848900c601841bd85590246047c25894828247017c8524109816a029c92c40df8912042406f8099023e2032090d14f0586463a084c4c902a1037e02a8099057a017c17b909680ab02640d78055107e037c08f80750f36149c348832f091214a4322806b053a0b24396872f24aa1cd43ba874720b60424487891108e6146c0a4830711d23f6492388fe821313ac9eb93a481bf1224035882109d6037a05cc0b9266d037e4118817113a218a05cd38f1c35015625e80990c8a0af48e484f309ee042440b8831053a195c3e9925500aa0bd440f8dc901be12249d780ff0cae1f443bf87d30f12495405c80b500c233a425184730a86209c3348529238e4ad4238919b096a3e348a884450b4a3a7a06fc3cd105607844094055897a0424418881709ee13cc8e480990c8a06bc1998055035a037a02ac0990242048c0d784890cae1f6c3cb87d10efe1cac3e987890e6a495440b829d0ffa191403a80b9016a01542a184b9104e1a447ec86690a4211b48e3832f1036229c2ae855f256a12d4222839d195a385c9d881b701aa09e40218e40835b12f40d640df902e18bc06f93d110350cce0d784bd021220c432b87d10efe1f4c92a8099102e0a7427984f70c8a01d49be832f0d22149c25b8ce9035b18bc1e6882b288e482c40a4109821220fa08bc0cf00e504264398099053a06bc279811f09ee12f403a84890caa4df43e987d1065e49543bf86910a4e48ac1e38ce881330264293879b016a02e42a1806b035e122408481171156235440c88e30caa1f4c3ba905b25c2235a08bc79b107e3c7c42484891e3e045c24484ad035a24649708926835b122426580b5014e017c9d881a729ad045e40b8831022e206a084c0b5017202642a185270f3613cc23984f7004200548bb409980d606bc03a8489013214a44068333035a3f649e488ab11aa2364468810909d612b446b410980d62354279810911c506b64068489035a065c42644ad8a4a4e420d6c099014e02d40d6880d00c6008400a84ad09623d2c0998f16895b026405380b5035a06bc406833300be4c7c83543338912132c05a80a7095a0ccc45593c9116206b40cb837a895b01d42568fd927922342256c489099602d4053805f004200540d6810b29b10dee031805f09590cce24484cb0ac601d405a80a700c6017c199837b035a535c9d8890b032e12b683784b122090dee02f93c90d22238c1c2863729ae3c62199c06b13260cbc1998335249616dc46a43358b6e472a199c29f0912) (q (ReplayFast.packedGroup 6 0x1b2436587150dca4a64301902f05fa4abc1228fb51ace0af41b58377052e3eda6c8c8a51f6620a67db873f84363be22a2c5cb24bd114e34682df10510d361a684531f7d0d364528fb3240610f402d80f31f5a01f41388455089e3f1c7e082c582ea141c9a142bf887a0374016845308aa113c7df8fc71f82141c817839b20e10a664528fb300b603cc7d6807d01ea09c406e802d065e05cc90192110dca0a6421e845308aa113c3658fbf1f8e3f043018507205e0e6c18091c908410a6690886e5240603cc7d68173065e22947d980f501ba00bc016923925120a647e092591f4a47ec7da84fb22d50a6601792891e023efc90180f31f5a01f41388173114a3ecc02d80f501ee48e436586030d921c34908873f0dca0cbc06e802d1b2a36446c9839b24923e942f48fb50d061a2c0dc8301069a1fa430f854502aa0b1415f85710bae0a62924c05b005236546c985bb084213ec964861f0b9a4922964c68b0a954a2690180f31f5a01f41388173114a3ecc02d802f01ea03dc91c86cb0c064844372832f01ba00b47e392891f82141c81783011f6a3e94957c5bb08420e6c92352899f5a496492fc51b085d496602d85bb0b9e4926a5f8fb4a48f3c047df52399e02486e7ba8fbea423480c0798fad02e622947d9805b00fa09c40b2906da0da3f0a901c2031f8547262dd8fb51f4b09149fe823e914b3e94452507188420bf4838518f80524c12138c271248e421e01681268fdf4ff43f78324a10b3f1c805c68f210a11ec2a54ff982f205d48054f9580623c02749c16f210d358e1f78fbe8df705dc7d581731ff11b660148128822f086c08b4185855603dca2a4167887e116a072c0cd028601c204fc07f04924a1a014cef900523f0c0728fbf017a102420291c91f8900a67e1820301ca3efc0148fb3013e110c21f8fc71f8206340c7818903060e9c7d58fbb1f5a3ebc1618ef9026e358c36c86b1192e53f47de409f9df2480c7d78fc3040600a47d9809f00fa00040048fad030a061c7d58fbb026e1bec749409f80523ecc8c78fc30406027c0148fb302ce3e52901cfc30406027c0148fb302ce05f40c08ef91f5a3eec03e827d1f2b4d1436ac21b1f6d080e0688ef8813f3be40728fbf1f8600a47d9805b02ce027c36a8d3d1f820204344409f80523ecc13e820303fe3eec901921b013d1b560728fbf017a48e436a8ddf1f791b569088fc300523ecc02d8167007653f47ca86ab04021b543b1807d00123eb409281851f5548e607284131f7d416e0a9808120b503967e180291f66016c0b380e51f56062c0c2818d02fe3eec7d68fc71f5e09f403e80d51df20ffc84340e59f8611040148fb302ce48e47d780d509623f1c0c781891f763eb4072827d058601f496781371df1491e8c78fb2a473060c915c4b11f8d22ee16188baa4374a8c03b52038302062c7d781371f5547267668fbc9f2b48440148fb300b6059c960807d1f5a06140c38f951f752b0e0678ef8813f06040c581871f5e480c7d54029805202ec8e48fb8805302ec093809f00523eaa04fc1c103923ed40e5921b1f5e05f40c08fad064a3eec1808fb51f623edc1348249158500a677c921b019a04dc91581c103923ec47da803900de1acc38d80291f76027c7db521b81763be49b5921aa45702ec093521b9f6208747db52119f8a4d040a1817f1f5d472616991c89eef01fc7bb52039ac63eb28fbcd3b00fe3ed28f9c0d102a500a6018802900463c047df91e7896212ac7e38fc508aa38a434786af01b5472610a802d0255107e21f8397083d46e600d8126a31f09d47db516b86020552883cce31a56134c68242db9f560b6c7dd510181ea52c26c7c1371fd10a4613982490522363c4d650e589623fa2843c443267942160c7868f0b9e147c2a550718b760912837c16d04ee1d8a836c44120d710fc7df905b8ac23f0280cc3a52641402e7d58ff99fda3eb27f9c27104e609d47da93731f6533be0bc817519de3eaa7f8d33b1df23f2410e80391fa13fa60978faa9fa303440394fcd81ae11827e4c3ff1df11b8612486e09f4b0b4c7dc43ad889a0eb27cdc2cf1f713e567d5934124213dde9ba8fb49eeb11047e14cefa6323eb264bc41107dd32266448f9b07fe46e2644c3f707f63e92635c6671911316627284df1395308e4aa895909aa2582271c4dd09c633ba4ddcc5919860cc464b49af935e308c1a08c6a935f0cec19b8c149347265c4d789ba932f265c4d14c63a1ee3d1c09d906a984b30946314c69a3a23162610cc21068231a27acc13b0282050c7fc432386520c8a7abcf57049e09247e64f579f92092c83b4f499ad60de46b94f359292285c0828a0c991319a43358c889baf03446eb83cc9e5f114c107803107e524c64988eec9d6b18ac17d8eb488bb11743b69347083d3c5e315916a9e074ccc0384dc78c560bec6e346d78ade1b5c2b34f0188a60fca77ec62b05e635ba772d30108b93b1e31582fb1add0c8e1918187063926664ae8a8f020a28da4cbc99713313a7e5e28a3c9d1738d44a34e778c3617344144c13866e0cec6094e398a4a27f271aca01032e27e2711c0f902b9385609382ec9b670cec90141f587ae00c40fa4d53803600c41eb4d1b8112021c04283250c3a147a680c4e70add207e1e784388f7f207c3df4cd98c4a4c8a059c0b3015e210c27485429717) (ReplayFast.packedGroup 6 0x1d8c3558fc3045e3edc7de8271043a4dac7d8422f829a3eac0bb8ef900ae027c06187630d5602b405380a5002236546c98fb701b63ee416682d502a63ec4104cff103f7377c7df415383824062074c14d1f563eec0bb809f01863be407486d5292903a615e814d1f563eec0bb809f018602b477c9341026e3ebc99d8fb7043603a47de8ecd1f7e0ffc1a68001001639cc08b40e9807609c420281530d56002c95c8204813f07ec7df8209013e11447fc8fc6813f08240fd8fbf00c6027c7d98fb71df200a40a68fab02ee05e40b58fbb1f8e3ebc9978fb5045e046c9a080e90aca3702117c1fb1f7e3be47db809f1f66086c104814d1f5605dc7dd802900c64cbc7da8275158608bc359871b05261b841238fb124e20fca117cfc303f63efc77c8fb7013e3ecc10d8ac304e201dc7de83f51b9d08267e1820903f63efc7db809f1f6609d477c821b158608bc7de803b080a416a117c3d91f6a021c10481fb1f7e018c7db809f1f6609d477c8ac300ae00a41cf822f25d602047e0844b1ed108be11781fb1ac50f667e1820903f63efc7db809f1f6609d477c821b1586015c03f92eb260e09c47de839f07de08be77c8fb7013e3ecc10d8fc3260e09c47de81fb1f7e0fd4207822e84e300ec2028fd084133f0c0fd906a82370af4008802902363fa2101c0110052047410441fb9f860f647db809f1f6609d477c821b158600a40fd83ff0882080c7da80870506030402f8fab04e220041a6c0570ec64bac0a986ab2622001403b811f040909c60bb83e51f75080e04f8fb31df23edc10d83d903f600441388fbb05120d341f28fab1cd602147d6817504050f9614480291b2a364c0b88fad010a030478a8680869b027c7d981b900fe110477c83ff1f6e09d410d8ac300ae0044014876325d61aac9888077040a047c1044271813e3ecc0dc807f08823be47db827504362b0c02b801100521bec9759311040a0b0c104409f850e3f0c1388fbf1f6e3be4014936b1f620874093809f27a90d1e01d834686970ffc7e84347880a375a16dcd8f1f5d0afe10c81b300723f440f386f50d650a669998fd084ff498409342039bce3f1a0fdcfbf1f6609d402e8203087a0044014844f08aa3f047e380811f923fe4364876325321aac87282bd03f5027e22a8fc700ba080c21e81c103923ec47da8273013e33bc0bc817b05b509c67ca8126845f086c13a8ac3002200a4983931100ee0b7c9a082bd025d082e2be85a2841304a47d54165a6ca3eb20aac39f192d053600886d880cb05bc9b34011869a3efc7ba9203069a3efc0a68fab09563f140b28fc7002205ac0bb8faf045e3eea008c27f069a3efc0a68fab057e3ecc02c827101ba0b0c1a3815525d6382c9679307262200441f183e500ca07ee14c8ef880cb0afc7d9814d1f56016406e81fb0d2e019477c4011829a3eac13880dd259e016497593110eb20afc7d9834d1f7e0824105801107d201b477c4347868e01fc1418fb4868f3edc15f8fb3029a3eac02c827125d64c441418fb50e7e359a15fc287210d08be22a868f0d5d05560aa8fad005e00b403f80811f6a3f0422785cf048a056c2174155829a3eac1a68fbf02aa11549154165869a3efc0a684b11f5505561a68fbf029a3eac01481491f6e05540b282bd045e3ecc1618fbb1f7248ac0138021018200bc00c868f27e636a41ba838123fa402c90741659f6e059413fcfbb029a3eac1a68fbf0042009c8f3416582aa2b0c0a68fab02e201f41a68fbf00b209c40108027005a00a42e68e0b0d92180c1a392b7268e185c25884ab1f6a0bf47e38fc5057e091406085bb0b9e3f041cd842109f609342a186830aca0d2c1bc8fae82ab2b0c1178fb3029a3eac0b8834d1f7e09c406e802f005202fc14482831f763ed4161830102ca180c0aa8449088a13ec7e38fc1085e179c2a5422fa4061734016908704fe0a147da8fbb1f6e08bc30145cd869a486a1a3c34d1f7e05347d5807d02e209c42558fc509623f1c02c86c90c2e3a8c2e683468c070d347df814d1f5601f40b8827109563f142588fc700b21b2430b83011ada3a8c2e6c3770d363eba229c3191f690d360a68fab00b209c40178e87087a11442258fc71f823f0c0bc808104061b2c3a183ef07ea0f3214cc29900e50b7e10d811705330014102422f857a08420b2c6e70c2e1c34371931103720b0c3f48205051a35b20a6c02f248e05341438fb302ca0a0c7da8fb70e7e359c15e918e82cb05341438fb300b603cc7d682891f760a0c7da830103723edc5618165017e01f413880dd005e1be498892ed256e4bac1178155088a16ec27d842f1f8105960a680ab01e63eb4010802702ea05cc7e38e291f7505366c88027004200a41a680c101860a647dd88a51f66016c0798fad00fa03dc07a8271005e36546c981650c0616ec3728fc105be48e430f85cd1cee3ed415e81b91ace1be498892ed268e4bac117814d255d0b7e0b2834d1b26365401480f301ea03dc14c8fbb0c061b947e08d91004e008406080c31f5a09c406e82df08a60dd41b982fd06ee3edc14b8717256e40bc84246e58b96173c229861e8c0705941a68299264a3eea0b2cd91004e0084014834d0182030c14c8fbb114a3ecc02d80f31f5a01f407b80f504e20374017802d1b2a364c346868f0c3e3f1c0ba85451f82111c9b3850702ca))) (q (ReplayFast.packedGroup 6 0x14496d43ab888e156441694a90fcd0b86017812b05b20b841d54f978a2e47ea644c2830b9e474a49fc60f127d0b361668c8908020ff41fc8f98859b0b347cb840708063e727cbd1b508123e5a166c2cd236d3e96a3a919e9f37183430d86130dc53e561e48432850b0a141094f7792be065c5394f5786623d5a349c5730af61a4a7bac41307dd14be08f852e9ed31d6c13742238402088a297c341054a14ba39cc5250e713d9e7038db90e653d5e152923e9e8b13a42504f4389d204a407580f709411fb63258c03054e0d8c80a411d8c461fb208cc11d02323902796c57311213c5632f83909df301349f74ecd8a2a202a751c41908653a1e2b985a69cef024ca5542cd859a46fa739c32b071139be3cf87750b2619e49ca4e5b80a607d2728c3d7009a10da43ec64b05ca21f41744de98c4a189c6644cc784de09a4194891c937b133426884c31379272e9f093db198e133c4e54dd7870e06a26e0c49d0f751cfe39f8f571f9536565b383aa9b2708ec0e942b9853e0ae26c8c49d021d363e17382e9050a09fa6b6d0dd210604dc7b54d67835251426b1c627251934fe31c8cef8c4634fa654c1e11585325e33582a52569318e3ba862929664ad2385c04107721c2c0474ac38c521f2c33d87a30e522b0a627c5d903c61e7c92a8ac391ca164a4d2c5ed0d0d268e08d86190971154e19b90ff250a17243ee85530e9653224cbd39b250924a626f9284918b13248ef48a5866e3562440c7570ba50b0e8879121058641e2414c10514d1204e1f98587245e4faa2ffc5730c8217fa400c29f22211fae239842b10e6128a22bc4df08ae14c462747e98c6a4bda21ec44d08791f960ae8163031214623ddc05122ca0f5a39fc08b1eae41d412890888e2f02ac72d470d809a38ba382cde90d211bee1988341195109f613e821923e51be63e485f30b211bd6768932506391b9e195883a8dcb03b40be815e8dc70eac1f746e18aba06a487b426d8ba610c413646db986e34b236cc031050608f2229c1e108a60aea36ac4c70c4e1f92367c4d516ed1b2e2c2811a8d371a6c3658f450432436a365c21d042e3d0a34dd0cf1e82086c8654697a8c6164a0d7c5d5035d185e5f38ad7167e381c5f4460390be4c341a780f326ea0bb22f3c5e11ca117361e884a288a74e9c2cb444b84d209bc1949161086d10f61d0842e87e700bc00e810a87cb2a240828a3087b3016402e9004869b425482381331f110b7e0c493f085b753bc16d8fff02823ca216dc13b026a3c4216ac60f0c3a0b9a166cc89080a3e7a149c32702b90a46324822f9fda0b9a0a9c06102a508264098c62840f48045ef420386820a9408f84d126fd07ee0ea929c8383063c2a44165846e174a0a6c0330b0a08ec08dc42b0ba503a630d860d05c9027e221817b0ec501de144936080cf03b40af4029932e268c19d83411349004606a8e6e801745cc82440059f6e3fcc8368067000a3ecc7cd809f0156084a002c067029a3eac04f80c301563be40088029105200147d881b300ee1aac38292b9040a0af47dc800b1f6e0a447da80e9070a3ebc3f5807d02c903a677c8029000a3ec40d9809f018602ac033882900ee1aac95c8205057a002c3828fb705223ed4103814d1f56070498a947d02e23eb2005c14d1f5600147d881b3105201dc35592b9040a3ee4033809f01863be402b813702363ebc3b18385001501de0028fb11df200e4414814d1f56027c06180ad00de4d0409b8faf267609c41a580e91f790016414814d1f56027c0538ef9002201dc09b8faf267607ec35582711f7a0014988820300fe02047da88c51f81080e77c809f0186015c10192ea800b20a404f814d1f563be403b81371f5e4cec0fd86ab04e23ef4029800500ce3ee41c29341040a0af496840059df209c47de809f014e029400881b1000a00cc1a5839f1f7d07ee0338ef9029a3eac03b8fb9026e3ebc1c28829013e030c02b80112572002c3b1811b02e2359c7d693651f69002e03f807d00163ed47d686cf040901de414809f01863edc1048377125220a404f80c31df201bc03b800103f508264148067029a3eac04f80ab005207040fd817102f23eb47e380770d564ae46d4868f057a0dc46b3845280ef027c0a68fab02d63ebc99d81791f8e030c77c94fd00ee3ef47e484091f7e3d9c7e241fb9052027c06180ad1df2015c3b192eb25821aac988800500ee081c1fa83e307e23efa0e0c14d1f56027c0618ef900fe01f404d8fb51f5a1b3c36d40e99d9a3efa033cfb701d23be4033821d04360b347d881c11f65019e04f80c31df2015c0a68fab1f7605dc11792eb26221d8c35580e9015a0a4c7de82091f660b0ca4a82df1f86019c1a581fa841303a477c820900723ec40e0809f01560852104c0e9029a3eac7dd81771df2015c04f80c3045e1d8c35582931f7a02ac00880292582363c7d78f2d04123ec2149cef900760a4a117c0e91f7605347d5809f0156029c008807f010200040058fb51f8208bc7d881c3036e3ef416682930d564ae416a8f2d1f650b561618204859b027c0558ef9043608547d94293813e030c77c8011005209c4037933b05b508be074814d1f563eec77c821d045e3ecc1618880845f47dc074cfbb01d208bc7d94209813e02b41044125824a4a8c3dd422f9eee05347d58177013e030c0558ef900ae) (q (ReplayFast.packedGroup 6 0x8478682171e1d008610c821d2055005600a80210216008c0f6805f1fca0cd42d98893100e227431793a11a01203602f832b1fca00540118ea70d01201e030901b1e16086c80e473fa0563c3c10c901c8d2718bca7a433989da492a13ec44320e9017e02f931f04f90b1e79282171e4509f682a856f00a9040e10c9080816f2e2c7ef813b0e7d02d6a5382fa814f4ae4355811680d7020403e906680c70a749a6405f901a02d4053805f00420054031847f02220694a28406380d60fd4163806300c2017c0108015016e1a4c45b8111100e0b6ca2884bd03260d3432a87d30fba49543a5837d065e0b8c46b93a52692047c19c810321263ca4841844104f91a4e349806a816f01ac05b89270d271a4c27380548d2702d4053805f034a0822090c121212d01ae4598885016e2464937869301fe01ac030805f041212f431b93b1275e23a414e88d505c63c7c19787c11235221605b891900d60b1c0c9926f1162235445984d12692075444248b180be0184171832f1c41221e24e94ca8d27017ca28926e816f018402f80b7127e24cc1b2869324f102de16380b7016a16dc34983731162221c19d91e2910f01ac03089152606221a458c5b727ed22160308c2a8d2701542db926f23de02d405384e928960694a1e433580c233da163c9070d26017c19a8061058e0cbc17188d30c6a472c2d98885120a0804244cfd70ae64142163c6930c6a0cd4030805f1216234c17188b1121a3c7c2ee868f11ce2424163829f0aee015424491cb0d26188c79f89012303119ca0844898d2612f4264856709112436349836f1219242e8e58335110a08042d9940b28351a4e8e585b7121515e62bc8692a2d708747b94335866a0bea88fc23b241d1ffe2e982830ffd446688c865f223d456e3a38d9b1325102e2b9840aa06319e48184d7d9afa0b2a47fd467272523de47b88fea2432a5c5fcc5331555236e04288da97cb487c5fc8be49fab01ec0408fd4a10b421493440658ab20192888cabf0a662a7a872c3290639023621f845b2602023286dc4e70949308e8e784a288df11bc61150cb895612a48c04cab88da32aa462c637118942e6338861f216b11ec23c803280d301a42b750ad893647d23afd3352996168a205c7a30ebe1ebc2cb840b043216aa84ac44f02c9422602581f28e8b19943358c9e81c30384a748744a10f0ca411b826aa10b057c1924fa3810e3e8a6c2c07d1b0941d601c82192141019621f80d500ca4d2a7e8c187062e388a003c3ff000d027604e8fd114c92fe62998bf89a4714cc691506d86aa418e193831c9bef47448eb863e99af379c17649c5804a4a0242ac85515c207740f08b4a8a6b14d428e4871877a37523a2c037019a04f403746d580fe09cc975469d9c26335c26589c48af7176414681dd0d2d0c1621b86a1086507eea448b970bae34ca083c1e10e8a50ba05ccab701722ac40fd8a9308ce28ec1948a63053e19ac31490630bfd02e651d85b3150a07ec549832914c62adc05c86410c5219ac14f846707c60dea05cca3b03f62a4c1948a63060a2aa405c8101020e16cc4a28a850b1219ac4388875048e15dc2bc857b15761a6434e86d50bba2afa182d0750b662a1455b83e30c8207ec549846714760ca4531829f0cd618a4182837b0ae215dc80a8aba860b19040fd8a9308ce28ec1948a63053e19ac314832b14ea10dc2258269085641b41138abb1bee0c1283ac67f0cfa3844838c5a1087541b61988a51065e0cdc55f8d1d8c9614dc34841fb83f63474558505b88ee042a68eca3b141207841948a63053e0cac53a8fb71576177468e41fb8cfe19f41e781fb16a7384421d41fb94120f3c0fd832b253a2adc30c93ab1a12258417d923b15091a8e4268619253907ee35185b30d462adc554832914c628ec5428b53153e11b429481fa8d47416c1958a7514760ca4531829f156228240f086a3066e2afc2ee8fb7157541ae263846d0a521f0a831c729285e28225a9c3cf16a5416e195878194ea2aa40cb896083f70a7c3358629098e1f0c92885710ae61e04558925503f63572817c6690cd62eca3f8c6250fe140660c48160a02b098c13285a30862174a7f8cff10fa5402e6d98c76a00b2aac26a8a94a0032a640f089fe9ff315dc44847bf8ace15bc29387be9e27060438247bf83261efa783cf130276400209cc1391e0d0dc614483709fe72a5426c8a869d3f3a7c54a409d813a3f467e88a77068229027f8c77510b13fa6a138858914f229c4b04fd1866e0cc45294fcba3aa4d8a7e4c61b1b1d3f1e711923302b93f1614f8fc383c23eda79bca690a4a29b23e7d0b9215a42d483187cf1e6d3f0604a810a9f7f26241344f779eee2a9a7dec9531f77299c0cb8a7c9a3b2afc55b89bb8c7643b24d7c9af137512d62368533096930de61b8d1c818f05a4063473989821ce2301c2ab0c05171631e85c49307109c4c145638c92158a0fbc67303ed3e6e3028f9a8f0b03143c24823806a208a396c07b0e593b0e7618671001e19bc90a4fb9855652d27dbc5d5287531e62ea8c789f6b18f49144fb38bae51027a6c5d91e99323e2ec8c8e9d1304d47444fb1865609ba4e8c9bd13a13ebe2ea927c9f5b0c9c8ad43678a7e0d9a064c5bb019132460488c909f570e7c1d484a285bf188c3148bec833b145c16f40c7818e06727ccc10b021e) (ReplayFast.packedGroup 6 0x18d462a51b582b246d428e861d10b546d60ac851ea017009428e4d018d1e34027aacf5517b930ee62684d51875138e271900aa3234fb45224b4fa0062d3a8c7c01d012d137619384dca2cf19943338abca257199c2eb87c89c7344ac71c8b0e8b8f0a942e3515786b64c928a9c8732585308e29b8fd10d212bc60c48c2295c32bc49a48ae0a257149450051098a4a2aaa4e6c4e509b22732880cde90ad942e69ba8266a16b024c21b50938c96335c9e440f781ee0b9a844d421145d420607894caa0eb02ec8e94fbd89863ef2834c3810d01419e7c59049027a43da82ad2750a91414691780ee9ac7192c1b48d62a0573f94182500b93b613544e64e1ba6ea4dac1334d239a3e386c67c49098cd6242216ac2d504fd342e6918d0a9027204c404487388e621ca7f5cba115ad3f96054931a9f8f193c27b4fbd89922c3a794c35f06c2030278fc5490312147a787c4370a320244636422f854e3bec11787ee9d9b099c844826a8e1b10cc3868436906320c4250498d898613444c649d3898613444e94db38a66438a64ac4552791319626884c3139930ae2918a9898373fb41764b738cca49b2484c6671929225649e8aa28bff2dcc53c44dd86a630aa101c4dd0bfe295c101895290170cac95846fb88d224222ffc0b3150d166630a925c8667175419944dd816630d461685991819018626e80608b332e7c44a8ae28a6b14d460d85350df6319229ad00b066236cc61a40b38cda14d431785ff0c8e202c7668f0f05de492c1ac93c910fe501405985e5071e060c8f888e708e6260c21d83d1127e09fc2cc4f0f94fe17747944ecd89d247bc76683870add3b363368dfe901717fc32385351e1e179478f8363277617747668f43054e0d8c323862f0cda51fc2398365245e04a4176880b05cd3d0e153818d03121fbc1764ecd854e0d8c323862f0cda13a429d91ef1e860bb476687ee9f473cc41764f2993f6290c51689d915053c7e78f85ff0c8e14d40f7933f09d229fc50a81a905e227ec0ee8fbd21a13c7e78792d50a693c3e53f8a570bba28b44fd8fc515053bce29f8993030e225a2e3c2290b8d3b763368ed786564972767c32d0d0117fe2ff8952938b177429b89c49d4f08a4a3545ff8bfe2a147538a7e96ef13dc87b45ff91a62a1453f863709a217fc5bb4ea7945a250c4fd47918f3a1e44a354e77904e3e62728c2291db903f607e85cd006538a68a9836a9bd302b405e81a480eb01d46f490d7027641a2710c1db03ba2f3a6f4c0751e81359614f8fb29ac714ec3484cdda40a1a424e0ccdd09a22702680c53b29e62db25c5c0970869180e5c5864b10be4f24301853b02bd332e8c88fd8984714540af82af22552e2e29b93528a6b29e429a8de914fe17745c58b7311a61f243d08a2d13f6078497e8a80802b00546114cc9802a3e8a46dc01511b531ee00a90b898db005485a4881802a22022f3c0150bcd06de00a81b680ef005403b4321802a0c82410c015104130ae00a923c86b700541ad4b6d802a494a582c0151fd50d4e00a8352927f0054636490d802a47f2485c015265d239e00a8ed6917f005471440c1802a0302019c015006522b600a91ce8bff1754473453594fe2434516862b0a6a234c2338953020a49dc50a8a81117e15cc2ff9485121622b452149198f562242486c953121a2a142478a2c921b235448548ad8a6e4eea2ffcecb1d9d14d645689190a6a332452b866d179217fc2ec929516d917fe5828107199514d653f88ad1232295c2ff8de90cda14d42ee9295121a30ac49f8a80985713c4925493f8c8215cc23388d313f624fc14f81e125dd24fe2b988d316762e7c70382a5253d14d69cb8534923329e453f8a570bfe22b46f485dd12322dcc49f8b8b8baa2a0a49fc9fb11a61f24918942f1459246600a86470bc618ac336853711661a44a7d8b8b096e11e423d856b123237840c08ed70cbe10ec49f91b907ad2e2e0c3815d08f63f1a456ca790bfe177446a8b7314ae37a4469917314fe2e2c67184670baa22b49464b8b96e6234c54185750baa1f243f187d524b6234c23386370f520a7c5e84b738a4a29f2499c0fb0a3914d600a86470a6e264c9f2835d1042113c07d8534924f07842b9829d278e31ea2ffca791bd2295c53d8a7f08d2234c51689fb053e50bc54087290bfd246e00a93550a76177473b92529233191c4c98f130ad524562b3856f295603649f78305003a47ea486c5d90baa2dca485c52314f5242664b858b11bd241e26a8d1691af18b4483860f11ad241e00a842b0afa174c11d84b9120a488c18983d307860c820a6c3c107a20532482c0150972056c947842b063222047148901812210da469c8d30cca2a1a460c23711820592474ce512445235e00a89390afa1a0446b922291cf177454148d782360f4c11d830f2171235629b8ef291a717743338a82917f28b40f18a7e829b005425c815b029922de27488b28eaf00543ab48b38a6e159a458c42b251e147423d815c913b005404193e30066473c449c3c1093d0496067812482c30c640b04885a20204a241ac3fb22ad20361ca83b8822311fc08848078bd617d445f433588ce358a00ac835002a4422030c1051e31017e89d8fa90432459a02ac2171ac9008e7a38f8d0ab23e22010c2f7071d005602a805f1fca0054195925d101a51dc44e8061100e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d67d28534a47719949895221a4922a4a4b6c96d14d1460e2928954a2ff15cc68a516b87f643c268ac62526ad26de4db8d14a19305e486451318852174a61bd2210a351b6e36d8529186d0dd60c783749fef0fec8984ff59fea3fda0b5c16902d613f494587c49f3b08044ae44498892110c7ce4f0d9e16085c78650a5805e0f5a84fd0a5213e3cca7bfcf7f23060ffc8bf5163a15204cc830497392e6047c577515f8b02168a7fac40907fe3fd27b6d25922c5277e8af8f6a8d3b277c34e4d0d893e207c45649df9c26277a568d14f0276420a563d49b24750fe67b783f91ed925d65678ac71a1a2b424b5c97312d625a49d18974a2c74684a488f8aa2bf45241ff914ca287450ca2194351ec5450e8a1916b222544de7b1913707fe44ca8aec1a316d9456689183ff224907d62d081f49ee345647b883fd1edd4566200840922b93dce8ac8f7299c73dcc8af83ff22c501be14b92a500dd33366668d050982338a8acd15907f6457a92fc0ab0176069a7aecf5f1ec20fdc7ae5247a8ce222241ac835080a0ffc8aa4835906a457260fcc83183e0fdc6304fa59f4a491ca408f8893bf131c26789dea4b349647c483fd1f094966200948aa47748ec8cc5253823e2b92924c523153d491ea2783f71f0548f6a0b91aaa4773e2c1fd91a0a4735354174522b8dfe0892678ccf11ea11dc63b88652878b0f145a05229923615aa1e2c81f079e0f1421d804b002a24d404b80ad085e489290fc567086601a4959518f8ade463c096c0690259476679f841700d2476290bca310a4628ba900c9ff0a4627f28facc2b1519463ea55856681cf4b0c07392bca10321b45074c4b9d0a15ba61ccc4b187141be5488525154d3f065ef8a068d9f194c3e987d50f3e1b3a37dc7750df53d5e2578a06892717e42494df796820f3c49a81eb002937d62eb8d169bab13342618bc8995715dc91449c3898613245ec496d8a4629aa243c7af0b550c8e8c784348447158420b406788ce32aa021c329055a08d4907832300cd004e00980430446273c26684c9138627741bfc3c723e9004e00980431299004e31c86530fa649546ea80130cce088c327837f0bae34fc4b68487274a26324b6cdd50446004c327837f0086263431c86530fa649545ef896c9bab088c02186390ca61f4c92a84bd099a254c97180ff274a252a4c5c4c312a9038e26489588027088c02180e3131a18e432987d324aa193c9d2801327b20e662d989d0802718e432987d324aa4e9448187d10e560a742a8801281c712f40718fc1099a262a071c6390ca61f4c3cf84bd053a526407f84a507624e4c1e784bd0c9e13347e089c08087134411140138086194c3e987b30cce188c2ba92bf15ba076495a80e30732004c6fa499f83d2168a111c223149e088c31c86510fa6495451c8dc9274a281c0ea81e101fe267c5a08aae90530f0c6ea44af83c23722111c223129a20a411184af13ea283c51386570fba1d2c3ec8701051a1ccc0ed8225027a067a4d8c733027a0892257c223136212bc111864f05f216cc4fa8a4300da13d47c549b18446193c17c89b1240227d449a83cf087608441328cf69363088c257ca27149612bc4fa482984462902257c5750baa07846a442239eae485c25789b11052252c31c865113e61f64380822296ef47ec0124223941a28b4146806d044628da414c9b1095e2ddc31c86510fa649543e8864f05f237249d281d501fe20a45ef8b411e6920a692a89470cce20a450292010aee47cc6fb832d08da282c4e289fe9363487c257c4af0c5a18e432887d10e5649dc83744af8c7219443e8872b0fb21ebc3e992550cce0a749d289b1210226642bb820123e60b2c25785aa936349548408947105345ec4fe4191832220a44d8522987c616aa840d2551b9242049d2521f8c7219443e9925513f228ac5ef8a1296ef06a432782f9243e0754914890316ed48a690f81d50c7219443e992551b9228aa90fc1a90c7219443ec87af0c9e0be490f810f09f2412487b89991ff23a2a5bbcdad16ed487e327921b89ee1a8a90bc5b31ead48462d984f6a393086c8e44f578c7219443e9925524223d5c9ec93a514693d5e51a86390ca21f4c92a8dc90dd618e4328862f0fa21cac93b8f56a42318e432892058fa6480e3cf939307621ecc2198419295d48062de925ca3fb0edc24851f7a59628b212fc46704bd47d69d58433075a3cfa856c57707ce169a840c1d501fe2d027abc95b14de3d5c52f506f9456252c7ab8a2887530fbc1d4849e9e870d847a149138c52244a48dc537123512d631e84b4875f18641d74c238c22308a7eac49b210105860c3816091830ca446043a3874642b277fc07d1fa9346e23a94a28233016408c46f98cce485a148c2ef05211b3e31286f88147016c05146978bb21a5a2a2c5250d9d06be5a78efe82df199c0d740d381a641ba008c16f00210ebe1d785448643346c19051f38c524f1a0dfc27b037d47c6335939ea3cf29bc4ad8197154536b66d68a32934f130c26889a6a3c734f40074c238c3a308c25b51df948a148c52351d7897a15bc2374f139e261a428e8c12b16ae11dc25051cf8cd2199c54e51cb89922b62552ca8f0a4a2a927e0c3c70e624b8c23b8fc10875472613a84aca37f0f1c21d43bf821600cc1df80149a1714b468551b9831a062c34851b78c72) (ReplayFast.packedGroup 6 0x26b42e14d498aea175452484d51f6635226b2cba906ea35946c4c375144e2834a5089f297b342246c44ba98916241c2c18375062a294c2ba86390baa162448791e0920f0c9c1aa92130ce61a043008d011fb1160e18a837509162ea42ba85d50cce28f451784c32302194414d87d320da1ecc11385c289170dd42c1890713b2122c4fe490797b20dd42ea8667232229244838a4497b3160c5ec8375062a3edc4ec8f571415122e31c85d50cce34fc826848b15b93ede51f829f1f6e3ece0f089f49acb175433390810c720a747d98a1b0a8a285a5ecc58311830dd4460829d13b23ecc4f848c1941e359451f458386ea199c2ba8ba91452289c51782a523010dd618a88c106ea18bc9058abd06ea18bc40588c086eb23045ec83750b06293a7abd38722ba48a22c1cb9112050dd62ee837489bb250c9004375a7020dd411b90870b064c7404a85df09b90dd61ba832b27023d546468315171e294c31c8d3f062a194c3e990050df718945328a9514a61bec5504f558856512430385190a3e062485a85e686eb17749c0832b256218243028eef0bc20d4c16483750ad52d764d58b5c9a5740bc3128a29144e28c451b82a51a5523064608bd997b228e25f9c31514792f6618a85dd1479230646083150bba28942ee831503c6294c14e87e915712d6e4368b5a96bb18943cc9379205e078c5ae4905a2ba53c2199c32b23ba4eaa18ac82f062a241419583330fb12e961958332972307845034315862a293c51c882f0fa649547ab4ad9878e4762482c315105e1f4c3cf85890dd6222451c88c190da28820b2c42b02ca230430c890486a708dca7f9095263a0d4a415c42b08e60f1c94084b9031241522c5cb9114010e4650c852114350c561c8866f105e1f4c3328625062a0cac92e93450b162e3c3cc458b862a0cac9a28391105e1f4c39a92550b162b6448184af03aa1c643608227105627da56cca47105e1f448ea88331491162e19593450cde497441787d123aa1f643d78ba526be2b64419858b17b12b668e58f2d1ea9162e41787d30eea1f448ea87d90f5e20cc46f8bf315b2162c448535f97d23cb456b4ba5974a20cc5d15345a892181c9a94315872220bc3e986650c4a16249a2879926be1bac18a535f935642249a1c47326a50e469a1864f05ee0e429aec42b086e488c9abc30501b24c4c2dc5343a68a16249a186eb107e51c451b535399664a3a856d0ad242d4d162c485d92687283c50686eb12053bbe0d08eeea3b3139c8ec4ff1a5fa3f2c3ce4391a70239cc1c885df034601da6c9c2ad1b251b3e7f892848bdb188c36785ed0bd64e12856c86d1841235e49c88d69b2716146c94d0d879e34320e7c1cf1239201e32090ac8cef19dc40340078436001a898c62f25610ebe22783ae8b07160c898489388ea224a07ecd1b01f91ffe33787fe91c718944714f0f814a3c3a44ec0491139235e33788d6a02b15f480a506b8cd241aa462c5d511893a4e06a8e92a1270d6484949278c52249a003c441000d39de73b92c2987330e468b51818c46130c8c041cd899207322fcc5f911214d064368be2a3b34b6c8ec4d6985ee0e225b3cb671ad1147604280890a394cf69068cc898370a9c60d831e811b032c04647ed9f464bd43f6533b89a213344e34c7f8cd6199c63f533988ce244a99ac10f0cce38cc6ed532fa5ea0bb2932c0bf24c94c9e3a08f6f1ebd3f2630c86131f914c8e986885f26ea4c8a3afc0ef0ebd4c8e79882e2a64311542a4531fa98a379c171531b8a8246b48d091a91f160ffc32e531586b20e22989c4150add4c4620a85669b9b15dc6e65179a24e3e2c10e9178a2bb06848ae530f8ade01a4777c1a30bcd3b8608e8a529b1343ac67746bd91a6362477083ff1ddd09b6194823704d9079e0f386bd0f990afe893914f23520afc7c5530383b6240a980c41509dd3e8e7d193fca5eb4dd49af52f189b2237a7b0cf611eca15647a041238106450c09152efa69e4982091cfdf0245074e0e9861ea5db024c5b64f7b886e239c2b741d383a622b27b7c7411ede085c7bd47918f222222741d1ff1d050c2e152830aa5d708a437c4c3b9876345a96bc66d03a2247261dcc3b19dd4b460ee8d14923315d4a80891881c713440714fbda6ba33f2695c46d28d90f1695683c499e7130c67944bf9a5612fc6824d479f7a2ca425f8b168b8f175c2e34b5d8cd219ac5ae4d038856351a4d4c6690cd626a21d2c3a50b45324e1f18c92999f340c1f18ccea59f4a7c2b34da38c4a368a965c64b05ce379c34852c989d247ba960c7470e094adea19944ca56719ac3338c9aa55f060434844598876012404b8433015a365a1a5c03906950e961d28458a557358c5b652a59726025a93ec089014a0c125d3d27d174d4a8e019842d1101270632784cd13814a7e12686d6a51b065c50d528b8ae616a2944d10915292e065c08a94a4fb1864a764223844610ca93cc415244530ee31a86391875308650b85231431304e1d887ea86630cc46098c20919b18944665275817608fc9374bb780a22eda1b9c31d06e649be18e8187241d3fd605f82149e0b3fd4782524980624922936c3e3155949a626791a0a4b31b0c2b7516b9e8e45ac8774cbf817e4aaa649c5730b4e4bc42c94c53a7ea1aba61ccd3f18711b662c186d922610cc66498cbf0662314a924c58325e9)) (q (ReplayFast.packedGroup 6 0x1a9c5404cd38cf6334c677426d8afa09b41054793832e1e4a6bec29d040235f45ef4c1b8bae4f721a9c2a725ea306a0e3c327046e1c6476681c7055a0d4a7abc2a721c92f3e3128629179d219e89b886708120ff47af4f55899e52b263bcbd51aba31da5dec653105e2ef2670ce9f1fe641225dec63519c12ec68c3914523123e048b8803b04ea0fec10d84ac83d72ec45de41e983d607a40194f3f85e2192417d4f39921a0c92795c275042e40ea0c5c6470e8e062c4c94f2780a601341374f259f0e3e342838f389e4718cc6774e0d89923832790c85b0a952ee63148bb89e17139c971418b83164b02784c7d123aa20ca673cff319cd3c1e21f87e6922f0fdc48b4efb807601c446480cd21c1342e9a791fe936f342c4db4741a30a432c84884a7211d040e08187411df6085c7b784ab1e493bee7af84ab1e451d063a0821d043641ca744c1810306264a679c14128e604ec7fe4139a9b23d6409c8e89027e3c8209ccf5902723c22587c4c509962c3a081ccf3095641dc0818f269dc31594747851a9cf73e744a64d899c4e44041f84d65a1363c1c0a081351e55352669d82689a7f4b7c9fe4d2b803242925a1d27502be2d0a688c3fd1ef933ce7b7911a96cb2d941f749c7938e0f8c4f54cbda47a3e3265dc5d104d12d1e1538fed168d32ce1559232909301ec424487b8c1e21ea1d1c4990746105a658c5cf0bd1324e20c9246991b0cbc7394c7d8ace4a7427a4c7189d6492a631c8e704dd31069ba94d50639267e2c0899e87ab18641ea88ac986f19c494a40f781ee187a60ec1a3079e10ec77792c50789303e3248e7a97ef10ac3aa4bf38aee1be23ffc62d0afa1ffa5f7c127269e09fa5f5c3c307a624fa5ecc67f0a2a49825e0c34f2645122e2ec848a975319943358b60974307849b64b818126036a354c32b26290e2e296863d0cca4cc41c586a88d331a6450d4965947207844b24b699fd62e840ee8b3e92ef343c93d936b05ce02ec09449659472078c56642d58c9218ac16a82e28e131c244b24007a03a3c2c8119025000e406a4b2c96503c225da5b2c3f31f552d8e01682a925952d6e442922f02510a46153834f0522217a5a8c3f31a352d36056842506092c8e27392e3176e15424d6c1e3192521ee30c861d10f5243e2ec890e932f148c23384c11a2125b6473826a92cf0a9ca7f490f83c634523ffc42b0ffd134e26984670a5a4942463cbf7118e2f82474d12d225e0ffc7ae45838c96160a46fc0c1089e0c12460d401093d2206947811b09723f940c48cc8905711cc61b448b8cca122a384c1e312cd1bee31292e68917078c24546998a4a285a245c625091508be3258363045d13fe27f90e28bdb10642c7c3b111fd16368c189588b070d8c77d45518e62416c971453d885623a2282c4c919e5122e3e48cbb1a2911c629e94f682e305c4864906482e305c40ba9098873b182c6384373806231f2198c42b22a5080e2ec92d0829b0cac7aa40a1a5c2139c415409d83c60e42033c0a1002617740a68067013a0284009862f06524ac204ec0a104060cc45558a770142027484e896286630284198809d07390cc6050833106dd080e0338ad9029a0284009923506e6055c329848b0142004c91a86530fa247540ab8373191a162410185051a421544266846d08e215cc55c455198ba15cc87d4505a46a194c3e891d50142291c535863f1541122e3e992351a55019e91a80a1002605340ab8373191a162432987d30fa249548ea85050aa2019c24589030c7e243a245c6530fa247548ef8ee10916303c6d98c4089171f4c261877511be1bec51f858f132d019e32987d10fa60284312896d00ce1e642458a411206163c2c68c628aa302845358a47095e18fc59145058fa6028400981571a560dce194823724ee17843048372891732c460e857323e5055e9aa842b1eaa488c21b804d0126098c4d1888102ae179a0a6c14d014211ae2ee8012829b141424580a108d6053432987d3002615442c180a10d31160e9a180128aa3199441f8beb268626aa245c0a108d6053400985510916488c1d88a250bb24d0488485ec8aa30284235814d0b1215442c18699941e284c50d8a1906762f022c1c01308560c14055864f05e607bc1098cf713e1154633285d9107e2f62235c6330c722d6c875414d88d62b64235814d0a0b28941dac86d14790536050801326aa44c4196814d105e1f448ea877f076a20bc3e891d5014220fc513863f14550ed628283b51699141626685050c7e2d9465e8b688a0b2d4465e8b54829b11cc0a6922288d70284009864f0b120dd49ae846b09172e0432987d3144a21b45f5866917dd11ae41787d3014219942c4864f00264d748568beb023a0bcc0f7846b1966159a235c415021e3cd4821858f203d0ed631f8b6286eb162418ac64f0b710bf61e38f3f09ce4eac86d856f075a3a1421a40a1862a028431782fd241648b417e80a10c5e482c18a8375076a15d43338add0762194c3e992550c4a33a495a829d14a50ed617e80a10c5e482c5f942fd81421ee44608d88845328a41148a0c83b30ec47d740a186ea122c5d48d650b0602842ba85d50cce291431c85051c7234fa050c24705fa15d42ea86670c4a352431c829d0ca6478456e87d30fa207940ec83b50f664ad439592bf08d211ac2a88699295e1c243b3841d0142) (q (ReplayFast.packedGroup 6 0x453422185950186116c850876d19ee1ae43e6824704960fb2032c1930b2a02a49838344802305848a491510022452c1cd80d921ba44fc7b5805d229a45442ca806504e2451a032c44300763c1c850876f0eda019410e8753268e09cc1dd8791083d09c68a5808101b2437489f805d229a16541388c29227909c6026914d04e20d2c13081f18b4207c21a5cf6b19ee0d2c8874011802209c635a874304e100468a684430b2a030c008846084e316548a684430d31004606c90dd1ed601748a684430b2a030c3b58011227e09cc89e8f6b04e245320b0d14d22a2110c2ff816122961afc7f08f6b227e09cc368913d0ede4c1c138c093086232248a38cf704e11afe8a8914d08861bfc35f87430dd91bfe8a885ff1ed64534221913f0b2a1b443b7930710460a2c3e64161a29a110c376876d268e44fc8a6827704e6451489e816102aa451a0b0c82d09f6141c0b090b68ddb16548a686998186116a2ffd14d22a2110c2ff8fe101b244fc3688f6b00ae43748a684430b2a030c3b580118022361434c8d6c8023015c3b7876b260e004400080708da316547e6914c8bff45348a884430b2a030c03d85ff210601640bc8e088bff45348a8844301863dac02b85ff1b0a1a667f690b68d2f3dac01a8057227e01ec8a684430b2a030c055808d08b64284123824b0ed633dc89e8d85013e4d6485b8319228917fe2ca914d01864d2a2cac9df07ea4d6a2c6c5cf27e5151e3ef814b048e1126125910f07db322489e43579ada04f48f5902c868b1e146b6813d060335e481642c58ed6165215fd2711daa11f212ecdb91c0d08363258cd7132506e65c7825d112a19c40dc8dff128a0834844425d971e19c40dc939c841b250c71c41b9a11238e410681b9154a097434c86410652261c14f8679020e22542d985ff07c616c44a291731ba608743b0420d954a097434c86410652261c5c783b1041a22542d992230bfe41bc1f18577057e3574a068724857f2a941d88b8f041a2254911906f0aee16cc2ff83e31c7206e432082170b6216ac4a287af0fb23f5a106caa504ba1a6419489870cf2041c71c41b99c72097434c8329130e0afc552820d03c222540dc874b0a8e4a242d985dd0b6217fc8378d07128906e610681e1112a06e4552420d84ba1a641948987154a19e46ae87250e521e8c3ee92fd0419097615f8aa51c720a340ed825d112a15cc70386970f4e1ca469a82bb05460b1212ec2bf1c72076c14685b30bfe097437f822500da163212ecaa51c720afc0ed828d0cf21c3c92a825d1a6a0aec15182c503731f747eb81b8858b0a343a5870321be1ccc112813d02da1b44292845e857f3cdc19583272112261c71c829f0d322a9469a87250e521e8c3ee8e07041b3f5c44a81b98b6225120b5d1f714f1053ea55892327bd00ae28f940118d900367b682be8007000c00685a12541003600180b11c1e19f430985a307920f0c3cd826f0ce619bc6a58b1f00b6021c2188093001e319c6418345087e035c13a83ef117e31841628d38800719f413385a10876000c04985a10872091c219820d0ce219bc90a92e908321e6c6088345190635049638b1f088206e4227807707da0c040b986ec8007053c0018093048e00ac338866f0b4210cc90a8419041a4ba41a2879b18220fb4641800d1a822c7c1808441273100ae2d0802b0865053e0b588ec805719c43378289029d000e2d086710cde02f4001802f003f10bc21940038b4210e433e81e90006007c1c683570055007e2d08003017a02a405d84390162383c339843308320e9c00f8449183e39ac3cd8c11068a0fb469c8c8311da0de498b4c1f889235048098d38889319c43368540803f02ec33686730a9a15ac0c68ca51a820d141f68845183e320c476800d0882034c9a540038162383c0018181030605fc007801f074e30bc0d4854d068a0fb469c8845183e320c22492c7013e4d2a015c5b3005530be0c18181001e106400f81a11a821e6c608834507da34e460f8c83258e0c044eb9350985b056c95144938ef6124a612c673184930a61398e92984b0c9c9ce4c0d8a5648ea5e8cd4b0bca073c64a93c9123a1404176818d03860b244738fb0972f041481892d2960f4f6403388a6935f309403389ae95e70a1c9b541038206450a40dc4cf24a120661fa927307de00bc095909e891318d424446fb8036398a331c6630df63d3c1fe8f508df70ffc200910a8cc7440c7a58409220914267b88ce289fb13ec2a0400b89f2002a1cec3830ad508e698685cf064e4c3411c885f069e177c1ce8159071a111e4738436873b0c9c986823b054e310442f834f1e620e741764303864e19bc9ce42818502206a0fbce3f03ed0a060fb88191c7e2d220fbcb2d10322e5a015c02f005600c4339866f0cda19c4001830304222c7c02d84fd001e319c1b6927f25f60a04a6f8081068a0ddc80381f724e2091c14488bf00ee39ac69c92cd25f2111c14a44fd8ce219bc00e802f006248545828c1e86073b3433886630cda19bc339802f00623d641088b1f15e62c1c6168ae3186230d461785d50c76312448e834524d6304410b84fd06061bec923850918512c1e0188211163e19bc6068cdb160e337c4ec8bd0981b19cc579866d0cde0804585834129b60fb2579cc0d15e6080463a4f598b622a12766c67314ae19b452189fb150e) (ReplayFast.packedGroup 6 0x1ad43a1803d04e1023e8a6803d229605a48a38397000240b47b5803700821014464808f0d561ab42a6874d019a20b4294915082d349cc088414388aa1a3c99241119ed6277c000902d006e00f48a59149088a01048a680d11e0503963f080d30e2903363a89347105a0eec27d858901661502063cf1f0a8100f68a6803d0ac2452201ec041007a451c7b588c90d6a1d0c068803d122e451a01ec431007a3f82062cd3d086900f6000902d007a01047b58169229a01047b58e55019a451a047c8c908363c1a000c08f022200048418dbf0add0006000814320f64522000c1a7228e04448a78001080e3daa000c1bd216e00047b590dd034e451c088914f011e153402080e50d621bbc06386c71fc100060d381110002399473381f122a2060c8a68f6b018a3f849628e1119924f8c460889c83e30444254914e837b069c08881bd0dca4b6c08741bd837a04442b6808e837b069c0888515093e043a072c03b01c9069e0aa9149028704440a140c5808204448a784090f0a1ad43a186ad0d720314047854d08b610fc8a58547227d04460478111021e139c24e8d08822300040478f6b0a9a01047339149034e45344ef844101a204448a3845b0ede4c1c3c288151fc2443c96285a104ca37fc2dc41a7811e139c0874111811e15340208110833b270c46341698f0a03146ba416188aa0302088c8c90d6a1d0c3f3410d8306069a047c10f00824534047914f02c206744df8169229204341cf914d011e453c0b085551c324542086cf6b229a023c8a7816102d245248a392db0222010446486b50e863c1c086419d88123daa0b4c08f0287050c8a74161811e453c8a683c7228e4b6c0b08143229105860208f6b11921ad43a181111e0e05820a5c5612949050e25384ab22a247ac84141118ab6155486e921922a1023e8a6847f093a451c7b5808f008200ec46486ad0ea220341dc9149072e0582086cd3d22950376202803b11920e5c48840cb8db6019c4db404180824532046c10f021603c424f40418002023486e80cb00820692065c0cb2292023486e817f2106060c258915080830374020808d21ba06847b5810d1d0a4fbc8168019026604a4841410d9cce3994000808d21ba03740d081bc81bb023486e8001034e05fc8418181035201047b58133205a39cc74240cb9ed6032c6848041011a437406e902d1d0a01247b580cb000204440bf86f3021a0ccc0d341119ed6104c56840dd9ed6023486e8133210641ec6f040cb8082023486e80011cca399c065902d0282453c207927281973a140de817f1b222b42020c041228e3dac065841501b9032e02091471ed6032c06ed14f15a20504401902c8197000402091471ed6023486e8e651cce032c67b85a11b8240b4099908302fe069490481ee8197023486e80010d8a45442218041228e3dac7f080cb019b05544ef40cb806a032c14c40418082023e2028f6a80833dac7f0913f011e1d4c7b5913f1fc20104047c6bb0ece1f340a582470496443c89e81c319120a0c11f914b0b76107a020d13f1ed6010403d808d21ba1d64983882319ee0874047902d009e033406e91491b7e2b44209935a81bb40b4088880c819b40b402b802f01ba03ac5688f7522920e5422083e9101a0eec3208579251639bc3d5408f811a43740a08133229e420c04791490826378401783ee811f0e541dd85891bda3782046cf6b032604f46b6902d01d60a2c8a8808d02523fb405e90b71bbe15848a3914b0a0e0eac8a6408d8326050c8a7813d205a35b407580cd2292043c23f849d228e4ef41ca810b00921c2c7f04065912e043a008c55b02864b740724001a29a023c8a48441011a3f84032914f1ed6036486e913f00221654056816901ca00040ce91450d1e15bc0e0419d80ae034c1624169a29a0674047c08f228e00441cf8e2a811f01948a78f6b011a3f8406c90dd028645342ad80110b2a05a477d86b50e863c1c8a583a71c5502367b58065229e02a4047808d228e02ac89f8f6b0b2a45343c287df0d56091c128824b0e9a443c89e91d30b76173c20f914a811b44fc7b58595011a1f7c12382510496443c89e805303e1023e5688141060102367b58065229e2b440a0902d015235e2032c3451fc24534046914900223dac032808f21ba4534220859501863b9405680ab227e15943e68247049644f40d4935910fe1aba047d13f221e0d2c4f7814a80cb3f847b5803500ca1aec061808e868b02348a480110b2a453406180d91ed60a2c0b49147009a0d141a58071006e40b420a849d012607d21a2d14d011a06768a484410b2a030c99941699ed645242ca80c3007601c435586b5260e1d0c8a680d921ba44fc220805d0b2a030c1e68461229615340ce90b700fa05a406986d5228a163489e428ba1ba0d5c7b5408d811a0042138c3cd229505862b0914a811b104c7134011a29a02b48a880110aaa453c0468d71229102368a8808d229602a405580ad229a156486e88e71fc244fc0b0824704a211220b0c0a9015602b48a6855921ba239c7f08f6b088616540618ee50f9902368a6855921ba44fc05480ab015a239c7f08f6b08860e6c04687cd0d6e1d34294841c811b45342ca80c30156091c128824b221e44f48e985bb08b900468a69151088616540088fe11ed644fc01a816122961a5c046828b214105867b58035227e)))) (q (q (ReplayFast.packedGroup 6 0x1a04a0a826f80060562130c577183500362d8800c839718ec74b41a180220cb206fc57f0b450036048862d039606840d18261046a4d549e880df1ce6003446f8305183a168c21d80bf050e043c30c8d9727de33dc074801912d604bc77082da81bf16f406f400d839616cc13083cf24e618b49e893550346068404885891ce6237c2808ef9050e13d44e8911700190986048862d070a0e1ca24939d0c26003c2d18431089e3b1211ad35522b9083610993751785072e10680d90876072c10680d90bc616cc048859d27be4a7446a420d839616cc0d2853b03021a443068c7c839702445c9822b034902462dd89390b6602442ee85b11dde072c10683cf1df2168421b85cf04c2159c36b8527018609bc17d810f114e08d2137c99b05f6043c6704261841a16cc1e78cd4846b40cc02090390fe6407a106c0910c5a4ac42be85a31b6a10ea0e5c0910b6217742be85df0b6618b495881570d86159c27a83cf253a099421d40918afa024494e85b30b62054627a856e812317742b5862d25621684911843b04ca012c1268096811f2a145de87d30fa249548ea8c771a42328c1388c72807b0db429a8bb080570f3c1e385b8802308d4338801103de4e7446b802b004a402c28c830d0c1e1a440e8402b802208d40f7808f039619c4008823503de18b49e888d724e202242118f97075a167c2d8803d054e187c3258fe50a9241d4015403d8026353c04882f3156e0544100803c839708d400881ef11ae49c404781cb1f2e00920e5c235002207bc46b900b0a6e05662d0843b00964a92047c5a1086500ae7948bc28023004446b80110c5a4f4401580130b622adc17985b3012205441008d9f011d05460098a508123004c504402b802218b49e88235005602440e885830b620bea048c01101220f4c41493550ce218b411a8423004a3e5c1d6815102863b4479c4151854e0d8c3258d551e710246008882926aa08d421985a322be108c0128f97012202ac5c9823f17e102467948dd080570044338823526ea00ac0488151277607420a8c62d0a2a0544055830482a319c413f864b03a1024611a8bc306c60742015d3750c5a1bc40128f97075a072a008c671002205640158427004a3e5c1d6816d012205440e5cbc306be0b720a8c025075a05b40a88611050a0c92048c2350dd602420b4c855165e2e640ed8c00812308d4008815924fa02440158025084e3e5c5e1842304c102460488169002205640158025084e3e5c0b693d10846106411a927d087636a41928f39055e0f2c028801303960c3c0aa8da9041a02cc09788670cbe33dc1618aed248e2ba2106c5e917263314097826f10ce040c10641cb9b5204bc0e5430f94762aec5588a5113b22822137c565035502460b4801102b200ac01284271f2e09bc048816d27a236a46f8832484df00ac0088159004a109c7cb8423046a49f45e1826186c62e4c794420d95c62bfc3df8b0a812308d40088159005605a401284271f2e05b49e8927d1b523ce40488049034a072e17882c319ee51444b4416980220564015842301760d9c2f4402b846a49f4015415b8e1205a2015c011046a19c418280ab061e00ac6cf812703962ff41b1864b275a2f64192402b846a00440ac8671086e0c1406c830f285653c4219804d011600ac0ad826f0a2a1a2c34782610cfe0c4430f857106422d3c375820d13e2280c4f98a071402190446289ad141216dc059420d8d360e545378a7314da28ac4ec88c51482083453a4395a3ce15ec9468948864328145388aad0af6287a187c235002205640e8426f8a32500478742618d02182418e415988562e9c4d186cb185a056448085e683a32e4c182416d8cfe1824907401182da19fc008842b004a0eb411a8423050619c411f81d10d163b420b6c011085605b433882351bfe1a041308fad18060bcc3758e4284c319c4008842b02da1a04304802510b6108c18f8b93121505b628b8024802310dc11a80110609038609c89528023004433886810626147c239847b27c608d423c860f061e021c27d80d9012200cc219870d0b6e072420a93130dd605b46a390b3204e435c0708f6282db11bc8a14011886e181c317851f02b64f8c11a83190c56021c18284330156030c06c8091002208ec1908032802318bc11f803107ae0fd420a86eb1c8e36dc7128d5f1c7a394c72b803702da0de4008423586520e5411a91b504c209bc13380931991098611a83290ce21a049ce8395072e098421b43978c120ca400b826b21ca024c45f432190e216e216ec2dd04fd08d61ca83290ce2145c21183210d020ca4304885b27fa483c485809304690c861ca84270846145c194802d00320abc190885b241e242c049826f0ce24e746f643958a3a059401286710652476c28c435788de412211ac32904d609bc21d8235036d0d2e0ea8790833718f42968627247506660cc819b29c90d162738bb725c50cce31b8e0d08324892184c04924890c061008000858b0f8c54242998c6a1dc42d4422d819e08b401c8d428517141425f4271866e0dba103c32b06b232549e4864b0bca1774164818317a225b20f8c629040d06f698c8747279a146a0d3c409223905a64bf898f03b625c2066c53705121a42038cacf16662bf4140830915bd010680f9039043a3c42000c0411ed6023c1fa8001205a00dc8a680d100e2) (q (ReplayFast.packedGroup 6 0x53c0d440f189d24b24967402b86561c5c6f488e7030603c45a8842f005610ca078c32b0d2a06a2071c8db035a3efa04ec00d03dd007e00f809d27f216cc709409d803e038c078401f803e133404e81cd01c70dfc261401f803e038a021c32918062ff49dd81892679007e2ea84c30836010c25e811d0fe20ec424f8475003e476499d401f8bc6007a261c41b008627244e78669098631942ea863719dd130e3278398883712f426884c3097a193c23789d1004a274c20d8c650792088a20dc6670086106a261c4bd098513464e784c3899a4b8404ec4d112a5010e04e84c30086137490b40438986162404e8043097a134431b84cd12be2b741d8837f0166487a261c09d008612f426684c3011a0dfc53f44c3801a47d204ec043097a193c012809d0986333496d94b70a7613341e78a7e8a7712f4327809d0986333496d83b1258603fc33c8633105e1f4c3cf85910bf6526451c44c3813a12f4261853b0c662b741d892db137914ee0218025097a193c67392db076218dc56e44c380860274078c00d1381027625e92e10986010c0128679013a003467f8b1910c628f204ec09d098603c4021853b001a33e229dc0430cf212f42bb856718ca149c7ca8419181103c6021800d19f50276261809d0cf22c544318a38813b48144174043899206e425e853b0c6e13345198a7d0e620f1c97180f101fe194ca4c87d3053e495452e82bb03aa10ec351889d16f2010c04e453b897a193c34e92e1037114de99b8a5c858f14a4550427d858e09f4345856a84fb0b1c323864b05ee180478583f50a9a19b43408d9f00021a2c988843b1b6a2c1c7889047203e09f482542c78a7619b416386090c36221414d8f0b004a16dc2f1935516da02ac5f78537123607bc2aa855b23ae15bc2ee84150a8e10cc4a38419085e514401782fb05ee37742b68adb16222c6c7f48af88adb15b43e98a050af2491c92d82808af3259451c87e9166515b692a9203056e28e229bc53b0bc64d545b680250a6d0b1e29d8025058e4d542f18b6d0ada14de2b585dd0a6d15b633f80250cda15542b785dd082a4f9c219455b8b6e229c4cc93d90c6a15548eb86510bba1f4c9018e328aab246c01285650a93177448a42c78cda1a042f193550a7600945b685dd058e15ac29bc0d927bd0b1e29d85b726aa0b1c5b68f0b004a52ac20a8537086514ee29d92af29f114de2f19355004a02ac05480d90bba15ac217868f1a0200c40178dc705f6049c9138b06858f00942b7806926aa2db40d185dd231d04d62a38cf30a6e04d416345478e7e3c3410e821b203514de679946e8283435c7a08141201d14d64a4928d142514161db8b96897f19ec6d1872911c912de6ae8a5c894f222451c44938ae6243a22dc5d9135902361e7808d078911262748330887b15cc25781e1275110d65a883cf06be10ca213c82f0fa247542968b7f12b9097612e90de883f078415d845309261c9a20ec62923e219ec0ea873b22da099a20dc5d51e45103e4fe810513e508261048cf7128d102e76a9262845b087411643ed8c6e38321f4cd4f1a9105369c0814c83eb18340fa43e1903e37da1d2c62d07490eee57890188247199c2e34087810e048a0fac6051f91014e02981f487730cdc4d243af8c46334a053c039014e3caa1d5cded02bd0e9e6938c50873f0a14000439785de1aa21cac32f1ead0e4e8ac8f5a86db33bc00889aa86d712f432785b30d462f32190cd9f00010bd6316920a8393411c32f905c819b07841468c4f245501961db840a804b53c429b8025104e0c8403280cd1e2622cc3078ee0819b00944e2810e80cb14dc0128d632776045403240258a6e00949dd8d630c96178c6118d1d019a239c17a832103923a6c747802d06d5072629b93bb1ac624cc6118d1d0c960c8433884b7075e181c23d888505f60dac6878977039209a4767436b85f648e21a9cecb09210bd601288b309da4e5c45b862b0c9619c400692ab1846036421d865f1c5e34ac687801b041d00961908537004a191c74480110e090096012818106421774009853705120dac17a89c52016084c00088a71fda0d4a012c3210bba004c29b86910c1e180428c802529ea02e41964367832228aa1a9d0391e223ffc10d897286434e5c482431197564eca073c32b262a192c1ac8353040d028627589610622139c27584bd014252944a58b5106be0c8407380ff2762253a190c4190cae1f4c3c4832086bf00445bb40a1814217744b140a1862212f432b87d30f121a0ca5280a108320c868e389568623139c4ac430f8cd2345a186d1ef070a264a046c49f011a18649f442dd8d460f3c2cf84a527d20232161d3c508e64af418484b8845f0bec11742af8472019a143d3bb2856004a137cff905fe18fa0acc60f0c3a11dc4bb415182d60f8c4cc40918bae047201ec2a71f45003600680910ad615bc01e922929e216c42d983e10de247ea074cc212402485c98191de807b16c4006856b012218b40ac803d28921a0430980030b4610f40e8403d812200340ac803d04de2e4c2d992c51682054201ec09102b22e4c33e85b3001a15bc2b58e2726aa18b4123920924ee11542f488bf050e0e4c2d1803d05f603a201ec2f3007909be2d9843b079e00340a84159a0e209bc048826502b109be048862d04de1a02006c0910c5a00342d0843b1b6a) (ReplayFast.packedGroup 6 0x744315814f03d20c0473f94a7070e068c95882fd0dd60c8c2b08e2b003a0ef45c54323821e0d147fd4301860203149258007059618ac2b7838702a61a02180c0c51a7a159c2b784511c32068c6e7832285971bf43a3856883d30034062414fa49607bc76a85b502564d6c0a78153996e1f142558c60829f001c931924b025616842da935b1a9e07449ce83870272254c0f48152818b16dc18082cb018a074492589cb07f211248138233133205ac1f182012266053c889444983b63cd481f821d1e39106e79a8f1c87f316c40f743898a823ea478e8f331136047c1194345a7b208cc4ec8e32860330dc16580c503a2492c315920b252a150400183010ed223c40f093d8860337b40958d39196e12a43e242cb821e03161a286fb018a343402786a2818b0d1437d924b16ae16dc44981d10fae040c0628c45252a01d40ed881717ea2852062c3450fae16dc0e8924b0c56254c06281e102b62674195880b05960c02081c1d12496497c903821507d6040a062c9530df60e2423b8fd5113a03144334389a4962d5c0e8849f24e6084408143458f7212942508615252a0f3c1d8924b000e4f3423292c303a20d141c38139129e26a40ad8d5d0e4a1e8c1c4895b124e4ee44c04389933a4ee44bc43458b321282165c4cf098e276c4ec89dc83a3251c16581d10996133c4fd8551068a2802180ccb724b907464a3924b13ea047c18080ff16ae1bec1c487c720fa1bac2da8a0503a227ea1c4c947249627d408f830116ae380c76b82ca8603001c92589f5128e047c16591d11c060732165c007128e492c087840f05962c3c4fa89f3140227f408f9237248240242938a0b2616264a165c9f324960b2c4fe810f128e103c4fa8947023e018c80481bd24010b2e4a3840f021e492c31584c524a62b9456a93a50c8a0a74589871f0e560b2c91f832f06022c641a093d115e90c06572894724a600944c98b0d08da1dfc32285270e8e12ec6d785a523e50ae69d390a6848b34ec6b0828520c508ce4a68a45020a289a0f8cb3716720d045a541e9827239ea0e6c139070e37fa0e3d143027e151a09ac135228506b60d6830080cb246451c40078b6e071c00380652496073456989fb03a2252a0e6c5b70b62071c00380650cc2182c925894b252a07bc0e68301173e205c7aa41cd84221bec0e641d1823e0f8c267881921462d5c82c41cd9a9e01020e3c1cd03a207842d881c700ca1984305860f093e4a5408781ef203d07462db81c713f6251c2678c80839b16c42db8a7f038e0194330860f093e043c67541c78b62071c2db8a7f24e6001c330860b252a07bc1f1926902b6448a0e3c0070ae60ec403284530b6e27ec9398f6c82a73dcc1fc8407080245520a7c3ef07e200c47fa40078b6219843078007029e071c51b806523de492c0a9824703de073462e8d3102d20a742ec8e4523d107368f78665039a313468f829d0bb247a20e6c665048e07bc306860f09163154595852d03b607c489485d723f2220469741c7893e06e20a9c6610c16054c94a8aca82a7001c51b806523de492c0a988e118ba31546268b5503c2074460b81c718b622240e6879c83a30ae438f81cda3aa32346ac4153800e28dc03286610c6247bc0a981e1207a45f43fa87250f4622240e689371a522e3469281c714ba0d0434341cd946e054c0f091ef039a132c4f58a3702a60784032903d0fea17120e6d1271bda0194931904882a728dc0a7800700ca19848f78d1f1a6214b40a991ad23f24b6c3be8d2282a7347c26385b714fd053e0038a3700ca492c1d8814f0b6e16c40e681ef02a62e545b88acb03c207420a9c5b1076228dc032924b02a628dc0a785b103de492c0328007076207342db81db28be29fc0e8c4c7224d054e5758153165507366268d1f171a054e14e81e30bdd053e19586610c1637fa013d12904323e32003c6610c1e001c7a2849f00a20ec430591ef249616c494a81ef021600b40138211261e074467b8419165623fc59840078cc2182c94a8065249616dc2d881ef021e159c9ad87471b3e001c16d815a80cb053c0328998829f198407f815280cb198407f860f0942053c032924b1b3e000410089fc835b0a141c4414f80ca19840a789f31296131408f83010ac6425a0a7c065249604144a38201064101960a780ff0cc2183c250806482a7183c2504065a49629142d885b702a619943308631249618a431589f5149a292c52184670ae60f8c26080650f7a0a7c9e88a3e82a747bc9258a52829f492c51340f19e663ea42588f9e81c703c41958de901c61c5c0a78e89088d053e19581a901c603c4274832b0652454c96740f1865606a407184e900d203c419581a91bd2038c015871711ce13a4194832b0c5e053c22492ce829f19f4323843b00a2042c01680ef292632ea078c0e30056177419581a909d24b6496740e3865606a4052c00d0b7100ae19581a90652038c0528565005611cc1198ee1112e00b407692ad03e50296071867d065606a4317814f035a1294250860f0c3a11d423b85670dae4b3c6f380a502a607a4078868f03f903c625084770ace379c195801305e203c416d894b128e27b44f289d9134106b6071832b035200343eb414f81c64b0c96d83cf0fad038e19587171bd206a419480e30056225c29c856511ce09a49618245005a3e62015c32b0056))) (q (ReplayFast.packedGroup 6 0xc8c9974331835e0ddc058864f05f10c8e0589255056a1e2439a864b04b221b443c430185a2495415b80ff09460f1c3e8830100fe01ec7f381af06ee34dc0584301834202c4311807900fa020403f84311d1a42f42e985710eae21a41f780f30c6a45bc2ab908a846f187414d82b701fe346c2e6890c82cb0b4492a81a10d820684194807902ca0c0411b81d5056a0a6c948926f07550c0613681d5057603fc1f042d190ae0b443c4807d01023b6442e81a100f2059419142d1907a1c3c0d7807b00fe0b4445c94d111150b4616885dd03410b4639a8301119e3f3c168430180fa1cd40d7807f25760b46040807d0f123b64168801110b90b4618088ae84b306bc03e808100fe2504a6988f50022144449541a190d206843e987b310de020403f8c98835f06bc10ac0b11fae21a20d7c84f0fa608540d787b30e6a096495f82d106470c0442042d181620abc437425980220c120d7c7d30f661e2439a832305a20c1495f81af04b10c164618fcf11e90b463c4873500fa020416883311f9e0c120d7d1310f664afc39a870f00f601fc19581af1e9a2102198c7890e6a23ac7e782d0864702c403e80810ce60c9c19192bf055e24bc76c925d12490c8e193867300fa02044958ed924ba248210acc2504290c3e378835e83d34c340f491d281cf0034181834f054e0c9c164920701ce1bd210ac21510950c36450878924aa1c3c03e808100f601fc0ea825b056a19e42eb85fd11f2143ca0c842b11dd08563e9873504290c1676c88ee85a301f404082d086031cd497f42dd87c223aa168c8b91db222f2165c2391471096651c8fcf11f10916087862f101106be05888a9055e22847e7889e834302c400f8656816306bc03d807f107a068442b8841016220dc0ed82590e2248c412282ba816302c442781af107a0a3441b41a1908206840d7883d00f601fc006886510d217647a681e30ae6392438841a18596217405881af034220ea165c86110ea02042db886910a614a48e3846d0c820f8c2638bb4842b3f3c42041af90ea06bc8f2884a835f21040d7821510ae0916082880e842b21040d780ff1f9e1cdc91883e110ca50bc41b4203a31643cc1bc9174823f0af403e807f0e5a42ec47382d1059e1f3a058c11f10ea02c41019295107902c60588e0e8407001c27488571082203c03d807f020a323c08281af10963094432411f90c2047c43a807d10ba080c10a8245104a14343c7873b1f9e1ee440e42458406085404091c70f1e1cec7e780810622211c148884a842b001c03e894b117213ac45a846d0a5214343c58783103621a2101c841010201f476c878b0eee1d3c40741afa5263f3a08fc11f10ea4ffc0d78c3708560c14054902b116106be33885b1252a06bc420411f90c221d44208203042a212c1488847106e203c322811f1afa21a210acfcf053e1cdc9188d35106d080e41e832b072e20ec4238857101e080c425917b24863f3a101c6471fb2149c91b41f1840607c41da4203842a09142399353105e1f4c3cf883f048e16241014245848a20fc41787d3042a176412387b916b9091612286330cca176441f882f19de1f448ea8a2b146628a4163c5530a9e438a122c6330cca176441f836c842b07c40dc85d9042a401477581f1147a08560dc85d90c9e20fc0ce90fe84071bac25341f190da07c410185d9042a091468b86670bba28e2122c247037218bc008832d29e908564d5830f146107c626481f08407019c43685dd1472080c32b87d30f6651ac7538227261a28a2101c5dd003d07c64368a3283d30d4492f9428826740e484681331ef107461ae8b6c839b14dc51941c590ce142410b82192286344499341a3838a07ca0b0c8e91eba10147fb41539f4a51444a9414f9b5a28aa09ac8a7202104c625b8a328257049c9b5915e821b252c7bf8867043a076c20d41038ae6080a062c06709c502de0ad93d91e6a0774207408d83060582034d1210a5a0b1a02fc515106249142504007811a492c003805f059603144a58139070e01a42da939d26b6054a034c08d000e03144a5924b00be0b2c09c83851aca068c1c381d100d2053c09a8d3b0c56040c13e8245042207c400d8097016d0236925800700be0b2c034814f018a252c0e8810f18961a8c0868387237e023403a410d80d2017c0a7810f0d46492c16580c51296074431592b105fa040e04688f10d01023640b8bf51c422cea02fc0072496017c3a380c5129628cc2658cb7039a03144a5924b00be01a4046920d020607bc3a3810d0261040e16e810e811b040c9ff810f06620232081c06903de492c02f8747018a252c08783f30df604c4970810280bf017c92581bd0ce203145198e77021e37fc003894b09960e041c38993025614b451e405f818a252c51984cb00d20744925805f16ae043c37d87c70d4604c492f8215228504c637580748257418485481312219017e00380c5129628cc265806903a2492c02f81e90272224c97184a5240e0c341f583cf17ca1d040f78fa9043a44ea02fd30b02564c144c9802d1daa02ec5f2821500bd07a6087894b1466132c9258139061a2f948b1838880d303144a580691466132c61b862b24164a545f285411ded01a661b832b0c5637fca7a8068818b18ac06281e9186e482c94a8069800e159c2b780690a960e14226800e83d3492c00380c50596) (q (ReplayFast.packedGroup 6 0x92e2d8800d0b661a8c8b985e50c96000c3168bef228507f655b820114a104ae6ae8a64821b2cd426f8ae081cf0a0c2278cb081c3009412540af81ce013a04cc6691cbd021e1008641053a3724392871f0f5e1cac04c404f8b620e24336862d010e013c76a85e526d6424c1cb8ece809f00342f283810b6645cc043804f0c964d6c336862d015e0d6408780e10b3a22141739415070e04e44a3810d12a5038609582cd228627ea057c3970cda18b476740878c96021c2d0862d0c3a0dfc025843a810f00341c085b322e6187430d866d0c5a192c2f2827f07564e2c043404f8c9616cc9ad83810bca19b431680af06d24eb429f8183031a2fbc17681fd075e168402782cd01c10ebe30d83ab97d6168a1cbc00d0c96177465693bb1e862db4008920c871300341c085b309dd0e061e7800d07024b6c2d985b109ed013e027837e870317742f194e124490dfe3368cae86f3000c9fd436d86a21f4c3118799023a19a45504357947a21b455943518c6e194a1a2c3af0bd617dc97b43318c5a1d7a072c1e1173d002600480e48233002408c40d38012034a04fc009013d028e00480a2864b0024720432380121b4a18cc0090d110c360048e0a860b00243b1430180121b2217cc009250d0a56004829485bb115434781c085a351444b042b3945a0acc0f089fa856728b443682d10c5e0acc3e9865485a3162405982d117aa2f246ea8633291e28e40b586cf1796055c2158011249214f2168c2d1105e1f4c0b5903c85a316240598cd11fe604140cf42b3a4aa357452b8299a4ee285212dc25b0f010a4e45f856a84b714d40f891e6834f0ca4a0a4107820e1a0c5b481a701fa0a4c2c481ef04b60fd49ad82990566133c4b742b3899e26cc14683e322350a6634180fd07ea041c5b481a726b616240f7878d020e162434181ef16d203f41fa81a726b6197c1f191228527041c149897d0cbe1a0c0838ac516d216240f7949701f90a4e341810705262b145b4858903de03f4a56897c85271a0ca5c80fc834f2fa412d81070d0603f42c48cb51706078c0f78b1d019a0a340d3911884fb190422d425b846e1a0c0838b690b1207bc07e83f526b61a0c1c980fc820f17743368a3115362a742ea8dff0652296c08389fe84b333b432f8662849f197c7d2424b8bc648a448d85dd01024d5474494fb018108de32f8006842b197c7cf420389d2001a092c2bb0cf21c943d193ca81fb2a842ee8aa101fa049405985b717da34646898ab7164217549e587a70e52080c11b8d4d042908de3178bed164207846ae8c8b24ee2e1c79d823684072fb459081e11a32175455b93cb0f4e1ca46ae8c8b239a080c6198927046f311c301822e84072c842ea8202842b2e845f64203837232a45f641af911a50aa0d0c5d725d505961aa83271f5a0eec7ec40fd81fa29ea073c0e7040d03f607e85b302ca2a64033864b06b217942ee81a10656081c70d803c834307c41c88b3f158a2e845c24165801a02cc00685dd026b09f41bf810e81fb04d409280fd17ce2fa47eb87d30bba047e9018a3881fb05946428c870c6a03f408f4165853e2a644ff81e10fd22a6a09ac64f0bba08bc00941258b6629ea08fc6530fa649546ae8a5a81fb078457b40f386b20bbc323869116c6083c98f40b1801a13da055c0ab049e094474040ab9c76092c71e409b89e60d5a04bc2930c0253d2040c09327bd01fe17d807a80fb0094237402b805615aa03dc10f03521e0409a407981424b8a035c5311335002600487d30429002610a884105a21cd438781a100f601fc7e7800900d622847a683050afa0c3494e406b80120b4439a81a100f207540358305079e082a035c2d1001201e439a8fcf00d501e639a8fcf016211fc3c492550f3e068403e808105760ad407f85fb0bfa17c416e83050b2e47841d886790fd6143c477406b83c2220a004c16505a2002403583cf03dd01ae1689255035e00240ea82bb01fe0ad42fe81650e1e01ec03f92bd00d6228ca67888e80d71e24387807d010201ec03f850f0cf2096c41e400985a206840b2800907a2082c387807b00fe21947a6883c80130b440d0800908520f04219400980f24954168823702ca0684040807b01e6025c004806b000a0acc2e78fdc80d701e40d080970476005403e808101fa10c480682b32161002603c81a1046e025c11d8033053a002404d807d010203fc07680eb057602ac742811f215e01ac79e90bf026e049208fc5cf034102ae03c81a1047600cc07685cf1dfd025e14e85fb00f2096405580970e5a03b410180328157068403c807d010201fc85e85d301da1d5a04bc1a100f21094218820b0532080c01980ed012e4a0c19280ab023d0a6617c80b084b317ec03c8259053210c4101801485f3019c46e4299810201fc88a82b32069096603d807f1fb60acc0024203816206846c981f9053221a2079c0b105a21f643d787890e6a49540d08079056e03fc5a080f3115a364c0fc88690c6a4a2c2ee825881e70b4492a81af01620adc07f8b4102ca0ddc32784a3060203cc21882fb040503f607e81a0840706bc03e8081218a4fbc18c820281e7068403e807b01e63f4c07ec313226103ce03c81a1047600cc92a81af01620adc07f82370c5e19bc1bb864f01e603f477f85d1030a0be2079c079034208ec0199255046e0c4c18c80f30662) (ReplayFast.packedGroup 6 0x192c61f8b17040218c40018d0516fa15dc5ef85b30e4a333c24340af810e191c55b80af1322192c318860f01d2177400192b30b66059414e818516522b3c59989fb15fa119c2bb812320d61f0c20c8b210a4e14620c2c29d2566119c0c28b5f193637345ef418588ce08040c28b7517360f8c2bb8c970f5616aa0c2c467297a1c7c4898577157505965778c1918be000c2bb8b5900161c7ca5e40e98c96191c52880870c8e2adc05789910b6600446198aa9053a2a7c54286690a521f0c2bb85dd1575021e3238ab101d2021c3238a08810f191c55b81350bea07842b98991010d04d64938675087903a6323864b14a102be32391730c9602bc03385b309c502be32380af0bba0a2a057c64722e616cc33386471a8e06740dc8fbd03c21754561407d8cda4bbc108400580fa0de400240979472175c5608a39146e3fe459b401f8bae34d451c40058bba007c002816518d601f404b80af009e03a40c28d16815f4a745a083cf08b1025e2ee807d1daa025c93183c4812f059403e80970c5a0014057859f026902be057807c82cb177403e80970c5a00140b241359daa19b468582bf276d025e03e800d0bba17943088135064e3eb4836823f005a025c446885b050d04d603e83810372192c0028c6b030a30ea062c6a50abd02c622a869080fb177409a807d000a1a0c18a83f501fa19a431180b106a2081c3e99255034e14845a787988163001409a807d0d060c541fa80fd00ce46dc0588edd294a067c20c83ed11ed02c6033864f018a2c1c32887d324aa1dd497980b0834f23dc098419f803e19443e99255034e28d209ac135062902c642c8bda80fb001448381af0e7a332a00bc66d16ce10ba002c64f000a067c29f8017108617743458b6d0b7211cc317866d069232444094017836219fc0cf8005002214fc2ee801724fa260c01283770d162db416e8501018638ac00f807d0c9e19b408784f300422d6c81b9009207e413c82e83d920b209ec0bb8441052a092405841b1833e0014008853f0bba005c00f807d004a193ca7a810f09e600846ec40178656005c5b685e5263a371446841a79aba4d2460a419f8bba00440cf920b0a3a181c30084710a361a441ad89892639067e0d380112792019c0028909004a146c5a7819e834f4f240088067000a00940a48b4f003e46dc32887d30f661cd4484819f0a32292c5578a5f08320c2ca1285c0833f11cc0dc8c38830b007c31b86510fa64954090808f028b29842eb8a10824328e42eb8a0c811f0a7c0478d350bae281a047ca21142e097c50f407d8cd6199c63f87070ced001604780250c9e13cc047810f000a0754012862d0c9e19b4905868100fa4f446818243266a008481b80b1833e08a451c402183723cd46fa8e32800b02c41e9866d0c5a1a0490580050c1e013c01093ef07061a4428984368043023c336862d0c9e01f408793d101620f2401284f9000a11ec010835d20d20574a018dcf013605448d040058c9e18b4047866d0d0201f40588025079213e42ce80050d1a192c1e993d1021e482c010838727de497c0788fdf1e6a026a078c23d048200b45fb40218c9e0082002d4ed011e009432780b1079213e41e9862d27a2260c336807d2416187c3ff893f039e00147e8851f08623f7c5068a0f1e6a1d92002c08f004a193c05883c909f253b41e9862d27a2260c49f81bd24161ffc0e7807d0d2214fc711851f08620bdc0878fdf1e6a010416d80050f2a3c72058c62d011e193c03e866d0d0200942d1860d0b0202c40788691024202bc3a34121824202bc6d841218b461604087864f29d608440908233013503c63368359070641a49968d9b041102c601284f2811f0bd41c0400b8c824ce2001c003001616843168b5281070f54058403f975a080456f400b8106069c1bc85b10016020c1368013065242e41798001007b07f4504400b801a0de4041832911a2002c2d1861b011e09b42bf835f0c1a42e42d880110b6600f41979225007e0bec03f84f922e61b8483389d526e100fe00585a3010609b42bf835f244a043a005c3cf007e043c041832927120f4c1e1890d079e16c41bc88d10b66003404782fb00fe0e6427c86e1001643dc8338955029e109c8a0408f865233149fa88db035634fc1b0831e810703c4041803f011e09a41188eb7086d03c60418cc7011f10dc215844a810716cc2d8800d0106168c30c8f9b011e02c627b884c811f020c4cf85b30b62003427b82cd13f645cc1079142810716cc0a280b1010600fc00185b106f200345f5859d079e10c427b927322e608ac9908933011e4c6c31682d7030a0e92047d173036227ec047865d0e8208740784145800618b480a86808163367c2d8803f06f2004c55b800d0b6613dc00986a30162329c6138ca1161209bc88340b1a286282201fc145007e020c109403f8b6202c435185b3001a05148b9837905e6162412383e91fde449c00081b3007e3e2c67a81e6842716c405886a30b6600348b9837905e6024c5b680bb017a084c1f88cf51eda27ea058c5b30b6202c20a2c5b30b62003427b85b326b616c41bc8145049627ec0d8c2fb1ed905169aa85b1001a16cc35191730c964d6c316858905ce27ec16688671efe2fac2ce83d318f606c40a28f0501260da65b683690a7e4eb2173d355228645e49ba82cf04d24eb4049853f16d9))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc6e180a71b7905d60cf83f500b206cc315862f1ad6360c6c68d511b0e06ec22184131af601742798fed1ade15346ab930b08c205d46b9876b04ee0c120cfc1b302f318ac317935b033e0204315862f09ea24c2084cea51ad60d1c75040598c5a06f41b98f0103de091c57980591de236347558ee31cfa09d41ff84410436042202cc05902f212c476d8e9d1af639b40dd844304ea086c17c41bd836618b433f862b0c5e06f402a93751e5e099c0df8281001605a40da84b11d3a08746bd41bf9cb212c472641bd8c5a18ac2dc83f5037a06fc56f8ab70c8215cc0e785dd1666480c3d5928b0b4e201c2588ef11d56396413a81e30211073e3158ab70c5a16e433f8b35039e3bd472c8415050210cc0738266839f1994320862f0c562c5c2338adf0c4212c4299837b16420a7c0088afc837f06f4317800b21fa19443ec87af037e2c4c58c8573036a12c42d341bf8c5e002c87e86510fa606f49aa9203037e15ac0878947081e281c7778dc6837f18bc00590fd0ca21f4c3ba867f0c5606e40f8897528f6099c1d880e7086506f6316862b0c5e2cb45888adb165618dc0058651165e1f4c3ec81b50f5e12c42d389470bf612ca0ddc92d01ae35aa0d9c4bd0ace18ac317846e835f002c481820516de495c0dd416f83e20be202ac16f00aa357c10d8e3680ab087402a416f9ad638f410c8e60815702ac6d08d9904923672023c16f1aee011c6af419f89ea361a0b7c03b0072392a078c01101e1039631582fb1c5a3b1c09e80e51af2371a09bc62d0c1219fc3158eaf1d7e216c4d740e59bde35bc09b8e2c805300a475740cd935e3aba040c081150102ce7b290d9026e41fa040c19f11a603340e78247016618ec0728377065602042bb81af186e2f2c0de8a7f179e17540b78cd90fc648ec5b9850313f61ea40bd8919037d06be04080cd13f606f45d08a7e8103020454140e581ca06bc0408a3881cb067c2d88a7f03d627ec3d581b3019a4db47fc80e483d7067c2d88a7f0c4a06bc04080cd11a61e642ea8a38835f27ec0d9819f148607ac3d58f2d035d07ae0d98a43033e495425781ae836702cc31d8081039e03340cf85b114fe2f3c2b981eb1472175437c81b316e6089c1ca41eb833e27ec2d88a7f17422a0a0d9c1eb16e502ce0cf81af01662f54314808119ca033446985d503fa1f2a040c081036507f63d193cb13f502060cf81cf010219bc94a4081810207f45334081839e19bc0408a67252a067a040c9fb010228b40cf85b114fe0ddc0e780b303c208242b38157253d08261bb895303523eec86b84cb14f902060cf85b114fe28b40f0819f01020ddc4a981a91f7605ae32f90d08103067c274810f02d602020fec1fd039e0ca45168a5703aa26ea0fec19f0cde37fa0f3d2990601073e4fd81bd14fe073c59d80cd11a6040a0e7c19f0b6203344698a7f092628520dec5b1033d06ce54380b3833e16c405940cd819a28b20d8c67926c63fc474b87f7042e1eb494540cd819a295c0cf85b114fe0a7c4fd867927960784a0f40cd819a067c3158298819b28b40cf85b114fe27ec70387a70e5252f452b819f0b6229fc70387a70e52077415d93ff14ce03347b3813d12a506be2d88a7e833f2a140d9800d036229fc0de81b9033e020e40f89350105067e0d781b114fe06f40dc8a8506a21f4c92a8a2d142a0f1407f819f057506f654281af037a188c46983510fa61e6454185d7142906f60d8800314fd06c60d88a84835f2a140d781b394fe06c61598952835f06bc5168a8506a21f4c92a89fb297a17740068a85150e295c0088a7b1e1229f20d7c0031429067e0ed89fa830b197c9ad949c8103197c80f400b8102002c2ee81b9030a199c0918b9114710616040800b0b12177409a83510fa649540dc8623007e1e642ea8b4f1472281c0f0942f056a298414d836300220ca43f6400b8bba002c021c1350006013a005c5dd026a0d443e887d3010206e43118a8d155e2ab451a86670aee18d43cc9003008600440058a5e808728d454c84691226010c52f416580ce28d2091c6750cce0d1451c40e9855a447a064c4d918b102060068081004a0d443e986230bba2d3c05791cf0f3102be610921710da47d2043c067149502069aa80af0bca178c2ee8d63004a0204060403f8bba00fc03293550d1645742b5403f8c8e192c09a8601007e02e4a7a403f8c8e192c03280e9004a04d46198123007e2adc04391cd0c6207ec06480b302ca0edc471829d149e265c623416598ae344c14e8523269a2582064c0650c8e192c09a8025024603a401f868307ea03f429180c918ae018c4b040c98c8e192c0328025026a30cc091803f156e021c8e680c9149e52145cd40c981d20194012868307ea03f429186470c9604d461980c907620592064c4330cda1804340832d0d16032201fc135007d059648a84bd18f100fe55b82f3007e0c8209ac0050025048e006806481d301940068065004a191c32580e9156e30cc5f08c3f19fa04d458b40e98c96019c546406580ca192c057c00508d5021e2b985771a6501960dc86471322021c057806500062ffa032c64715be192c55b803f175a367c00082f30656177403240af8c8e2d243258ab7007e2b7c31880af0f421eb47038bff0bba16cc51c8cab17a502be3238b490bba44ac51c4087810e02bc2ee8647156e) (ReplayFast.packedGroup 6 0xdc54f83510fa6480c54e40558a9a00dc54f80051542015401b8a9f000a266c550404b9532218c2c54037806e012c9da8006806f012c01b82ef18e203cc2a0808100d227fc4ab806d1f19012e01b83390102001c274829105de012c4ab810f00da0f94788404ba402251c56b8b0d27222bda01bc057153e00dc023c067153100de02b8a9f006e0de452389031432076c4ff403780ae2fb40338be706f22cfc5d1807317ae003451980051542199431c85b30a8a175c51c84d50ca21f643d787010fa61dd404089ab15ae2fa46cf86a704022ecc1938037013e082c0ea81ed043e08840258255008e3f8a04fc3b10bf21232039c00515421ee45d98be90d4e2b5a031c5b30101015e518895700ae001c2db8081097a018c2d88c4315ce01c60f0850480c716c40314057800e015c2748a8880c70414233917b00c61c9c615877b23f9015e02b8aa100df041c02cc5b11531015e54b80070b6e13c44ab8a470a5e1ee452d40558d0601a2026c1dd29c5011e41787d90f5e18cc1fd85ac8077193c01c85dd045d00e60438035857a019c01a8a6e806f1614016823b055a03a408d936e806b00d415e846a806b0af40338ab306760dba014c4030101002601a80590c0e00a428f80090d1e063c7184009806e00a4315867f071a029c75a8ec705f6015c75c8e951d5e0004716843f0436002201bc607006a00a428f805908aa060c36185e5088d00a602c8455013e00d4053804707ea18ac3178089006e00a42f2868f0a7e009406080c30072239c23784f31dda361c73c8ea91dbe3b246d58e1f043609d42208173109100e604f802900b2022422a80370a7e17940608025008e18ac31780db086213cc20b4029806e0164014842b028500a601a809f008e029c073816d006e106402c862d0cfe181c01c8539097200a42b28417076210c41e5826b0eb601540558ac911fe2b3201cc05908aa029c29386010c1219fc315869f26420e340c682ed05e604da014c0a7013e1804304867f071a02d407282e5005100de044805908aa182433f8037049a15043618e311e42063404f80a70c5a1804304867f0c560a4c1c680b505da033201bc41900b2115401a80a70c5a182433f862b0c5e002c2ee868f085e0c7c1b9916100aa099c5968b330502491a01ac059010a062401a85171c62177494d8b6c806b10cc01b804d014e01541d88037044e01643178455006a00ec0058ed0806b027c03880a700aa011c1fa80590a4e00d474e8e6d1c9a09d401c84ad048e01ba01ac09f0bba16ec02c8189006e3324141845500e224b420a8607006a239c2b7932b170203c201ac0a700aa027c1fa8059019e00d41cd8072806b00d401c8d9880e7111403986ab0e9a093427d8420819f029c02a809f07ea3a847388e4f1b4e09d401c8251095901c601b805903120214023809f07ea35ec6bf8445073601c42dd85e7018611746c14071814e089c02c862f08660ec422a8ed1001600ec02a804d9d6210da01dc62d0c562ccc7d78b2c806f01640c486050c5a182433f86070ba6050c18e8037019e0164293867f1abe099c0374037807619fc30280590ba6050c0c485270212099c01b806f1c7900de02c81890cfe182418e8037009a045a01bc037007204546db404d84ea19fc13380a700aa027c20a892d02920fd402c85270c5a18ac317807323921aac05592b9009a4fbc2b7806f00e2395c0d791ca822f029c02a809f07ea39a472e82771c6e00e412484ac821319fc304831d0c5a181c067cded0eaa421201dc0570cfe182404f80470c0a029c02c85d302860c740c483f5007624b406781091cda39d4734844104ee0c640bb8fed1bc9042604f83f500b2149c316821b04ea472408b82470d6607bc38d829706ee01bc78b40cf813e011c30280a700b2174c0a183f51d4a3a7474c8e811cc2110413c831902ee3fb46f5403b806e00ec08a8dca814f011c04f83f500b2149c33f8af31b3e4dd4133806f1abe394c71e8e4d237a38ec7218057088209cc16982cf1bc6391c0bb831880df18b4315862f00dd011e02c85270c5a19fc315862f008e029c57993751abe099c037c281001601ba053c047013e104c6c3867f0c5618bc0538d5b0ade033c1c68f490dd1033e04f8413014e15bc16e8058814f029c02c84510306033c14488e70875033e02c81830c02182408480cf05d90426023867f0c5635a477e40a78822027a037c99b02d1011e04f8411082624b40b783f50c5a18ac3178f011e5e15841b9804700aa01cc35a874302ea351c496809f07ea011c02a80730d6a1d0c0ba854d0ade064c0bc806f02ce3b4a037c09f07ea24b402a80730d6a1d0c35592b90c5a18ac08483cd1cea394c6fe8275239222ec053813b00de091c455828082f337e409d894682eb027c1fa8eed079a3ba20b7c059031a033e1758f00813f033c0bc8081013e10042048eda819f05e4040809f02aa236204fc1790102360c1fe84031af605546bb406f819e01ba02cc175125a015c02c81b30c5a18043158607013e3aa475e85671dda3bd4700930b05ee0b4c2218fed1d921a4473c851b02f609dc36d89b7043605ba04fc175125a015c0cf83f500b218ac31784f30a9a15ac0dd8def1bd637f470282fb08860e142308df30ed609dc04f41bb8c5e0fd431686fd1b7e378415e802d1bda083c02a8947081e)) (q (ReplayFast.packedGroup 6 0x103c4a3413b859a105c040406f8c8e19b48ad8d6301b5006600d8019003a01bc158847d009104b6096856e802f009400940098012005a03ec00900f904de0048812822f002482841158012365207bc00901ed0446004887a821b0024659410980122d6a083c00904fd03f60048bee81e3002496b40ef80123a0a075c0090dc503a6004944881cf002483440e580120eea06dc0091109034600482e0819f00246c740cd80122012065c0090e39031600485ae818700247dc40b3801203ba050c0092411027e00491fe80d3002434040498012187a01aca59020a28a200ac5b70b66005404f80670092001401a4049802a2c8c04f8067236e01245bc93f900260f1c065865100d21f4a04fc961002a2c8c0248013294a10640a582f71b3e04441d3831114a10256605829f193d01e600494f480d31e2421984190901012602483c7058501268df8015078e4af42d98009009219c4184889700d21a2c4094069801219c4326881280b30d443e992550666073200ac009078e01e421c91bf16a2027c11184e7014213ac04a8433000602cc4568015077e07cc18480eb01860bec0d485bd1b1e192c0348423002220ac02c80bb23d901a62a0806904ad030e00486e727a2458438c40b380f246fc1e3822309ce0284275809508660fd401686fb22ee4af430a8ed70012185437d802d00062d4417d81a902b221eca2881f926ea04a405e842f0b76036c8f386cd09121e0204bc009256101e61e385b300f24af48df922305fa19c41848097250620aa04bc0090092192c409407980f20b04a52407980120f1c04b84a50826033c251861908ee183c23284bd237e039c07280791e1608e421c84330852027c20c866f00260fd42d985dd256207bc06681630a82030c0d380b30036083c43d8387018a1bac7b08069027a40a2059c00903de4fbc0e980c50e5e4adc37585590165025e00491bf078e10e421984290092158420b84e70b96027c33783a30c3e192c2a080a11d0a4a0c8bb80971daa16cc375806901650316068828102d223dc29580c481cf0f1c219842916f603a49e740e58012033c1e3866f01ca039c78584a300f20bec43d8b471acd039e06783c7086610a407380e99e020e8a073c009237e3a141e38439086610a404f866f0b760fd49d585cb0c3e039c6d2825b1e7e036a073c5b303dd039633780e481a3433486990d521b23d0485590cf04e603444eb40e580123b3a06dd0e721a23d1c11690e8819f0f1c2e78432819b162c6a689ab12862de2061c0130e3e1ca43c387dd0a160d4436d409f8c3a24fc02484a280b311cc9278059112e209c0ae40979af204a423b84a280e3002c1a887dd0e961f4c92a864f134e26e44e99337299204fc4c5406f803600742c3406180c20204006806f001603240dc80710006195c3ec87af013e417c04b8d16813f032432b87d90f5e1f4c92a81b90016459c68b809f149e3f04510409f8bae27c450f8ff9141d025e001809680e30184001806100e2082c93883ef0c9e01bc00581d50102003406486370ca21f6438087d324aa367c04f80c3021a03346028baf040220d411040cd9b92294a061c06100de01c491180130102003406480b58c6e3c24328409f94663724524408783b628ba038c06124e616846cf864f00de00340dc808101924c040e288670d7a3dfc4f882531a2d01be030807100de15f494e927107de1684327800d01020bdc27b8ac680e301840378071078a4b14a6e407180c201bc1c08b9280df000c030c06700c200d601a8a4a80c302040b2806100ce2734002806f0fa649549ec93a51495018604084cd00c2019c0028ab280c301840339285010e1f443bf80131f6a256a037d28518d10186033801114be00140308a4b06822aca030c01100e21f4c0338081099a0594037814900c101c604084cd000a48d4328406f8e6a0c1c52f406188e6001428d85270b922aca02cc1c1030e146a02bcfa50101011e7518e508027004c4ab4037876e0202009c037008e004a01bca31006e03f4341808100262b640048057006e03f441f8a190c6e2a24247806124ee24ea02bc037010216dc54f4037806e0fd40528012808f003454c4037808e133c01b801307ea362454d83e3234227fc03682148097379c2b34047802613a425e8a3113fe2a2403880588027011c00980370352012c54b895713fe065c2db854100d202040368f52809701bc009c013008f00dc5354013952e2a7c02b80130096296c01b803b1542011c1a887d123aa2a640f88a1925ca259a025c0130bba2a842be8a31009616cc94e808103aa137c49487d30fa249543bf82b50bfa2a6c03492508097004c2ee8aa10b66020449487db0e722a22009c057006e0b7c00983510fa6012c52d8003061e013c61e809f0f322a742eb8a18813f48940dc404b80ae296c01b8a310076027c33c804a813f30f41a887d305be1e6454c85d51539015e518805703aa027a055c7290fba0d4202bc057013f357439487dd06a22a7a02bca9f200201542d9800b01022a8426f83370f8101563518877168100de02a8a970156027c01b8a9f06a21f4c92a80051542015c41f80b5297a27fa05ac00d1909015e02b8a18815700249e840a783863b545a1409f80ae015401b8a9f06a21f4c3cf8a33001a185a039c00924ed015e02b83791531015e004832b2562) (q (ReplayFast.packedGroup 6 0x106400983910a15008600f800506a21f6c2d98081001a289450d8739142d007e006800b0b66177400f83cf2446056200fc64f0372135c50b8b6f0fba1d2c3ed8797001616ec01d8a25142620e450d811d00d606641b785db067a0cfc186400b8016007c05a80ae803f007c033804506f20082022c013001602d403383c501fe0162010c0210016007c03382a7261a0c9c42f834f17824e3479882ed0c1a029c94e402180c2019a005c01f00ce0d443e99255016a06e402a80450016076c09182bb06f216cc04080c90041002e0228067003e0de41a887d324aa02d40dc86231442199c0058083011e1e62005c0670016007c1bc83510fa2475405a8011023e004a041c623028a1e62022c01f00ce0de41a887d30fb602d40dc800b0c4628e40228091167a28cc2d987390101011651c905f02262d2a00fc00b003e011451e8a29016a0d440228a330fa247544528a2a808f005404140458016019c04c801f00aa000c1a887d324aa0514a5e8046803f026405a80670016015407080030cf20d443ee874b0fb61e5c3e891d50fa61dd492a85b30022020400984d925e2216402283b30242040408f85d7003e29cc4358abd154e0a840cc90df08ae0cf419f8324823f289450d8995143d03860338003013210d450b85d71521026600583510fa6188c04c836d0f32004464e409980ce02d41a887d324aa1f5431181b9078a10d407f81cd013202bc00940b5801a019a057c067002a11cc7e3884c80cf002c01d8067156602bc01d80b4815f20bc3e891d5015d02d60088a5f146a1baca604067801600ec55980b50656019c0058b930456266c293831a816b20bc3e891d501d202be690801280e301c41388a6e80e300ec52f406780762a8c41787d123aa00ec033807114be00440b74071905e1f448ea803b00e2229453740718cf220bc3ed87970fa61cd401d8a352982075438c82271c2e0cbc1648193254d019e01d882f0fa247540338a5f023a00ec49e8b79058e1b9c5374067807604740088b788087178c012807926aa4f7c976832c8017010c00580638c9e02ba02ac06700c601c402a804f026901c62ee805580aa282a031c00300cd015602a80e100e2018c05a84df010200544fe40b5816a01c2031c0710a5613540da40558076280c4f9806306a21f4c92a805513ed026e1e792bd1e12004a02acd5d03aa0152031c06313e627dc04d8633027a3c6204dc00b1415018e03884df00c501c6033800d1401019e01d8a0280c316cc0304041a57a004a01dc375002a002c08f83510fa247543e99255007605c40208067055e05340098071207a07340f08833141501c600583510fa2475474f88330135019e005811f00ce00ec03881911d3e0dbc197833712ce00d204dd141151501c6087864f05f6026a020c1710cde005408f810f00160d443e9877524aa00ec2c4864f00e6055c050801305f601c40b68175266e21640208af482eb002c0c88e9f04e200d601a894e82e3005408f83510fa600ec039920302e105ce2de806882e34954719903d266e078457d4165820e0bb20b0c8331479047e01d811f0bba0584039815702c905b6337806902ae099421d85df0b72105492c931082c3047c33780a10075047e1a8811f0fa502be00a85b8807705b401d806706a21f4c3cf80050b1205c42ec81f1189e0b2c0f78a3926aa1b645a6930f015e005404083eb0dd6166c1d88160815f02bc93c853c82e305b451085890dd6283401d82af06a21f4c92a8d5d1421046e08d816f9066004a0b6c3510fa61e7c44485890dd5044630a811082bb14640094097912e004a023ca1304e2289201dc03b065a011c2c48097169d011e01d832d06a21f448ea87d302ba011c0f1816d01d2188c5d487990e6a004c508829f1426289427f94e682db00ec0b3c32d00f1011e01d832d06a21f4c3cf80472726025c51c404780760d443e987b30762059c51c8a29008e28320b3c32d00f2488c0b2ca2b06a21f448ea8013147a36cc514415d80760cb41a887d123aa1f4c92a879f0b2617ec15a8079145228ac1dc8a3c8077162401d801102ba004c1a88a2502c71f448ea8d2082bb05741a887d30f3e16242ec81630dd6166a0b1c01501020d443e98c4f1296139400883510fa6313c3e8877f0fb21c042c4801306ae28ac25a83fb009a27ca057c0af06d905761a887d30022004c334815d0bb2313c4c692171a2d057600983510fa61dd44bd8f3510b2285a0acca251336052600985331711050e0c08c62827f23cc51d41338b62347a07ec4ed000d0386008801280fb19cc050406fa336465428390c080a716c409f865f00a613b404084e901c2389c0f7810f072602dca4e4053827e014c276808109d203840a4806f1cb6370403e82f126b6061405b839280fb08d42b5406f8c8e1a44336806f073a4e72037c025027e13a4323805300fa05242769273010219b417885a10b3a33dc0a1813d2939014e09f865f00a653ec09f84e9004a191c33680fd00de16740a4406f80a6186c09f84e909da21f4695814880a704fc276864726b64eec6b194fb09d20384012866d00de050c0a4865f057a02040298845197a0e4c07e82e9000233dc994894702e20d34099844301ae09d40f38f2a8297093c0404149827e13b4040935b049d050e040916501660fbca65824e827f03840128548827b) (ReplayFast.packedGroup 6 0x4bf43d38729064e01240a64019803205da024cd5d011d00ae04081ef0dd6219a002c5dd000a01cc004400580d60124002800302ee01cc0158369012610ec2f68436800b0094024806b023e000c0028176809301cc0358025040e06a42db808100064d6c043894f1296251c14f8fc50136276c02489e2810f16dc9ad8025040e06a40408003010e138404a814f00860f8c51b40958b6e02040128003040e4d6c04380950b6e02040128207035229540cb8258812b13840d4829f0136010c1f1829f24da3f0c5024087835228cc52e829f012a021c04dd1e71f863a2a04acb271f8a04ca035c073040e009402a85b701024d6c0d48f7700d602546928087899e021a04ac05509c22ad4043c3e3008501ae02a89dd13d201261f184c7008743c432f9104807b00942a14005800a4db2015c09b00aa05dc021811c8037057c6a280f9009100660ac936c801300ac323801b0cda16c400485dd003216dc040935b007a19b40354079810216c432f80951f490026004801b0056191c012807919ba3a24714870480f3009401580090bba191c2db935b010216c4336807923de367c0c5809f28a2126408b8887010e45ac67b8e34813f367c0008e7b128d021e1b98ded01de027c158407985e2002601586470b6e4d6c8ad9355003619b403c80870bba002405383831bfd029e003865f0b623c54219809583de02046e0945102b60e4a043c0070cbe191c0128cdd071d01e605681d1280901ae06583d6809348bc024401b8056191c04380070cbe01e400d85b103de19b40358081011b1bac1c940878036059a03cc5b70055006e01585b7005619b494a8647003617742f185b1004a4d542f2807901821c140498437087609a41d68ded013e06da03cc66d252a3bcc03c407d813e068a03cc2f109e247ba035c11507dd00f612782cc80371774015864701e211cc280891d003611e42d8807904c616dc1eb843a8057367c015800f00730bcc01e8000805717740b08055028a15dc01580df01c201c40a68643054a175c01c89910192170c3da84670f6d00e600a83810b7100ae0b080550aee00e41c0817702c604ac9d4802a807318a40b08577004a06e401c8087034201aa01cc10102c215dc01c8261014d00e60b08bdf0e4a1ebc448402b80563574043402b93b235740534025804a177403e802b00a600340bb80550aea480c3d581610c82169c1f18081082a10cc0ac8c9280571774029866d00d248a448d8039005600fc348407d8ace246c48a40439f8a02d201cc00302ee010c01c8181001e45a40078181008600e42ee805503564fd434780d900fa09a411381d9087501f60ea9247083224cc9ef4043807206040078329198a06ac9fa80d90286421c0ea8055000605dc2ba85d50cce345496a81b88073003c0c0807306e21774021400f801e0de42dc400f801e00e402a400f86f205dc195800f263a05e4468400f811a02f42278455012a003c2b5807c801f0234227800f070a04d61958172812b0044499407d811a113c007832f0bc60de40bb8ba5002a05842ba86250ff2199c3208149026a1ef4391807d0129003e00780a0811b00542dd938122ae0b240bd82831da2023401f882082f70de49c085bb22ae1c641b986f7014105e6113834a827f00340bb4005800a04fa0bbc005156102560028094807b001401e407f800a01fa0bac00505a101ee002807a82e300144b0416f800a0b120b6c0052221058e00281f682c3001455b4159800a0a020a6c005180d05260028c32828b00149594135800a1b6a098c005244104ae00281fa824700143a24121800a229a05cc0050171047e0028d4c823b0014465411b800a2822089c005155104060028a2281c300145dd40df800a2eb2064c00517c102d60028898815f00145ce40ab800a34b2053c0051831026e00288fc813300146054091800a29d2047c00514c5021e0028afc8107001455f4071800a2d22035c005159d019e0028a3a80c7001456f4061800a294202cc005152501560028aba8077001402781fa80430f0c06f401f88e6004a005c673054e0122002c01f00161774010800b000a00e633780a0804300ec010807100762aca010c03b1566002c01c800512ce0cbc1b7401f8006001601d8005146a002c00280550afa17740068b6f0fa61dd400f820b0b664a741b583b1010206e402c80610042021c978848d002611944404061a43a2f8a02cc00b003e16cc105857d24e6003494e864f09de219c0404021800a002c00f85b3001a28cc2be8081253a17745b787d10efe2d142698b3c803f00140068a33001617745b787d123aa007c00881610025007e002800b0bba00345b787d123aa28cc51e800b283210ac0b7400580aa001400f802103b600ec9ec80ab05750086002803b1439007e0318005800a01540ed800b0bba0d443e99255001a007c09882bb1aba1f448ea86d90b660fbc040857d0c9e008409584ef1e12046c0099375085650640e2402181fe026c532401f801a002c2ee800500aa076c1a887d324aa0aec07f801f0c9e00442d98013010200841e78045a4221292010c05503b60d443e99255056a17c42fd87d90f5e1c043ba802114ee2ae454a828d25e208941fd85a68043058c1a8401f8606002a002c01f000a002c2be800d00c20d4411c87d324aa1e24010929d079e50649118ce90292)))) (q (q (ReplayFast.packedGroup 6 0x1ba02ec003000e13ac1f983ef0295016605994ca80ab49cc8c380a72319013e299852913c101260368f84808f44d489d80c9227101162db8002805747048e280b11f4d00462d88002801b000c274800d01c615ba006c0030b62000c274820324ba18547a286fb025a3ab43904003802200340158011008e000a01fc085009d00f669e80168067478c759402b8066102c01540338022003400185b3243500ae00180111682000c008800d0b42011200bc01f02b900462dc80150005003e05d924c8007043c090800f0372000c279846f1bb60cd402c400f801a005c007801103de056405280a10a9a043c6dd902500d2039c1c39021203a403c2b780d708260394811876b00ba11040694011802e003c01981ef007a004401981d513220014001802b002e003c019800d064e046c02481e9007d012600b8327047200fe03081ad02c100f60198017001e02740dc40118022005c007803d064e001404c80331322000c0f7800d146606741c5403d8066264400b800f00060584024803f007901260b080050132199401981d5000645fc0bb403f802e003c00280991322000c0069419146603bc032403d80aa05345f9403380ce046c00b800f0066076c0804033802e003c08d8e45006606e44c8800500061f243cc87cb24621fd43d8803d0202020c5ef8d35064e018414d8239023a015201ec1b9000647c404740338236003407980170142043c80f402b824619ec394804880430a8c051401780fe016401080030056005c008800d01d205da015c00d02ee2644002800300661ca4015866b002219ea019c033266e04140b84033801a05dc002802b810619940088021000603dc04781e30065008604880590042044c00280030056020a010c02100220ec44c88003001a05dc01e807100c6005c21d867b01161c4c9e0403d801a05640bb8011024200140018bb90cca17cc42880ae80430014039812300ce0044001808f01060cdc05c841c8007000c0bb85d90202000c0bb85d500aa19bc05c80688007008402a85d700060402019c0730201008600685b309de45cc0028003007a00841f78033007e05bc0b040338afa01942e9823b127219bc0348313022e0f4c019403f815613f48e1403d80b20014001800d02c219042d9917300ce021c08981010106023c08d852d297a2efc9844033807e01ac01e803280df03e403780a71e4904c60589102825733c47a780c91e95047e07c8f25016a468c86185072339032e0658f83016a464a065c0cb014e3e1208ecee702c1045e0328432822b05f43fe40fd81263e12044cfcb0e3d013e044806a804349c4010403f807e013c03540f981f24692050c11501fa045c0508115001a048405b81ef046e44947ad935b016a448a08bc1150242001c32f85bc81fb03f40904115802a080c05240f9a356141c86340f78c4a12fa079c17703c2019a078c01f094102ae2998529015503be606863b02c1005e3328669002e0262074c8cd02c103961fa84628103103404040e187ba020206fc3db010103661ef808081970fdc04040c987fa0202060c3fb010102d61ff80808163100404040a7880a020204dc407010101b60368080812b136c040409388120202046c4cf0101021e1f1808080f7131c040407989f6152a009c51b002501ae28f801280cb10ac009404f885a004a01fc479002500f623d8012807719c4009402b8a4a066a00dc2ab01ed00660128b928023006c012801100560054040803b02c2006c33c8641007a05dc01f8019015e09f404c401982c2013c29386850fea1e7c9018019214d013e239856b2502225c94784191d2201542c784a2807f00ac00a8161007a05dc320808302da05bc74382ff0d0900f6006801a8023006c006801b004a05dc01d81610106004408080130056005404085730cf214cc236806703c605c42c9945b103500ee03981610056005405c808f0d26020c034800f0122499c0b783371d8500ae08d801b027e00ec015805480771624098842b0036055c2199357086d00ae098857501d2004404780b90202306c033401b8036047c0dc83cf2446015423992a901fe19e4008808f10e6058420c891f0f6a48c499b80668037047c00881770372047c33c808f0236019c0f08fc51002006660980548013448c83c84b1225100160158009002200642db935b003216c42db80050036197c01cc08103de023200dc0190c8e00ac01d933e80330064015803b050a00e200cc005004a006c2ee869113260064032401b803600ec015803d0c8e197c99f403d807600ac179401b8bba0014012801b00ca191c00cc3810031006e00d802b001219b46e8803d2372060c035804f007e0cc40ba404f800a013a035c005070200fc027c5b726b601e48f7403f800a009400cc055023e006201ec0b10079006e01d8005004a19b40c485dd007e1a2c00d85b1070201ea01fc03f031219b4345801a807f00ec01585b105e500ee01580090bba00147d68355064e19b4008925d007e03947ec402b800a013c01d802b01e616e2015c66d00d200ec002804f065a16e49dd82a706c600ec2ee8005009e1794325866d26b600ac32f85830fde1454083403b800a013c2db815902ee177402a864b0cda01a43c8822700760cb41b193bb17863d0c008801a807717742db8055000a013c0bb81590f2219b403481610076) (q (ReplayFast.packedGroup 6 0x240fa801b0022003400b82e319ee002c03b88fb02a500360118001024200a4073800d00ad004e0068cf68013008c000802901ce16f406b83f1001203aa006c0111aa6083a005c02301ae003400580bd026a004a00dc02d0046035c06194d50035004e06d82e2801b04440114009854e008c05f8135023900060228023005213c406b85bd00120004016803105520fbc6878057092e041a004c02909e216f4011800d0b12035c05d80bf24be003c1f88057092e01f400485e102110026014858900ae3704a28894b0012251a000c5bd0082008c006858901ae049c00981f3003a0ba408e82a7026a00041f880ca803b008c0938013022200a427885bd001a162406b8fed003a00bc07a810d00a60fbc9488038803b3fb40948de7017a025c1f88057160a047a009c02909e200741f783d100ad0006014800d0b12370401181110002035c0589451023a009c07480f30025005e01180d71a1e0a9c05480f7244d0036008804500aa00a4278847f001a279c4ed80870a5a251c00b80331f1a468c69e8155234e466c06e8040806700a4278802301ae13f40078e27003e041c03e8f85281e000200bc6731d8203a4019400d80aa005c0488aab032e00a42788a0b00da012403380590019012601480831e8d005e02a8017018202ac03680870a5a3e347138f84802f00a4278802301ae005c27e800f0076007c083931f01d201a418b8fed019d005e01484f100aa019c04380590a5a005c5928d3d0091019e03390f9032e2c940368f8c80cf481c1f88087234501560148bfb1a3e027469889e30f26065c2968cf901a62cac0368f4701063e32011c04500aa019c02a80290b7a01043a380e3018a000437e80030ad603e42df8e7b00da008a033c3ef07e200bc05e812e80ab00a403380d300aa0fcc24e809387de015a02ac0550102514404f400983c20022033c04500aa13c4014405580ce00a4073802501260fc408d80551f01024e014808f012608cc4cc806701ce05448c4839f040204f2049c029011e043c0339041004a039c08d83f100c1019e014808f021e039c01280931e22019c0128029011e024c08780e700c3018402040939d3e08cc19d8006805301140208029016a055407e91a08053029c01480931f05029e8cc80a71f1502d606480b51f1502c617482e3054e042a027c0b1009e024c0648f8e81633e448d780b12365013e7c980b52361011e00881ef000a013c0ad8046800704ac04980b5000500ae015808b81163e840648fa88117024c05a91c280b314a45fc4043808a022c0a18059008604ea02cc08b0762010402280e5027e050c641805900de00440a2857124ba375c098811301f2114c09641319e9e04c48854145808203940458c8300a209120a1c099008104fe0458019011e043a02cc7bb0b3a0162066c5a10199010e037916507dd001e00383668007010c001412b8256000a09ac00724c904ce0038d80825b001c0a74123800e1b32090cc0f0005047616a80028237001c65f4117800e1b5a089c00723cd042e00394c282031a5400140fb800e1c5a07cc0071d1503de00393d281e7001c8dd40ef86ca000a074c007249d039e276800281cb196c00140e38cb2000a06bc6490005034e27580028183001c58140b9800e29a2059c00713f102be0038a6e8157001c65c40a5800e0692051c00712a1028600389b4813b001c660409b800e2c0204cc65f000502460038cc2811f13a4001408b800616dc00181c90116415c0588f1a811749cc00181c920a6026c78d4085800e0bc2041c00718a5020600381a880ff025401b808080e3001c5154041800616dc0204069802601ac22681c080a7000c00382ab005a192409382e9252e531a020c041235201a4029919e80d33e2402091a9013649cc8cb405381623e22020c0070082411c02980691bd20fc40a8919e80d301a40298041208e05442b58e27233d01a627880538006001c27481a90006001c9ad919f09d243d404386cc80834d6c75d8057110e370400186590b3a02ca006c071002a001c00f8041093e282c01e800d0352157403480528083000c00384e909d606a42ae807f00820fcc0418d3d1c32005a041c003097a197c0218cf1018243ba03fc003000e13ac274855d035212f4505803d00a7000c0218053138d01c600185b100e100f670e803c80e3020c07880ff003e20c424f83f3021603b4035806500320d7c038807e8107000c00384e9035215740b481ef02d501fe00183b112962614a2f85b113cd01c607f8071002a000c5058aab00d201b40cb85b1000e000c5e38a0b16d6076c0f78f630cbe3d6a038ca0b002a01a403681470dba1b7c92a874900e21ccc0038c6f178d01c65b09337169501be93983a880d3023403d89e080a701b46784019800e159c2b786d700a6006202ec0071bd2060c03c40538306000c0038de90e2e014c03c80651ef5001e00180070cbe000c02e800700d202849da406980ba043c0228f11208e0184033c1552086029c8234063806e107a013c4fd128e013c01340619e2202d4822405d8006001c32f8003000e0174275820324e6018409a86a1086202a49ff80051fca03ec08f801680c30184001805d065616c47938f6880c3000c02e800709d649cc2d8803880bb000c02e8041000e197c2758203000a13f402b8d3d07e20fbc05e802f0ffa) (ReplayFast.packedGroup 5 0x5419b81b0802b01cc5144013800a28f2007c0011529002600080071e69000e0008007142d00060228027000a0004018801701e100065b28001000a000c00a8fe50056009c00d4003804e2d9400080ad0152001401180030ce603c4250856f00f2186406d801c8003000c00682a70046000437d80090266029407d817f1c29002600080ff001a009c001800f0012004c1d8849b002204b407c811301de15c4229400f804e045a000c027000603c400f800102fa3fb402f800f003b04e400e40018006003400f836101760a9c011800102fe0092000c027094a000c00682a7003e0d849fe8d8b094211dc078802f000206340258011008e1bac0a081c701f100be001800d06c202ec1538023004b0834176401f804e128423b80f1000a000c09480a5027215bc27e801d80e6011a00ac025004e02a4056856700f2007c24f801d0add003e01384a108ee03c402f81150ad1000e0028015001e00e40178aab001a28cc52e8033003e00ec06b802701e2127c07f80cd007a010c00180d5005603a48f5804f066e0d0c050809b00da023403a8f331f3e075c0ef80df01b20462015c01f004e20c401580f0807300cc013803101e100ce00b802f09fa009c020400f804e003a015d245012d003e03d8049001a00e4007801f01e2127c07f803d0086000c2ac802b089a00cc035400f996e012406b854d003e00fc078849f106203fc01e80430006156404581c1001e031c8f583a1127e0592024c54d09fa0106037801a80731534040403381da1f92018c06f003a0022017c08f0add00b633c848509060ae415b4029857a0032000c2d30001009e04c80008047035c006401d80a24914008800101ca126c028801d007601ac0328136803b001400b401b820201640154017810201740804013800604c2006c0850001001e0098007048e0044022800d13fa025450189f30dd600dc2338352801b091c00881ef001a001c087828d0dd64072009c04512aa251c4a580070022076c15d87250f46256c01b93b8801b028c059800700e2076c02280b9012a119c1a98037001700440574007800e2664008800b027a0a3412393d9016e381c3d3874b0e0626c2005c13d000a004474f93d90cca09747b381030ae60cfc8c1845f0af5002600080990275000600280290002039c004805700160024000802901ce00446e080608017008c0008121001a04f2004c0010052039c2de83f107de3e6c00480d10015003601180010052039c2de80d7001a004c00b82d901d6015a00bc013000200a4073801119ee0dcc04940138002008c01480e70022048447d8012801b00a400080230242039c2de80ff1022))) (q (ReplayFast.packedGroup 3 0x560f08124802700344a38105002e005433c8045006e429c3d2877b002617f42484017808a025200ac00d128e00145058029008a041431d8573006e0254a0e87790ee61e8c3d791d50b2e169c2d481e501c212540108686802700dc248802d092900364f9800d002228d2006c01300020114038894b00da003400b8b3d17ba00547034017801a01144a5806d00e200dc50693b9002b37ec026400d946e0004022800d00e2005400b832f066e28bc01b87f11472259c51440178002011431d857300e24d8c3fb87ad0b4e0f9c2d481ff00b61fec3a5875d129601b40e5837d051e065c0ca832300fe28ba00ac63b00e2) (q (ReplayFast.packedGroup 2 0x44002800d000e000c9ec8ab300e6297c19b8089266d001e0018011143a00040034003800200244fe8001001202e4007863b001a07848768003000201cc52c40038012000a007c009000a003a004c00d002a00145e280010c76003400a810500260784051800921da01cc01a4015801a004c00a804500c5) (ReplayFast.packedGroup 1 0x8a00440018aad000a009c00081b900062a3c01b800d1332043c0408123083e405c04a8946800b009c00c4003800a000c00540058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36894 : (runProg 6 (evenMask 217) (s36894,get4 s36894 0) p36894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h43 h64 h68 h76 h78 h84 h88 h90 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u118 118) 120) u128 128)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s36894 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3903 u84 84),Z7044,(R u1 Z4 1)⟩,⟨Z926,(R (R (R Z4914 u14 14) u78 78) u84 84),Z926,Z926⟩,⟨Z1827,(R Z5407 u90 90),Z1827,Z1827⟩,⟨(R u121 Z2949 121),Z6218,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4131 u84 84),(R Z7216 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4997 u14 14) u78 78) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z5549,Z2140,Z2140⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z6450 u88 88),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z450,Z4430,Z7465,Z450⟩,⟨Z1461,(R Z5120 u84 84),Z1461,Z1461⟩,⟨Z2304,(R Z5779 u115 115),Z2304,Z2304⟩,⟨Z3512,(R Z6719 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4779 u76 76) u115 115),(R Z7715 u88 88),(R u71 Z739 71)⟩,⟨Z1633,Z5286,Z1633,Z1633⟩,⟨(R u121 Z2542 121),(R Z6008 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,(R (R Z6839 u28 28) u68 68),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4002 u76 76),Z7086,(R u65 Z25 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4933 u14 14) u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1897,Z5436,Z1897,Z1897⟩,⟨Z2965,Z6280,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z316 7),Z4199,(R Z7273 u104 104),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R (R Z5035 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2185 u110 110),Z5588,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3326,(R Z6510 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u43 Z509 43),Z4567,(R Z7522 u28 28),(R u43 Z509 43)⟩,⟨Z1497,(R Z5170 u84 84),Z1497,Z1497⟩,⟨(R u62 Z2351 62),Z5841,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3564,(R Z6749 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z794,(R Z4811 u76 76),(R Z7750 u28 28),Z794⟩,⟨(R u65 Z1692 65),(R Z5317 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),(R Z6058 u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3778,(R Z6866 u68 68),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7128 u28 28),(R u1 Z42 1)⟩,⟨Z1073,(R (R Z4953 u14 14) u78 78),Z1073,Z1073⟩,⟨(R u7 Z1984 7),Z5472,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6360 u88 88),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4290 u90 90),(R Z7354 u28 28),(R u71 Z333 71)⟩,⟨Z1355,(R (R Z5057 u84 84) u90 90),Z1355,Z1355⟩,⟨(R u43 Z2244 43),(R Z5638 u115 115),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3382,(R Z6560 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z561,Z4691,(R Z7581 u88 88),Z561⟩,⟨Z1566,(R Z5201 u90 90),Z1566,Z1566⟩,⟨(R Z2448 u107 107),Z5922,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3611,(R Z6779 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R Z4843 u76 76),(R Z7824 u104 104),(R u65 Z840 65)⟩,⟨(R u102 Z1743 102),(R Z5346 u90 90),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2740 u55 55),Z6124,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3830,Z6895,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4095 u14 14) u78 78),Z7167,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z4975 u14 14) u78 78),Z1108,Z1108⟩,⟨(R Z2055 u56 56),Z5505,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3120 u128 128),(R Z6406 u88 88),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4352 u115 115),(R Z7418 u104 104),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z5087 u84 84) u90 90),Z1387,Z1387⟩,⟨Z2260,(R Z5701 u115 115),Z2260,Z2260⟩,⟨Z3443,Z6639,Z3443,Z3443⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4749 u14 14) u76 76) u78 78),Z7615,(R Z649 u78 78)⟩,⟨Z1591,Z5234,Z1591,Z1591⟩,⟨(R Z2479 u64 64),(R Z5975 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3658,(R (R Z6801 u68 68) u104 104),Z3658,Z3658⟩⟩,⟨⟨Z879,(R Z4888 u76 76),Z879,Z879⟩,⟨Z1771,(R Z5380 u90 90),Z1771,Z1771⟩,⟨(R u120 (R u119 Z2855 119) 120),Z6176,(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,⟨Z3868,(R Z6961 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3967,Z7049,(R u1 Z12 1)⟩,⟨Z942,(R (R (R Z4919 u14 14) u78 78) u84 84),Z942,Z942⟩,⟨Z1836,(R Z5414 u90 90),Z1836,Z1836⟩,⟨(R u121 Z2953 121),Z6236,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4150 u84 84),(R Z7227 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5013 u14 14) u78 78),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2151,Z5562,Z2151,Z2151⟩,⟨(R Z3234 u64 64),Z6464,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4454,(R Z7474 u104 104),(R Z462 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5136 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2313,Z5788,Z2313,Z2313⟩,⟨Z3521,(R Z6733 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4785 u76 76) u90 90),(R Z7734 u28 28),(R u71 Z746 71)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5291,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2560,(R Z6015 u68 68),Z2560,Z2560⟩,⟨Z3735,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4022 u76 76),Z7092,(R u65 Z29 65)⟩,⟨Z1032,(R (R (R Z4938 u14 14) u78 78) u90 90),Z1032,Z1032⟩,⟨(R u102 Z1903 102),Z5446,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6304,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4239,Z7287,(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R (R Z5040 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2196 43),Z5597,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3341,(R Z6518 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4586,(R Z7528 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1535 126),(R Z5176 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2402 43),(R Z5846 u115 115),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3570,(R (R Z6754 u28 28) u68 68),Z3570,Z3570⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4818 u76 76),(R (R Z7759 u28 28) u104 104),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5322 u90 90) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6084 u104 104),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3784,(R Z6878 u68 68),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4066 u14 14) u78 78),(R Z7133 u28 28),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z4959 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5487,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6368,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4306 u90 90),(R Z7359 u28 28),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5067 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2248 43),Z5666,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3388,Z6586,Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R (R Z4734 u14 14) u76 76) u78 78),(R Z7590 u28 28),Z599⟩,⟨Z1577,(R Z5206 u90 90),Z1577,Z1577⟩,⟨(R Z2452 u107 107),(R Z5957 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3618,(R Z6785 u68 68),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z849 65),(R Z4860 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1750 102),(R Z5353 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2745 u55 55),Z6134,(R Z2745 u55 55),(R Z2745 u55 55)⟩,⟨Z3839,Z6903,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4103 u14 14) u78 78) u115 115),Z7188,Z158⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4981 u14 14) u78 78),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u57 Z2089 57),Z5514,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6414,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4374,(R (R Z7434 u28 28) u88 88),(R u1 Z405 1)⟩,⟨Z1391,(R Z5096 u84 84),Z1391,Z1391⟩,⟨Z2280,Z5762,Z2280,Z2280⟩,⟨Z3469,Z6658,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4753 u76 76) u84 84),(R Z7639 u88 88),(R u7 Z707 7)⟩,⟨Z1598,(R Z5242 u115 115),Z1598,Z1598⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5984 u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3670,(R (R Z6807 u68 68) u88 88),Z3670,Z3670⟩⟩,⟨⟨Z897,(R (R Z4894 u76 76) u115 115),Z897,Z897⟩,⟨Z1788,(R (R Z5392 u90 90) u115 115),Z1788,Z1788⟩,⟨(R u119 (R Z2877 u115 115) 119),Z6188,(R u119 (R Z2877 u115 115) 119),(R u119 (R Z2877 u115 115) 119)⟩,⟨Z3876,Z6978,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z7072 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z4923 u14 14) u78 78),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u116 Z1847 116),Z5423,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2957 121),(R Z6252 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4162 u84 84),(R Z7245 u88 88),(R u102 Z286 102)⟩,⟨Z1203,(R (R Z5017 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2160,Z5568,Z2160,Z2160⟩,⟨(R Z3260 u128 128),(R Z6476 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4482,Z7494,(R (R Z490 u76 76) u90 90)⟩,⟨Z1479,(R Z5151 u84 84),Z1479,Z1479⟩,⟨Z2321,Z5822,Z2321,Z2321⟩,⟨Z3530,(R (R Z6738 u28 28) u68 68),Z3530,Z3530⟩⟩,⟨⟨Z754,(R (R (R Z4794 u76 76) u90 90) u115 115),(R Z7738 u28 28),Z754⟩,⟨(R (R Z1658 u88 88) u128 128),Z5296,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R Z2581 u52 52),Z6029,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3756,(R (R Z6851 u68 68) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4042 u76 76),(R Z7102 u104 104),(R u65 Z33 65)⟩,⟨Z1050,(R (R (R Z4944 u14 14) u78 78) u90 90),Z1050,Z1050⟩,⟨(R u102 Z1957 102),Z5450,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3018,Z6328,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R Z4262 u90 90),Z7314,(R u71 Z325 71)⟩,⟨(R Z1282 u90 90),(R (R Z5045 u14 14) u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u43 Z2207 43),(R Z5612 u115 115),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3355,(R Z6536 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z547,Z4646,(R Z7547 u104 104),Z547⟩,⟨Z1554,(R (R Z5183 u84 84) u115 115),Z1554,Z1554⟩,⟨Z2409,(R Z5856 u115 115),Z2409,Z2409⟩,⟨Z3579,(R (R Z6759 u68 68) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z811,(R Z4828 u76 76),Z7778,Z811⟩,⟨Z1712,(R Z5328 u90 90),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6104,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3801,Z6887,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4074 u14 14) u78 78),Z7145,(R u65 Z70 65)⟩,⟨Z1088,(R (R Z4964 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5492,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6380,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4314,(R Z7401 u28 28),(R u7 Z341 7)⟩,⟨Z1373,(R Z5072 u84 84),Z1373,Z1373⟩,⟨(R u43 Z2252 43),Z5671,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3415,Z6604,Z3415,Z3415⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4738 u14 14) u76 76) u78 78),(R Z7594 u28 28),(R Z620 u14 14)⟩,⟨Z1581,Z5214,Z1581,Z1581⟩,⟨Z2456,(R Z5962 u68 68),Z2456,Z2456⟩,⟨Z3633,(R Z6789 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),(R Z4866 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1756 102),(R (R Z5358 u90 90) u115 115),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2764,(R Z6149 u104 104),Z2764,Z2764⟩,⟨Z3858,Z6920,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4113 u14 14) u78 78),Z7199,Z163⟩,⟨Z1129,(R (R (R Z4986 u14 14) u78 78) u115 115),Z1129,Z1129⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5522,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6426,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4392,(R Z7446 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5101 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5769 u115 115),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3489,(R Z6678 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4762 u76 76) u84 84),(R (R Z7688 u28 28) u88 88),(R u7 Z716 7)⟩,⟨Z1603,(R Z5253 u115 115),Z1603,Z1603⟩,⟨Z2507,(R (R Z5992 u28 28) u68 68),Z2507,Z2507⟩,⟨Z3696,(R (R Z6813 u68 68) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4904 u14 14) u78 78) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5397 u90 90),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u57 Z2941 57),(R Z6196 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,Z7006,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u76 76),Z7079,(R u65 Z21 65)⟩,⟨Z973,(R (R Z4929 u14 14) u78 78),Z973,Z973⟩,⟨Z1871,Z5429,Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6268,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4184 u84 84),(R Z7254 u28 28),(R u7 Z304 7)⟩,⟨(R Z1208 u56 56),(R (R Z5030 u14 14) u78 78),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2166,(R Z5579 u115 115),Z2166,Z2166⟩,⟨Z3321,(R Z6498 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u43 Z497 43),Z4506,(R (R Z7512 u28 28) u88 88),(R u43 Z497 43)⟩,⟨Z1487,(R Z5156 u84 84),Z1487,Z1487⟩,⟨(R Z2342 u110 110),Z5833,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3547,(R Z6742 u68 68),Z3547,Z3547⟩⟩,⟨⟨Z778,(R Z4800 u76 76),(R Z7744 u28 28),Z778⟩,⟨(R u1 Z1668 1),Z5302,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2585,Z6046,Z2585,Z2585⟩,⟨Z3763,(R (R Z6858 u68 68) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4053 u14 14) u78 78),(R (R Z7118 u28 28) u88 88),(R u1 Z38 1)⟩,⟨Z1064,(R (R (R Z4948 u14 14) u78 78) u90 90),Z1064,Z1064⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5467,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3022 57),Z6352,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4275 u90 90),(R Z7332 u88 88),(R u71 Z329 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5050 u14 14) u78 78) u115 115),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2213 43),Z5632,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3373,(R (R Z6550 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z553,Z4658,(R Z7558 u104 104),Z553⟩,⟨Z1559,(R Z5194 u90 90),Z1559,Z1559⟩,⟨Z2431,Z5890,Z2431,Z2431⟩,⟨Z3594,(R (R Z6769 u28 28) u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),(R Z4836 u76 76),(R Z7808 u104 104),(R u1 Z823 1)⟩,⟨(R Z1734 u38 38),(R Z5336 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 (R (R Z2716 u84 84) u115 115) 116),Z6115,(R u116 (R (R Z2716 u84 84) u115 115) 116),(R u116 (R (R Z2716 u84 84) u115 115) 116)⟩,⟨Z3809,(R Z6891 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4084 u14 14) u78 78),Z7154,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z4969 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2048,Z5498,Z2048,Z2048⟩,⟨(R u116 Z3105 116),Z6390,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4338,Z7408,(R u71 Z362 71)⟩,⟨Z1381,(R (R Z5081 u84 84) u90 90),Z1381,Z1381⟩,⟨Z2256,Z5692,Z2256,Z2256⟩,⟨Z3427,Z6632,Z3427,Z3427⟩⟩,⟨⟨Z641,(R (R (R Z4744 u14 14) u76 76) u78 78),Z7608,Z641⟩,⟨Z1586,Z5220,Z1586,Z1586⟩,⟨Z2463,(R Z5968 u68 68),Z2463,Z2463⟩,⟨Z3645,(R (R Z6795 u68 68) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z873,(R Z4882 u76 76),Z873,Z873⟩,⟨Z1765,(R Z5375 u90 90),Z1765,Z1765⟩,⟨(R u62 Z2790 62),Z6154,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3862,(R Z6941 u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z194,(R Z4123 u84 84),(R Z7205 u28 28),Z194⟩,⟨(R u7 Z1141 7),(R (R Z4992 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5544,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),Z6434,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4407,(R Z7450 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5109 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2294 u76 76),(R Z5774 u115 115),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3500,(R Z6713 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R Z4769 u76 76),(R (R Z7693 u28 28) u88 88),(R u7 Z723 7)⟩,⟨Z1614,(R Z5272 u115 115),Z1614,Z1614⟩,⟨(R u57 Z2521 57),(R Z6000 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3712,(R (R (R Z6829 u28 28) u68 68) u88 88),Z3712,Z3712⟩⟩,⟨⟨Z917,(R (R (R Z4908 u14 14) u78 78) u84 84),Z917,Z917⟩,⟨Z1820,(R Z5402 u90 90),Z1820,Z1820⟩,⟨(R u57 Z2945 57),Z6210,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3884,Z7038,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3911 u90 90),Z7045,(R u1 Z5 1)⟩,⟨Z935,(R (R (R Z4915 u14 14) u78 78) u84 84),Z935,Z935⟩,⟨Z1829,(R (R Z5408 u90 90) u115 115),Z1829,Z1829⟩,⟨(R u121 Z2950 121),Z6220,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4135 u84 84),(R Z7217 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z4998 u14 14) u78 78),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2141,Z5559,Z2141,Z2141⟩,⟨Z3211,(R Z6452 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z454,Z4442,(R Z7469 u104 104),Z454⟩,⟨Z1464,(R Z5121 u84 84),Z1464,Z1464⟩,⟨Z2306,(R Z5781 u115 115),Z2306,Z2306⟩,⟨Z3515,(R (R Z6720 u68 68) u88 88),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z740 71),(R Z4782 u76 76),(R (R Z7723 u88 88) u104 104),(R u71 Z740 71)⟩,⟨Z1635,(R Z5287 u115 115),Z1635,Z1635⟩,⟨(R u121 Z2550 121),(R (R Z6010 u68 68) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3719,(R (R Z6840 u28 28) u68 68),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4010 u76 76),Z7088,(R u65 Z26 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4935 u14 14) u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u102 Z1899 102),Z5437,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6284,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4223,Z7274,(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R (R Z5036 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2187 u110 110),Z5590,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3333,(R Z6512 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u43 Z512 43),Z4574,(R Z7524 u28 28),(R u43 Z512 43)⟩,⟨Z1498,(R Z5171 u84 84),Z1498,Z1498⟩,⟨(R u62 Z2354 62),Z5842,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3566,(R Z6750 u68 68),Z3566,Z3566⟩⟩,⟨⟨Z804,(R Z4812 u76 76),(R Z7751 u28 28),Z804⟩,⟨(R u65 Z1694 65),(R Z5319 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),Z6068,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3780,(R Z6870 u68 68),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7129 u28 28),(R u1 Z43 1)⟩,⟨Z1074,(R (R Z4954 u14 14) u78 78),Z1074,Z1074⟩,⟨(R u7 Z1986 7),Z5482,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z6362 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4291 u90 90),(R Z7355 u28 28),Z334⟩,⟨Z1358,(R Z5059 u84 84),Z1358,Z1358⟩,⟨(R u43 Z2245 43),Z5642,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3384,Z6576,Z3384,Z3384⟩⟩,⟨⟨Z564,(R Z4706 u115 115),(R Z7584 u88 88),Z564⟩,⟨Z1568,(R Z5202 u90 90),Z1568,Z1568⟩,⟨(R Z2449 u107 107),Z5930,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3613,(R Z6780 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R Z4845 u76 76),Z7827,(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),(R Z5348 u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2741 u55 55),(R Z6126 u88 88),(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3833,(R Z6896 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4098 u14 14) u78 78),Z7176,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R (R Z4977 u14 14) u78 78),Z1110,Z1110⟩,⟨(R (R Z2056 u38 38) u56 56),Z5508,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z3124,(R Z6408 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z396 1),Z4362,Z7419,(R u1 Z396 1)⟩,⟨Z1388,(R Z5090 u84 84),Z1388,Z1388⟩,⟨Z2261,Z5703,Z2261,Z2261⟩,⟨Z3445,Z6642,Z3445,Z3445⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4750 u14 14) u76 76) u78 78),(R Z7623 u104 104),(R Z650 u78 78)⟩,⟨Z1592,Z5235,Z1592,Z1592⟩,⟨(R Z2480 u64 64),(R Z5976 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3661,(R Z6802 u68 68),Z3661,Z3661⟩⟩,⟨⟨Z882,(R (R Z4889 u76 76) u115 115),Z882,Z882⟩,⟨(R u43 Z1773 43),(R Z5381 u90 90),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u120 (R u119 Z2859 119) 120),Z6178,(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,⟨Z3873,Z6963,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3971,Z7050,(R u1 Z13 1)⟩,⟨Z943,(R (R (R Z4920 u14 14) u78 78) u84 84),Z943,Z943⟩,⟨(R Z1842 u52 52),(R Z5417 u90 90),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2954 121),Z6240,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z247,(R Z4151 u84 84),Z7232,Z247⟩,⟨Z1183,(R (R Z5014 u14 14) u78 78),Z1183,Z1183⟩,⟨Z2154,Z5564,Z2154,Z2154⟩,⟨(R u119 Z3254 119),Z6468,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4462,(R Z7479 u104 104),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5137 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2316,Z5817,Z2316,Z2316⟩,⟨Z3522,(R Z6734 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4787 u76 76) u90 90),(R Z7735 u28 28),(R u71 Z748 71)⟩,⟨(R Z1655 u128 128),Z5292,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2566,(R Z6016 u68 68),Z2566,Z2566⟩,⟨Z3737,(R (R Z6844 u28 28) u68 68),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4026 u76 76),(R Z7096 u88 88),(R u65 Z30 65)⟩,⟨Z1044,(R (R (R Z4939 u14 14) u78 78) u90 90),Z1044,Z1044⟩,⟨(R u102 Z1905 102),Z5447,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6308 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4254 u90 90),Z7293,(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R Z5041 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2198 43),Z5609,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3351,(R Z6522 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4627,Z7536,(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z5178 u84 84) u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z5848,Z2404,Z2404⟩,⟨Z3572,(R Z6755 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R Z808 u78 78),(R Z4819 u76 76),(R (R Z7760 u28 28) u104 104),(R Z808 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5323 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),Z6086,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3786,Z6884,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4067 u14 14) u78 78),(R Z7134 u28 28),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z4960 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5488,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3057 121),Z6370,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4308 u90 90),Z7398,(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z5068 u84 84) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u43 Z2249 43),(R Z5667 u115 115),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3390,Z6588,Z3390,Z3390⟩⟩,⟨⟨Z612,(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R Z7591 u28 28),Z612⟩,⟨Z1578,(R Z5207 u90 90),Z1578,Z1578⟩,⟨(R Z2453 u107 107),(R Z5958 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3619,(R Z6786 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),(R Z4861 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1751 102),(R Z5355 u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u119 Z2757 119),Z6138,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3840,Z6905,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4105 u14 14) u78 78),(R Z7192 u28 28),Z159⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4983 u14 14) u78 78),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u57 Z2093 57),Z5515,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6416,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4383,(R Z7437 u88 88),(R u65 Z415 65)⟩,⟨Z1392,(R (R Z5097 u84 84) u115 115),Z1392,Z1392⟩,⟨Z2282,Z5764,Z2282,Z2282⟩,⟨Z3470,Z6664,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4754 u76 76) u84 84),(R (R Z7647 u28 28) u104 104),(R u7 Z710 7)⟩,⟨Z1600,Z5246,Z1600,Z1600⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z5986 u68 68) u88 88),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3689,(R (R Z6808 u28 28) u68 68),Z3689,Z3689⟩⟩,⟨⟨Z909,(R (R Z4897 u76 76) u115 115),Z909,Z909⟩,⟨(R Z1813 u107 107),(R Z5393 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2938 57),(R Z6190 u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3877,(R Z6988 u88 88),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3978 u76 76) u84 84),Z7075,(R u1 Z18 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z4924 u14 14) u78 78),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u116 Z1852 116),Z5424,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2958 121),(R Z6256 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4166 u84 84),(R Z7250 u28 28),(R u102 Z289 102)⟩,⟨(R Z1205 u56 56),(R (R Z5019 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,Z5571,Z2161,Z2161⟩,⟨Z3317,Z6484,Z3317,Z3317⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4486,Z7497,(R (R Z491 u78 78) u90 90)⟩,⟨Z1481,(R (R Z5152 u84 84) u115 115),Z1481,Z1481⟩,⟨Z2332,Z5826,Z2332,Z2332⟩,⟨Z3534,(R Z6739 u68 68),Z3534,Z3534⟩⟩,⟨⟨Z758,(R (R Z4795 u76 76) u90 90),(R Z7741 u28 28),Z758⟩,⟨Z1659,Z5297,Z1659,Z1659⟩,⟨(R Z2582 u52 52),Z6030,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3759,(R Z6852 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4046 u76 76),(R Z7108 u28 28),(R u65 Z34 65)⟩,⟨Z1051,(R (R (R Z4945 u14 14) u78 78) u90 90),Z1051,Z1051⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5452,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z6336,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4266 u90 90),Z7316,(R u71 Z326 71)⟩,⟨Z1296,(R (R Z5046 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u43 Z2209 43),Z5615,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3357,(R Z6544 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z548,Z4650,Z7548,Z548⟩,⟨Z1555,(R Z5188 u84 84),Z1555,Z1555⟩,⟨(R u43 Z2413 43),Z5858,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3589,(R Z6760 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),(R Z4830 u76 76),(R Z7787 u104 104),(R u1 Z814 1)⟩,⟨Z1714,(R Z5332 u90 90),Z1714,Z1714⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6108,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3803,Z6888,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4075 u14 14) u78 78),(R Z7147 u104 104),(R u65 Z71 65)⟩,⟨Z1089,(R (R Z4965 u14 14) u78 78),Z1089,Z1089⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5493,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6382 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4318,Z7404,(R u7 Z342 7)⟩,⟨Z1375,(R (R Z5073 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2253,Z5683,Z2253,Z2253⟩,⟨Z3417,(R Z6610 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4739 u14 14) u76 76) u78 78),Z7598,(R Z621 u14 14)⟩,⟨Z1582,Z5216,Z1582,Z1582⟩,⟨Z2458,(R Z5963 u68 68),Z2458,Z2458⟩,⟨Z3635,(R Z6790 u68 68),Z3635,Z3635⟩⟩,⟨⟨Z859,(R Z4867 u76 76),Z859,Z859⟩,⟨(R u102 Z1757 102),(R Z5361 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2770 u118 118),(R Z6150 u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3859,(R Z6922 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4114 u14 14) u78 78),Z7202,Z164⟩,⟨(R u7 Z1132 7),(R (R Z4987 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5524,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6428,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4394,(R Z7447 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5103 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5770,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3491,(R Z6680 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4766 u76 76) u84 84),(R (R Z7690 u28 28) u88 88),(R u7 Z719 7)⟩,⟨Z1604,Z5254,Z1604,Z1604⟩,⟨(R u57 Z2509 57),(R Z5994 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R Z6814 u68 68),Z3707,Z3707⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z5398 u90 90) u115 115),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u57 Z2942 57),Z6198,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3881,(R Z7017 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u76 76),Z7082,(R u65 Z22 65)⟩,⟨Z976,(R (R Z4930 u14 14) u78 78),Z976,Z976⟩,⟨Z1888,Z5431,Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6272,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4186 u84 84),Z7261,(R u7 Z308 7)⟩,⟨Z1235,(R (R (R Z5031 u14 14) u78 78) u115 115),Z1235,Z1235⟩,⟨Z2171,Z5582,Z2171,Z2171⟩,⟨Z3322,(R Z6500 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z499,Z4510,(R Z7515 u88 88),Z499⟩,⟨Z1490,(R Z5166 u84 84),Z1490,Z1490⟩,⟨(R Z2344 u110 110),Z5834,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3550,(R (R Z6743 u68 68) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z779 u14 14),(R Z4803 u76 76),(R Z7745 u28 28),(R Z779 u14 14)⟩,⟨(R u1 Z1672 1),Z5308,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u52 52),Z6052,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3764,(R Z6859 u68 68),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4054 u14 14) u78 78),(R Z7121 u88 88),(R u1 Z39 1)⟩,⟨Z1067,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1067,Z1067⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5468 u115 115),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3029 57),Z6354,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4282 u90 90),(R Z7333 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5052 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2215 43),Z5634,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3375,(R (R Z6552 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z555,Z4666,Z7561,Z555⟩,⟨Z1560,(R Z5196 u90 90),Z1560,Z1560⟩,⟨Z2437,Z5898,Z2437,Z2437⟩,⟨Z3596,(R Z6772 u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z825 1),(R Z4837 u76 76),(R Z7809 u104 104),(R u1 Z825 1)⟩,⟨(R Z1735 u38 38),(R Z5338 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2719,Z6116,Z2719,Z2719⟩,⟨Z3811,Z6892,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4090 u14 14) u78 78),Z7155,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4971 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2052 u38 38),(R Z5499 u115 115),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u116 Z3106 116),Z6392,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u88 88) u104 104),Z4342,(R Z7412 u88 88),(R (R (R Z386 u68 68) u88 88) u104 104)⟩,⟨Z1384,(R (R Z5082 u84 84) u90 90),Z1384,Z1384⟩,⟨Z2257,(R Z5693 u115 115),Z2257,Z2257⟩,⟨Z3428,(R Z6634 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z644,(R (R (R Z4745 u14 14) u76 76) u78 78),Z7612,Z644⟩,⟨Z1588,Z5221,Z1588,Z1588⟩,⟨Z2472,(R Z5970 u68 68),Z2472,Z2472⟩,⟨Z3649,(R (R Z6796 u28 28) u68 68),Z3649,Z3649⟩⟩,⟨⟨Z875,(R Z4883 u76 76),Z875,Z875⟩,⟨(R u43 Z1767 43),(R Z5376 u90 90),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6155,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3863,Z6947,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4124 u84 84),Z7208,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4994 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5545,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6436,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,Z7461,(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5111 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z5775,Z2295,Z2295⟩,⟨Z3501,(R Z6716 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R Z4774 u76 76),(R Z7698 u88 88),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5273,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6002 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3713,(R (R Z6832 u68 68) u88 88),Z3713,Z3713⟩⟩,⟨⟨Z921,(R (R (R Z4909 u14 14) u78 78) u84 84),Z921,Z921⟩,⟨Z1822,(R (R Z5403 u90 90) u115 115),Z1822,Z1822⟩,⟨(R u57 Z2946 57),Z6212,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3886,Z7039,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3919,Z7046,(R u1 Z6 1)⟩,⟨Z938,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),Z938,Z938⟩,⟨Z1831,(R (R Z5411 u90 90) u115 115),Z1831,Z1831⟩,⟨(R u121 Z2951 121),Z6222,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4138 u84 84),Z7220,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5000 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2143,Z5560,Z2143,Z2143⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z6456 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z456,Z4446,Z7470,Z456⟩,⟨(R Z1469 u30 30),(R Z5128 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2308,Z5784,Z2308,Z2308⟩,⟨Z3517,(R Z6727 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),(R Z4783 u76 76),(R Z7727 u88 88),(R u71 Z742 71)⟩,⟨Z1638,Z5288,Z1638,Z1638⟩,⟨(R u121 Z2551 121),(R (R Z6012 u68 68) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3722,(R (R Z6841 u28 28) u68 68),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4011 u76 76),(R Z7090 u104 104),(R u65 Z27 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4936 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u102 Z1900 102),Z5441,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6294,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4226,(R Z7283 u104 104),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5037 u14 14) u78 78) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u110 110),Z5591,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3337,(R (R Z6514 u88 88) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z514,Z4575,(R (R Z7526 u28 28) u104 104),Z514⟩,⟨Z1499,(R Z5172 u84 84),Z1499,Z1499⟩,⟨(R u62 Z2360 62),(R Z5843 u115 115),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3568,(R Z6751 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4813 u76 76),(R (R Z7754 u28 28) u104 104),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1695 65),(R Z5320 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z6074,Z2629,Z2629⟩,⟨Z3782,(R (R Z6874 u68 68) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4062 u14 14) u78 78),(R Z7130 u28 28),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z4956 u14 14) u78 78),Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z5484,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6363 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4294 u90 90) u115 115),(R Z7356 u28 28),(R u7 Z335 7)⟩,⟨Z1359,(R Z5065 u84 84),Z1359,Z1359⟩,⟨(R u43 Z2246 43),Z5652,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3385,Z6580,Z3385,Z3385⟩⟩,⟨⟨(R Z571 u28 28),Z4730,(R Z7588 u28 28),(R Z571 u28 28)⟩,⟨Z1569,(R (R Z5203 u90 90) u115 115),Z1569,Z1569⟩,⟨(R Z2450 u107 107),Z5942,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3615,(R (R Z6782 u68 68) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z845 65),(R Z4847 u76 76),(R Z7843 u104 104),(R u65 Z845 65)⟩,⟨Z1746,(R Z5350 u90 90),Z1746,Z1746⟩,⟨(R Z2743 u55 55),(R Z6128 u88 88),(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3835,Z6897,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4099 u14 14) u78 78),(R Z7178 u28 28),Z155⟩,⟨Z1119,(R (R Z4978 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2083,Z5509,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4366,Z7420,(R u1 Z398 1)⟩,⟨Z1389,(R Z5092 u84 84),Z1389,Z1389⟩,⟨Z2262,Z5704,Z2262,Z2262⟩,⟨Z3446,Z6644,Z3446,Z3446⟩⟩,⟨⟨Z651,(R (R Z4751 u76 76) u84 84),(R Z7624 u104 104),Z651⟩,⟨Z1594,Z5239,Z1594,Z1594⟩,⟨Z2487,(R Z5978 u68 68),Z2487,Z2487⟩,⟨Z3663,(R Z6803 u68 68),Z3663,Z3663⟩⟩,⟨⟨Z884,(R Z4892 u76 76),Z884,Z884⟩,⟨(R u43 Z1779 43),(R Z5390 u90 90),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u120 (R u119 Z2860 119) 120),Z6182,(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩,⟨Z3874,Z6964,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3974 u14 14) u76 76) u78 78),Z7062,(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4921 u14 14) u78 78) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1844 u52 52),Z5419,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2955 121),Z6244,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4158 u84 84),(R (R Z7238 u28 28) u88 88),(R Z268 u14 14)⟩,⟨Z1193,(R (R Z5015 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2157,Z5565,Z2157,Z2157⟩,⟨(R u119 Z3255 119),Z6471,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4466,Z7483,(R (R Z488 u76 76) u78 78)⟩,⟨Z1476,(R Z5149 u84 84),Z1476,Z1476⟩,⟨Z2318,Z5819,Z2318,Z2318⟩,⟨Z3524,(R Z6735 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4789 u76 76) u90 90),(R (R Z7736 u28 28) u104 104),(R u71 Z749 71)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5293 u115 115),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2567,(R Z6018 u68 68),Z2567,Z2567⟩,⟨Z3738,(R (R Z6845 u28 28) u68 68),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4030 u76 76) u115 115),(R Z7097 u28 28),(R u65 Z31 65)⟩,⟨Z1046,(R (R (R Z4940 u14 14) u78 78) u90 90),Z1046,Z1046⟩,⟨Z1914,Z5448,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6310 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4258 u90 90),Z7295,(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5042 u14 14) u78 78) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2200 43),Z5610,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3352,(R Z6524 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4630 u115 115),Z7539,(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5181 u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u43 Z2407 43),Z5852,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3574,(R Z6756 u68 68),Z3574,Z3574⟩⟩,⟨⟨(R Z809 u76 76),(R Z4822 u76 76),(R Z7763 u28 28),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5325 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6090,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3787,Z6885,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4070 u14 14) u78 78),(R Z7140 u104 104),(R u65 Z68 65)⟩,⟨Z1080,(R (R (R Z4961 u14 14) u78 78) u115 115),Z1080,Z1080⟩,⟨(R u71 Z2018 71),(R Z5489 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3069 u107 107) u115 115),Z6374,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4310 u90 90),Z7399,(R u7 Z339 7)⟩,⟨Z1369,(R Z5069 u84 84),Z1369,Z1369⟩,⟨(R u43 Z2250 43),Z5668,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3412,Z6592,Z3412,Z3412⟩⟩,⟨⟨Z615,(R (R (R Z4736 u14 14) u76 76) u78 78),(R (R Z7592 u28 28) u104 104),Z615⟩,⟨Z1579,Z5210,Z1579,Z1579⟩,⟨Z2454,(R Z5959 u68 68),Z2454,Z2454⟩,⟨Z3620,(R Z6787 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R Z4862 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,(R Z5356 u90 90),Z1752,Z1752⟩,⟨(R u119 Z2758 119),Z6144,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3841,(R Z6906 u88 88),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4106 u14 14) u78 78),Z7195,Z161⟩,⟨(R Z1127 u118 118),(R (R Z4984 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5519,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6422,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4390,(R (R Z7439 u88 88) u104 104),(R u65 Z418 65)⟩,⟨Z1393,(R Z5098 u84 84),Z1393,Z1393⟩,⟨Z2285,Z5766,Z2285,Z2285⟩,⟨Z3471,(R Z6674 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4758 u76 76) u84 84),(R Z7648 u28 28),(R u7 Z713 7)⟩,⟨Z1601,Z5248,Z1601,Z1601⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z5988 u68 68) u88 88),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3690,(R Z6810 u68 68),Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4899 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1814 u115 115),(R Z5395 u90 90),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u57 Z2939 57),(R Z6192 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,(R (R Z6996 u28 28) u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u76 76),(R Z7077 u104 104),(R u65 Z19 65)⟩,⟨(R Z969 u115 115),(R (R Z4925 u14 14) u78 78),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u116 Z1858 116),Z5425,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2959 121),Z6260,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4170 u84 84) u115 115),(R (R Z7252 u28 28) u104 104),(R u102 Z292 102)⟩,⟨(R Z1206 u56 56),(R (R Z5020 u14 14) u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2162,Z5573,Z2162,Z2162⟩,⟨Z3318,(R (R Z6494 u28 28) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4494 u115 115),Z7506,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1484,(R Z5153 u84 84),Z1484,Z1484⟩,⟨Z2334,Z5827,Z2334,Z2334⟩,⟨Z3545,(R Z6740 u68 68),Z3545,Z3545⟩⟩,⟨⟨Z764,(R (R Z4797 u76 76) u90 90),(R Z7742 u28 28),Z764⟩,⟨(R u1 Z1663 1),(R Z5298 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2583 u52 52),Z6032,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3760,(R Z6853 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4050 u14 14) u78 78) u84 84),Z7112,(R u1 Z36 1)⟩,⟨Z1054,(R (R (R Z4946 u14 14) u78 78) u90 90),Z1054,Z1054⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5453,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z3020 57),Z6340,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4267 u90 90),Z7320,(R u71 Z327 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5047 u14 14) u78 78) u115 115),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2210 43),(R Z5627 u115 115),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3359,(R Z6546 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z550,(R Z4654 u115 115),Z7549,Z550⟩,⟨Z1556,(R Z5192 u84 84),Z1556,Z1556⟩,⟨Z2429,(R Z5864 u115 115),Z2429,Z2429⟩,⟨Z3591,(R Z6761 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),(R Z4831 u76 76),(R Z7798 u104 104),(R u1 Z817 1)⟩,⟨Z1720,(R Z5333 u90 90),Z1720,Z1720⟩,⟨(R u116 Z2706 116),Z6112,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3805,Z6889,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4082 u14 14) u78 78),Z7152,Z88⟩,⟨Z1092,(R (R Z4966 u14 14) u78 78),Z1092,Z1092⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5494 u115 115),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6384 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4322,(R Z7406 u104 104),(R u7 Z343 7)⟩,⟨Z1376,(R (R Z5078 u84 84) u90 90),Z1376,Z1376⟩,⟨Z2254,(R Z5688 u115 115),Z2254,Z2254⟩,⟨Z3422,(R Z6612 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z625,(R (R (R Z4741 u14 14) u76 76) u78 78),Z7605,Z625⟩,⟨Z1583,(R Z5217 u115 115),Z1583,Z1583⟩,⟨Z2459,(R Z5964 u68 68),Z2459,Z2459⟩,⟨Z3641,(R Z6793 u68 68),Z3641,Z3641⟩⟩,⟨⟨Z864,(R Z4876 u76 76),Z864,Z864⟩,⟨Z1758,(R Z5362 u90 90),Z1758,Z1758⟩,⟨(R u62 Z2777 62),(R Z6151 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3860,Z6926,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4115 u14 14) u78 78),Z7203,Z165⟩,⟨(R u7 Z1135 7),(R (R Z4989 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z5527 u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),(R Z6430 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4399,(R (R Z7448 u28 28) u104 104),(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5105 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5772,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3495,Z6690,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4767 u76 76) u84 84),(R (R Z7691 u28 28) u88 88),(R u7 Z720 7)⟩,⟨Z1605,Z5256,Z1605,Z1605⟩,⟨(R u57 Z2512 57),(R Z5996 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,(R Z6815 u68 68),Z3708,Z3708⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4906 u14 14) u78 78) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,(R Z5399 u90 90),Z1818,Z1818⟩,⟨(R u57 Z2943 57),Z6200,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3882,Z7018,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3995 u76 76),(R Z7084 u88 88),(R u65 Z23 65)⟩,⟨Z982,(R (R Z4931 u14 14) u78 78),Z982,Z982⟩,⟨(R Z1893 u38 38),Z5433,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),(R Z6276 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4190 u90 90),(R Z7267 u104 104),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R (R Z5032 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z5583,Z2177,Z2177⟩,⟨Z3323,(R Z6506 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u43 Z500 43),Z4562,(R (R Z7517 u88 88) u104 104),(R u43 Z500 43)⟩,⟨Z1495,(R (R Z5167 u84 84) u115 115),Z1495,Z1495⟩,⟨(R Z2345 u110 110),Z5837,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3551,(R Z6744 u68 68),Z3551,Z3551⟩⟩,⟨⟨(R Z780 u14 14),(R Z4807 u76 76),(R Z7748 u28 28),(R Z780 u14 14)⟩,⟨(R u1 Z1678 1),Z5312,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2589 116),Z6054,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3775,(R (R Z6864 u68 68) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4055 u14 14) u78 78),(R (R Z7123 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z1070,(R (R (R Z4951 u14 14) u78 78) u90 90),Z1070,Z1070⟩,⟨Z1977,Z5469,Z1977,Z1977⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6358 u88 88),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u90 90),Z7337,(R u71 Z331 71)⟩,⟨Z1341,(R (R Z5053 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2242,Z5636,Z2242,Z2242⟩,⟨Z3378,(R Z6554 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z557,Z4670,(R Z7568 u28 28),Z557⟩,⟨Z1562,(R Z5198 u90 90),Z1562,Z1562⟩,⟨Z2441,(R Z5910 u88 88),Z2441,Z2441⟩,⟨Z3609,(R Z6773 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z827 1),(R Z4839 u76 76),Z7812,(R u1 Z827 1)⟩,⟨(R u102 Z1739 102),(R Z5340 u90 90),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2729,Z6118,Z2729,Z2729⟩,⟨Z3813,Z6893,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4091 u14 14) u78 78),(R Z7163 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4972 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5502 u115 115),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3107,Z6402,Z3107,Z3107⟩⟩,⟨⟨Z387,Z4347,(R Z7413 u28 28),Z387⟩,⟨Z1385,(R (R Z5084 u84 84) u90 90),Z1385,Z1385⟩,⟨Z2258,Z5696,Z2258,Z2258⟩,⟨Z3433,(R Z6636 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R (R Z4746 u14 14) u76 76) u78 78) u115 115),(R Z7613 u104 104),(R Z646 u78 78)⟩,⟨Z1589,Z5227,Z1589,Z1589⟩,⟨(R Z2475 u64 64),(R Z5972 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3654,(R Z6798 u68 68),Z3654,Z3654⟩⟩,⟨⟨Z877,(R Z4885 u76 76),Z877,Z877⟩,⟨Z1768,(R (R Z5377 u90 90) u115 115),Z1768,Z1768⟩,⟨(R u120 (R u119 Z2853 119) 120),Z6158,(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,⟨Z3864,Z6953,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4126 u84 84) u90 90),Z7211,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z4995 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),(R Z5546 u115 115),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3199 126),Z6438,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,Z4416,(R Z7463 u104 104),Z436⟩,⟨Z1447,(R Z5113 u84 84),Z1447,Z1447⟩,⟨Z2297,Z5777,Z2297,Z2297⟩,⟨Z3505,(R Z6717 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R Z4776 u76 76),(R (R Z7713 u88 88) u104 104),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5275,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z6004 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3715,(R (R (R Z6834 u68 68) u88 88) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z922,(R (R (R Z4911 u14 14) u78 78) u84 84),Z922,Z922⟩,⟨Z1823,(R Z5404 u90 90),Z1823,Z1823⟩,⟨(R u57 Z2947 57),(R Z6214 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3895 u76 76),Z7040,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3935,(R Z7048 u104 104),(R u1 Z7 1)⟩,⟨Z940,(R (R (R Z4917 u14 14) u78 78) u84 84),Z940,Z940⟩,⟨Z1833,(R Z5413 u90 90),Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z6224,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4142 u84 84),Z7223,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5001 u14 14) u78 78),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2149,(R Z5561 u115 115),Z2149,Z2149⟩,⟨(R (R Z3233 u55 55) u64 64),Z6460,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z460,(R Z4450 u115 115),Z7471,Z460⟩,⟨(R Z1470 u30 30),(R (R Z5133 u84 84) u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,Z5785,Z2310,Z2310⟩,⟨Z3519,(R Z6731 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4784 u76 76) u90 90),(R Z7733 u28 28),(R u71 Z745 71)⟩,⟨Z1644,Z5290,Z1644,Z1644⟩,⟨(R Z2556 u115 115),(R Z6014 u68 68),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3733,(R (R Z6842 u28 28) u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4018 u76 76),Z7091,(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z4937 u14 14) u78 78) u90 90),Z1023,Z1023⟩,⟨(R u102 Z1902 102),Z5444,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6300,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4230,(R Z7284 u104 104),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R (R Z5038 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2194 43),Z5596,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3339,(R (R Z6516 u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z540 u76 76),Z4582,(R Z7527 u28 28),(R Z540 u76 76)⟩,⟨(R u126 Z1530 126),(R (R Z5173 u84 84) u115 115),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R Z5845 u115 115),Z2401,Z2401⟩,⟨Z3569,(R (R Z6753 u68 68) u88 88),Z3569,Z3569⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4816 u76 76),(R Z7756 u28 28),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1698 65),(R Z5321 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6078,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3783,(R (R Z6875 u68 68) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4063 u14 14) u78 78),(R (R Z7132 u28 28) u104 104),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z4958 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5486,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),Z6366,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4298 u90 90),(R (R Z7357 u28 28) u104 104),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z5066 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 Z2247 43),Z5665,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3386,(R Z6584 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R Z7589 u28 28),(R Z572 u28 28)⟩,⟨Z1574,(R Z5204 u90 90),Z1574,Z1574⟩,⟨Z2451,(R Z5956 u68 68),Z2451,Z2451⟩,⟨Z3616,(R (R Z6783 u28 28) u68 68),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z847 65),(R Z4848 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1749 102),(R Z5351 u90 90),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2744,(R Z6130 u28 28),Z2744,Z2744⟩,⟨Z3837,Z6898,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4102 u14 14) u78 78) u115 115),Z7182,Z156⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4979 u14 14) u78 78),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5513,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4370,(R Z7424 u28 28),(R u1 Z404 1)⟩,⟨Z1390,(R Z5094 u84 84),Z1390,Z1390⟩,⟨Z2279,Z5707,Z2279,Z2279⟩,⟨Z3447,(R Z6656 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z705,(R (R (R Z4752 u76 76) u84 84) u90 90),Z7627,Z705⟩,⟨Z1595,Z5240,Z1595,Z1595⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5980 u68 68),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3665,(R Z6806 u68 68),Z3665,Z3665⟩⟩,⟨⟨Z887,(R Z4893 u76 76),Z887,Z887⟩,⟨(R u43 Z1782 43),(R Z5391 u90 90),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u119 Z2866 119),Z6184,(R u119 Z2866 119),(R u119 Z2866 119)⟩,⟨Z3875,(R Z6972 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3975 u14 14) u76 76) u78 78),Z7068,(R u1 Z16 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z4922 u14 14) u78 78),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1846,Z5421,Z1846,Z1846⟩,⟨(R u121 Z2956 121),Z6248,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4159 u84 84),(R Z7241 u88 88),(R (R Z269 u14 14) u38 38)⟩,⟨Z1199,(R (R (R Z5016 u14 14) u78 78) u115 115),Z1199,Z1199⟩,⟨Z2159,Z5566,Z2159,Z2159⟩,⟨(R u119 Z3257 119),Z6472,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4474,(R Z7491 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1478,(R Z5150 u84 84),Z1478,Z1478⟩,⟨Z2320,Z5821,Z2320,Z2320⟩,⟨Z3528,(R (R Z6737 u68 68) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4793 u76 76) u90 90),(R Z7737 u28 28),(R u71 Z751 71)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5294,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2579,(R Z6020 u68 68),Z2579,Z2579⟩,⟨Z3741,(R Z6849 u68 68),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4035 u76 76),Z7100,(R u65 Z32 65)⟩,⟨Z1049,(R (R (R Z4942 u14 14) u78 78) u90 90),Z1049,Z1049⟩,⟨Z1923,(R Z5449 u115 115),Z1923,Z1923⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6316,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4259 u90 90),Z7301,(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R Z5043 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2204 43),Z5611,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3353,(R Z6534 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u107 107),Z4635,(R Z7541 u104 104),(R Z545 u107 107)⟩,⟨Z1553,(R Z5182 u84 84),Z1553,Z1553⟩,⟨(R u43 Z2408 43),(R Z5853 u115 115),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3575,(R Z6757 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4825 u76 76),(R Z7777 u104 104),(R (R Z810 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),(R Z5326 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2639 u55 55),Z6103,(R Z2639 u55 55),(R Z2639 u55 55)⟩,⟨Z3789,Z6886,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4071 u14 14) u78 78),Z7141,(R u65 Z69 65)⟩,⟨Z1082,(R (R Z4962 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5490,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3071,Z6378,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R Z4311 u90 90),(R Z7400 u88 88),(R u7 Z340 7)⟩,⟨Z1372,(R Z5071 u84 84),Z1372,Z1372⟩,⟨(R u43 Z2251 43),Z5670,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3413,Z6602,Z3413,Z3413⟩⟩,⟨⟨Z618,(R (R (R Z4737 u14 14) u76 76) u78 78),(R Z7593 u28 28),Z618⟩,⟨Z1580,Z5212,Z1580,Z1580⟩,⟨Z2455,(R Z5960 u68 68),Z2455,Z2455⟩,⟨Z3632,(R (R Z6788 u68 68) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),(R Z4864 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1755 102),(R Z5357 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u119 Z2761 119),Z6148,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3854,Z6910,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4107 u14 14) u78 78),Z7198,Z162⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z4985 u14 14) u78 78),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5520,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6424,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4391,(R Z7445 u28 28),(R u65 Z421 65)⟩,⟨Z1427,(R Z5100 u84 84),Z1427,Z1427⟩,⟨(R Z2289 u107 107),Z5768,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3472,(R Z6675 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4760 u76 76) u84 84),Z7667,(R u7 Z714 7)⟩,⟨Z1602,Z5251,Z1602,Z1602⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z5990 u28 28) u68 68),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3691,(R Z6811 u68 68),Z3691,Z3691⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4900 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5396 u90 90),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u57 Z2940 57),(R Z6194 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,(R Z6997 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u76 76) u90 90),Z7078,(R u65 Z20 65)⟩,⟨Z971,(R (R Z4927 u14 14) u78 78),Z971,Z971⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5426 u115 115),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u121 Z2960 121),Z6264,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4182 u84 84),(R Z7253 u28 28),(R Z294 u78 78)⟩,⟨(R Z1207 u56 56),(R (R Z5029 u14 14) u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,Z5576,Z2164,Z2164⟩,⟨Z3319,(R (R Z6496 u28 28) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z493,Z4498,Z7508,Z493⟩,⟨Z1485,(R Z5155 u84 84),Z1485,Z1485⟩,⟨Z2336,(R Z5828 u115 115),Z2336,Z2336⟩,⟨Z3546,(R Z6741 u68 68),Z3546,Z3546⟩⟩,⟨⟨Z777,(R Z4799 u76 76),(R (R Z7743 u28 28) u104 104),Z777⟩,⟨(R u1 Z1666 1),Z5301,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u52 52),Z6034,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3762,(R Z6856 u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4051 u14 14) u78 78) u84 84),Z7114,(R u1 Z37 1)⟩,⟨Z1058,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115),Z1058,Z1058⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5466,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6350,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4274 u90 90),(R Z7322 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5049 u14 14) u78 78) u115 115),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u43 Z2212 43),Z5631,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3372,(R Z6548 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z551,(R Z4656 u115 115),(R Z7557 u104 104),Z551⟩,⟨Z1557,(R Z5193 u90 90),Z1557,Z1557⟩,⟨Z2430,Z5871,Z2430,Z2430⟩,⟨Z3593,(R Z6767 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z821 1),(R Z4834 u76 76),Z7799,(R u1 Z821 1)⟩,⟨Z1726,(R (R Z5335 u90 90) u115 115),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6114,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3806,(R Z6890 u88 88),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4083 u14 14) u78 78),(R Z7153 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,(R (R Z4967 u14 14) u78 78),Z1095,Z1095⟩,⟨Z2035,Z5497,Z2035,Z2035⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6386,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4330,Z7407,(R u7 Z344 7)⟩,⟨Z1377,(R (R Z5080 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2255,Z5691,Z2255,Z2255⟩,⟨Z3425,Z6620,Z3425,Z3425⟩⟩,⟨⟨Z638,(R (R (R Z4743 u14 14) u76 76) u78 78),(R Z7607 u104 104),Z638⟩,⟨Z1585,Z5218,Z1585,Z1585⟩,⟨Z2461,(R Z5966 u68 68),Z2461,Z2461⟩,⟨Z3642,(R Z6794 u68 68),Z3642,Z3642⟩⟩,⟨⟨Z866,(R Z4879 u76 76),Z866,Z866⟩,⟨Z1762,(R Z5374 u90 90),Z1762,Z1762⟩,⟨(R u62 Z2781 62),(R Z6152 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3861,Z6939,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4118 u14 14) u78 78),(R Z7204 u88 88),Z166⟩,⟨(R u7 Z1137 7),(R (R Z4990 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5531,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3182 62),(R Z6432 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4406,(R Z7449 u28 28),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5107 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5773,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3498,Z6692,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4768 u76 76) u90 90),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u7 Z722 7)⟩,⟨Z1606,Z5271,Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z5998 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R (R Z6818 u68 68) u88 88),Z3710,Z3710⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4907 u14 14) u78 78) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1819,(R Z5401 u90 90),Z1819,Z1819⟩,⟨(R u57 Z2944 57),Z6208,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3883,(R Z7027 u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3998 u76 76),(R Z7085 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4932 u14 14) u78 78) u115 115),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1894 u38 38),Z5435,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2964 121),Z6278,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4191 u90 90),Z7268,(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R (R Z5034 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u110 110),Z5586,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3325,(R Z6508 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u43 Z503 43),Z4566,(R Z7518 u88 88),(R u43 Z503 43)⟩,⟨Z1496,(R Z5168 u84 84),Z1496,Z1496⟩,⟨(R Z2346 u110 110),(R Z5838 u115 115),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3563,(R Z6745 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z783,(R Z4809 u76 76),(R (R Z7749 u28 28) u104 104),Z783⟩,⟨(R u65 Z1689 65),(R Z5315 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),Z6056,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3776,(R Z6865 u68 68),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7124 u88 88),(R u1 Z41 1)⟩,⟨Z1072,(R (R Z4952 u14 14) u78 78),Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z5471,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z6359 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4286 u90 90),(R Z7347 u88 88),(R u71 Z332 71)⟩,⟨Z1352,(R (R Z5056 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u43 Z2243 43),Z5637,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3380,(R Z6558 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z559,Z4686,(R (R Z7578 u28 28) u88 88),Z559⟩,⟨Z1563,(R Z5200 u90 90),Z1563,Z1563⟩,⟨Z2443,Z5918,Z2443,Z2443⟩,⟨Z3610,(R Z6775 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z828 1),(R Z4842 u76 76),(R Z7823 u104 104),(R u1 Z828 1)⟩,⟨Z1740,(R Z5345 u90 90),Z1740,Z1740⟩,⟨Z2738,Z6120,Z2738,Z2738⟩,⟨Z3823,Z6894,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4094 u14 14) u78 78),(R Z7164 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R (R Z4973 u14 14) u78 78),Z1107,Z1107⟩,⟨(R (R Z2054 u38 38) u56 56),Z5504,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u116 Z3117 116),Z6404,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4350 u115 115),Z7416,(R u1 Z389 1)⟩,⟨Z1386,(R (R Z5086 u84 84) u90 90),Z1386,Z1386⟩,⟨Z2259,(R Z5698 u115 115),Z2259,Z2259⟩,⟨Z3437,Z6638,Z3437,Z3437⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4747 u14 14) u76 76) u78 78),Z7614,(R Z647 u78 78)⟩,⟨Z1590,Z5233,Z1590,Z1590⟩,⟨(R Z2477 u64 64),(R Z5974 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3656,(R Z6799 u68 68),Z3656,Z3656⟩⟩,⟨⟨Z878,(R Z4887 u76 76),Z878,Z878⟩,⟨(R u43 Z1770 43),(R Z5378 u90 90),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u120 (R u119 Z2854 119) 120),Z6172,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,⟨Z3866,Z6955,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4130 u84 84),Z7212,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4996 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z5547,Z2136,Z2136⟩,⟨(R u126 Z3206 126),Z6440,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,Z4422,Z7464,Z440⟩,⟨Z1458,(R Z5115 u84 84),Z1458,Z1458⟩,⟨Z2299,Z5778,Z2299,Z2299⟩,⟨Z3509,(R Z6718 u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z736 71),(R Z4778 u76 76),(R Z7714 u88 88),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5285,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6006 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R (R Z6835 u68 68) u88 88),Z3716,Z3716⟩⟩,⟨⟨Z924,(R (R (R Z4913 u14 14) u78 78) u84 84),Z924,Z924⟩,⟨Z1825,(R Z5406 u90 90),Z1825,Z1825⟩,⟨(R u57 Z2948 57),(R Z6216 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z3899 u14 14) u78 78),(R Z7043 u28 28),(R (R Z3899 u14 14) u78 78),(R (R Z3899 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36894 ok36894)
