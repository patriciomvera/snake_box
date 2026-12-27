import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27436 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372062982216054931510) (lf 155653) (lf 155653)) (node (lf 4228259887) (lf 138002265882686) (lf 4228259887) (lf 4228259887)) (node (lf 122610379350227) (lf 828752501456273430) (lf 122610379350227) (lf 122610379350227)) (lf 3359031)) (node (node (lf 1187981) (lf 8265123246295321624660) (lf 1187981) (lf 1187981)) (node (lf 1414164371814563866) (lf 8781325793804024987656) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007331) (lf 828759099465662500) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 837756402579759250) (lf 1130493675819008012) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1468216364308684866) (lf 882780300735184904) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114718415) (lf 12348883006) (lf 17114718415) (lf 17114718415)) (lf 8265123215508996046876)) (node (node (lf 94569074278532) (lf 138002265882656) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 828744804740546580) (lf 14966972615) (lf 14966972615)) (lf 2056429) (lf 126456722931776))) (node (node (node (lf 9463472261) (lf 123157785346106) (lf 9463472261) (lf 9463472261)) (node (lf 11215908654132681342992) (lf 1130522267282505802) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794717) (lf 972859988790198294) (lf 794717) (lf 794717)) (lf 3227975)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 74773770272776) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029942616135) (lf 7969786164642314584102) (lf 61029942616135) (lf 61029942616135)) (lf 3539325)) (node (node (lf 121506572181645) (lf 1103472078591655956) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745221) (lf 666609712812425228) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007267) (lf 891820483057057854) (lf 2007267) (lf 2007267)) (lf 123156845821996)) (node (node (lf 1035927981531652258) (lf 1130514568150859812) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981901281160872082) (lf 909808493555613716) (lf 981901281160872082) (lf 981901281160872082)) (lf 1720444884563509310) (lf 136353669906516))) (node (node (node (lf 109960827576452) (lf 9150485886046581620800) (lf 109960827576452) (lf 109960827576452)) (node (lf 34638307680295) (lf 6124949611188743929864) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913288357932668928030) (lf 747687700647411744) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3440987)) (node (node (lf 100615985488019) (lf 138003608412254) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115490054320) (lf 8191102041038283653128) (lf 106115490054320) (lf 106115490054320)) (node (lf 1108016365720617126) (lf 7453376409769309945894) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 125354795368476)) (node (node (lf 6375596055) (lf 1130496975025029142) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 6493929530858903093260) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 1071965570348154950) (lf 958549) (lf 958549)) (lf 9371810775139363586092)) (node (node (lf 10994520702001000833058) (lf 1130514568285077542) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9003002018649834291348) (lf 7969786154746709934100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293453) (lf 126459138850916))) (node (node (node (lf 1302673) (lf 8486457146985404858440) (lf 1302673) (lf 1302673)) (node (lf 1107986675685277846) (lf 7453151213295266594824) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332690018337) (lf 6979829792) (lf 53332690018337) (lf 53332690018337)) (lf 3359079)) (node (node (lf 1269787) (lf 1103489669972656136) (lf 1269787) (lf 1269787)) (node (lf 6778593349) (lf 792708308187611144) (lf 6778593349) (lf 6778593349)) (node (lf 6644391979) (lf 882798992432857130) (lf 6644391979) (lf 6644391979)) (lf 9371810766343270563868)) (node (node (lf 2886000675) (lf 1130511268944838682) (lf 2886000675) (lf 2886000675)) (node (lf 1495245658788495372) (lf 6494001588452941152268) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 16577781943) (lf 119858981978166)) (node (node (lf 95119232770189) (lf 138000520953904) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159866671304) (lf 909808495569223700) (lf 123159866671304) (lf 123159866671304)) (lf 3178785) (lf 8265006136212335362102)))) (node (node (node (node (lf 1161964990027153412) (lf 8265006138411358617658) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4228243495) (lf 1103490773510832196) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 6494001593950499291158) (lf 122610245001371) (lf 122610245001371)) (lf 3440955)) (node (node (lf 1204243) (lf 9371954912317672259668) (lf 1204243) (lf 1204243)) (node (lf 1126003273486385306) (lf 7969687068957837836296) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 13134604255219359170628) (lf 101166076117028) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3449251)) (node (node (lf 981886983952621714) (lf 1130500272888872972) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 113263121064130) (lf 8191246156226359771144) (lf 113263121064130) (lf 113263121064130)) (node (lf 16040960177) (lf 107764488405060) (lf 16040960177) (lf 16040960177)) (lf 8412724189696705167388)) (node (node (lf 1026915284114751620) (lf 16845176864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843407) (lf 675621314945531924) (lf 1843407) (lf 1843407)) (lf 2007261) (lf 1638472))) (node (node (node (lf 10000375941) (lf 8486484160886587736122) (lf 10000375941) (lf 10000375941)) (node (lf 11879686289) (lf 138002266128458) (lf 11879686289) (lf 11879686289)) (node (lf 761885) (lf 8781650060673777647638) (lf 761885) (lf 761885)) (lf 3457353)) (node (node (lf 1220629) (lf 9150593986731289870426) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608856825886) (lf 828752500516749320) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 108203214782563847118798886) (lf 882806693175001126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441023)) (node (node (lf 990895282651873420) (lf 134702523645972) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12101532535098123534404) (lf 6493920523659648335884) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023651) (lf 122052770775102) (lf 2023651) (lf 2023651)) (lf 139649520484396)) (node (node (lf 3288653833) (lf 137999715991588) (lf 3288653833) (lf 3288653833)) (node (lf 121510599237843) (lf 7305649324896429572116) (lf 121510599237843) (lf 121510599237843)) (lf 140204511772894) (lf 1867876))) (node (node (node (lf 109960827576452) (lf 136352327729216) (lf 109960827576452) (lf 109960827576452)) (node (lf 65425170161687) (lf 630578721601978376) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025195679) (lf 90166933094432) (lf 123710025195679) (lf 123710025195679)) (lf 3277151)) (node (node (lf 100066162565266) (lf 1130485978969063432) (lf 100066162565266) (lf 100066162565266)) (node (lf 13356277955) (lf 828755799051681800) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 909818391173873702) (lf 7047274597) (lf 7047274597)) (lf 6863008536317934354460)) (node (node (lf 14966579351) (lf 1130514567211335702) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 7305604284502109274124) (lf 614467) (lf 614467)) (node (lf 2023543) (lf 1071978764487688286) (lf 2023543) (lf 2023543)) (lf 9371846803936382615596)) (node (node (lf 95669055742114) (lf 1103512761730449446) (lf 95669055742114) (lf 95669055742114)) (node (lf 6510288981) (lf 999900282278887444) (lf 6510288981) (lf 6510288981)) (lf 3260687) (lf 139653412798566))) (node (node (node (lf 1695903) (lf 136352864600136) (lf 1695903) (lf 1695903)) (node (lf 12886417590) (lf 5682272789415183171592) (lf 12886417590) (lf 12886417590)) (node (lf 15101321437) (lf 999907975236206624) (lf 15101321437) (lf 15101321437)) (lf 3228009)) (node (node (lf 10404368998033204142098) (lf 1130522262853320712) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 125908377182403) (lf 909828288926007304) (lf 125908377182403) (lf 125908377182403)) (node (lf 199018181902378) (lf 101166881423408) (lf 199018181902378) (lf 199018181902378)) (lf 8265042150715703230492)) (node (node (lf 15235063971) (lf 134700510019610) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 765688909446594572) (lf 6375989323) (lf 6375989323)) (lf 1693419988264583272) (lf 139650191573046)) (node (node (lf 130304007577741) (lf 1130525564072607792) (lf 130304007577741) (lf 130304007577741)) (node (lf 1117015867454554312) (lf 8781650059574266019860) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3227941) (lf 9371810780636921724982)))) (node (node (node (node (lf 1335443) (lf 9371810782835944980538) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 134703328591940) (lf 11879702695) (lf 11879702695)) (node (lf 9224362949183415074970) (lf 8781397859094644441110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3350935)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (node (lf 12685107373) (lf 747672307484590088) (lf 12685107373) (lf 12685107373)) (node (lf 125909316706469) (lf 891802893152731172) (lf 125909316706469) (lf 125909316706469)) (lf 3187075)) (node (node (lf 15944730714125) (lf 1130525561656688652) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457663250626) (lf 909801898499457032) (lf 126457663250626) (lf 126457663250626)) (node (lf 974965) (lf 972888582535184458) (lf 974965) (lf 974965)) (lf 9371981903129110954012)) (node (node (lf 10847144912193109418018) (lf 1103475378200330276) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 123159128375440) (lf 7305604288900155785236) (lf 123159128375440) (lf 123159128375440)) (lf 1810621) (lf 126457259802696))) (node (node (node (lf 13221666949) (lf 8486511182484352008250) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 138003608305758) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 891797393312579610) (lf 15101305045) (lf 15101305045)) (lf 3375445)) (node (node (lf 117108525670533) (lf 9371981940512506298464) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926223028272) (lf 738665112659066888) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 999900283486847014) (lf 135805726941383) (lf 135805726941383)) (lf 8043555121041219354652)) (node (node (lf 2214846491) (lf 1103500665894404116) (lf 2214846491) (lf 2214846491)) (node (lf 110514274869385) (lf 7305577262904345001996) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056403) (lf 909834883848290372) (lf 2056403) (lf 2056403)) (lf 7379535393577343860780)) (node (node (lf 7046832165) (lf 1130500274633703462) (lf 7046832165) (lf 7046832165)) (node (lf 121510599237829) (lf 828753600833699860) (lf 121510599237829) (lf 121510599237829)) (lf 3318163) (lf 123159932829786))) (node (node (node (lf 95118293082253) (lf 9150593972437638709312) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957911) (lf 6051198663690790535176) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202699612319) (lf 91266444738592) (lf 140202699612319) (lf 140202699612319)) (lf 3440993)) (node (node (lf 2214780937) (lf 1103472077786349576) (lf 2214780937) (lf 2214780937)) (node (lf 13624729795) (lf 8191120055436793167880) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 999890383721447462) (lf 66527500738633) (lf 66527500738633)) (lf 9371765730346996776988)) (node (node (lf 53330676293661) (lf 137998776467478) (lf 53330676293661) (lf 53330676293661)) (node (lf 13826089154) (lf 101164465258508) (lf 13826089154) (lf 13826089154)) (lf 8523800679) (lf 136350985551916)) (node (node (lf 1417261) (lf 1130511270018580522) (lf 1417261) (lf 1417261)) (node (lf 66526963769417) (lf 909808493555859476) (lf 66526963769417) (lf 66526963769417)) (lf 3227927) (lf 8043618185729653817398))) (node (node (node (lf 1140957193) (lf 8486529204579442917448) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 6493929528659879837704) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 130849266532384) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 120407194837147) (lf 1130534357481406472) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182341) (lf 882780298319216648) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 96764003074096) (lf 1957999) (lf 1957999)) (lf 8265096193911231774748)) (node (node (lf 12013887651) (lf 137999715434528) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 999900281742016524) (lf 7449862223) (lf 7449862223)) (lf 136905708437720) (lf 119859250413626)) (node (node (lf 8707709976289488486564) (lf 16845832254) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133398212635) (lf 792716001010778134) (lf 51133398212635) (lf 51133398212635)) (lf 3408169) (lf 136351656640566)))) (node (node (node (node (lf 872488965) (lf 116560715481146) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 134703462809670) (lf 16040452263) (lf 16040452263)) (node (lf 6241869909) (lf 909828289865531414) (lf 6241869909) (lf 6241869909)) (lf 3506497)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 891787497707929608) (lf 12684992669) (lf 12684992669)) (node (lf 1099004218327990436) (lf 828755801064947750) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3416479)) (node (node (lf 86322065875085) (lf 1103464382010146836) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 8781650052977196253192) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 118759604682840) (lf 679987) (lf 679987)) (lf 109962706092076)) (node (node (lf 100067236438178) (lf 137999715647524) (lf 100067236438178) (lf 100067236438178)) (node (lf 14295916739) (lf 747678904554356756) (lf 14295916739) (lf 14295916739)) (lf 69826975096895) (lf 119860995244116))) (node (node (node (lf 139273) (lf 9371981919621785370682) (lf 139273) (lf 139273)) (node (lf 12550824099) (lf 5460866824533992112136) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 891813891624452122) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 116558232961156) (lf 137997837049864) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115490054320) (lf 747672309095251976) (lf 106115490054320) (lf 106115490054320)) (node (lf 1108016365720846534) (lf 972868784883220518) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 116558702215196)) (node (node (lf 2080595991) (lf 137998775877654) (lf 2080595991) (lf 2080595991)) (node (lf 13490495625) (lf 666609717644263436) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 8781560015069509140550) (lf 1728691) (lf 1728691)) (lf 8486340038001930223660)) (node (node (lf 1333122667527831560) (lf 1103489671985922086) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 9003002018649834406084) (lf 8781397857995132813332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178765) (lf 125359358771296))) (node (node (node (lf 94568470151309) (lf 9371981922920320254016) (lf 94568470151309) (lf 94568470151309)) (node (lf 100617327796375) (lf 828743704423596040) (lf 100617327796375) (lf 100617327796375)) (node (lf 9371954918371161129118) (lf 111063023042592) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391845)) (node (node (lf 5972959253) (lf 1130500272620437512) (lf 5972959253) (lf 5972959253)) (node (lf 15235375299) (lf 7231916385199915925512) (lf 15235375299) (lf 15235375299)) (node (lf 13282196222757368004680) (lf 101166478770218) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 105563585773596)) (node (node (lf 87046201075363972919820304) (lf 1130494776270176282) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730061) (lf 76972793528332) (lf 5033730061) (lf 5033730061)) (lf 16712130791) (lf 9150620983040286703660)) (node (node (lf 26941055082509) (lf 1130525563669954602) (lf 26941055082509) (lf 26941055082509)) (node (lf 136904298930389) (lf 8191246162823429537812) (lf 136904298930389) (lf 136904298930389)) (lf 3195163) (lf 9150422830154240180278))) (node (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115739) (lf 7453160220494521352200) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504023779) (lf 7969741127546529169444) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 102815008776339) (lf 1130488178260787212) (lf 102815008776339) (lf 102815008776339)) (node (lf 8412670170696942895236) (lf 7305793433487435923464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503584176538181550126) (lf 108863999754302) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 123155772080156)) (node (node (lf 6778363941) (lf 16844832800) (lf 6778363941) (lf 6778363941)) (node (lf 1958095) (lf 1071933684510949388) (lf 1958095) (lf 1958095)) (lf 2089211) (lf 1572928)) (node (node (lf 8707709976289488437388) (lf 16443179112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 50033349713947) (lf 82470351667222) (lf 50033349713947) (lf 50033349713947)) (lf 3309867) (lf 8486511180285328752694))))) (node (node (node (node (node (lf 286725) (lf 7822284280641524072506) (lf 286725) (lf 286725)) (node (lf 3154468903) (lf 138003608223806) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350171) (lf 7231862349700968775702) (lf 122610379350171) (lf 122610379350171)) (lf 3408183)) (node (node (lf 11879456905) (lf 9150566961834990714964) (lf 11879456905) (lf 11879456905)) (node (lf 103916399648923) (lf 693629111553441800) (lf 103916399648923) (lf 103916399648923)) (node (lf 1035953273856082082) (lf 7969786163542802956324) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375481)) (node (node (lf 981871590655615122) (lf 1103473177566429196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12027736546106405347394) (lf 8781532959386884407304) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 17114718383) (lf 130854232637502) (lf 17114718383) (lf 17114718383)) (lf 8486484144393913319452)) (node (node (lf 125355869642914) (lf 138003205521440) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 7305586274501646270484) (lf 16040714439) (lf 16040714439)) (lf 2056413) (lf 136352327729216))) (node (node (node (lf 10000343173) (lf 125356808634426) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 999910175803162698) (lf 11879702701) (lf 11879702701)) (node (lf 6510321693) (lf 882787997316579350) (lf 6510321693) (lf 6510321693)) (lf 3260743)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 6125057697579801018376) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 8191147093527231856678) (lf 61029942616103) (lf 61029942616103)) (lf 3359103)) (node (node (lf 846763051944411276) (lf 1130494775867523092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166948361) (lf 6051198665889813790732) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 107759119401022) (lf 2007251) (lf 2007251)) (lf 125355869110316)) (node (node (lf 3288653861) (lf 1103500666968145956) (lf 3288653861) (lf 3288653861)) (node (lf 1744981) (lf 972858889278324756) (lf 1744981) (lf 1744981)) (lf 140204310388959) (lf 139652204838996))) (node (node (node (lf 109960827576452) (lf 116561118134336) (lf 109960827576452) (lf 109960827576452)) (node (lf 34638307680279) (lf 6272523563778688778248) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913288357382577569822) (lf 792723697592205344) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473755)) (node (node (lf 10604437650) (lf 138004682154094) (lf 10604437650) (lf 10604437650)) (node (lf 1597507) (lf 747672311913824264) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 7969885243834116915238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126454307012636)) (node (node (lf 6375858207) (lf 1130500273559961622) (lf 6375858207) (lf 6375858207)) (node (lf 6107553867) (lf 6051225687487578062860) (lf 6107553867) (lf 6107553867)) (node (lf 2040053) (lf 999910174930747466) (lf 2040053) (lf 2040053)) (lf 109962706092076)) (node (node (lf 102816082665643) (lf 1130525563401519142) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777753) (lf 792714905257377812) (lf 1777753) (lf 1777753)) (lf 3162383) (lf 136354743648356))) (node (node (node (lf 1433745) (lf 9371900862525073948744) (lf 1433745) (lf 1433745)) (node (lf 1107986675685179542) (lf 7969660047360073564168) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1585320401457348696) (lf 891820483057057824) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424615)) (node (node (lf 50029725442067) (lf 1130512367248523272) (lf 50029725442067) (lf 50029725442067)) (node (lf 6778691653) (lf 8781442887394336833544) (lf 6778691653) (lf 6778691653)) (node (lf 199018987405386) (lf 891806191687614506) (lf 199018987405386) (lf 199018987405386)) (lf 7822320292945868685340)) (node (node (lf 11208532131) (lf 1130512368456482842) (lf 11208532131) (lf 11208532131)) (node (lf 182525104783372) (lf 828753600296828940) (lf 182525104783372) (lf 182525104783372)) (lf 1144050661371723958) (lf 123157516910646)) (node (node (lf 103915728511141) (lf 1130512369932877872) (lf 103915728511141) (lf 103915728511141)) (node (lf 136354476007636) (lf 8781559987581718446100) (lf 136354476007636) (lf 136354476007636)) (lf 3211553) (lf 8412580088802280210486)))) (node (node (node (node (lf 1204357) (lf 8412580091001303466042) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 1130514570298343492) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675210) (lf 828753600967917590) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473723)) (node (node (lf 1543675923) (lf 9371981933915436531796) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 8191047997842755108872) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604255219359170596) (lf 972878685588357156) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3473785)) (node (node (lf 1286173) (lf 137998105034764) (lf 1286173) (lf 1286173)) (node (lf 1035941177416278210) (lf 891787499989942280) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1958065) (lf 972886383511928902) (lf 1958065) (lf 1958065)) (lf 8486511165991677591580)) (node (node (lf 125355869642884) (lf 138004682096672) (lf 125355869642884) (lf 125355869642884)) (node (lf 1843401) (lf 6051225691885624573972) (lf 1843401) (lf 1843401)) (lf 2007229) (lf 119860189937736))) (node (node (node (lf 11074117765) (lf 9150566947541339553850) (lf 11074117765) (lf 11074117765)) (node (lf 12953460881) (lf 1130534361910591562) (lf 12953460881) (lf 12953460881)) (node (lf 15101305051) (lf 738675003700281370) (lf 15101305051) (lf 15101305051)) (lf 3391821)) (node (node (lf 5704491029) (lf 9371954915616207143002) (lf 5704491029) (lf 5704491029)) (node (lf 96114251522628260181950494) (lf 7231862342004387381256) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143526599) (lf 891813892429758502) (lf 131407143526599) (lf 131407143526599)) (lf 3539327)) (node (node (lf 8117414155484147122316) (lf 137998641905684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12101532535098123517960) (lf 828743704692031500) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023635) (lf 7453376426261984362564) (lf 2023635) (lf 2023635)) (lf 8486322023603420708908)) (node (node (lf 7046832167) (lf 1103512761596231716) (lf 7046832167) (lf 7046832167)) (node (lf 119311307530437) (lf 7969732111551181389844) (lf 119311307530437) (lf 119311307530437)) (lf 140204511707358) (lf 1884262))) (node (node (node (lf 1155085) (lf 8265123235300205346880) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 5534689829625983565832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862863) (lf 792724797103849504) (lf 140202833862863) (lf 140202833862863)) (lf 3318163)) (node (node (lf 2214780949) (lf 1130488177992351752) (lf 2214780949) (lf 2214780949)) (node (lf 13624713411) (lf 7231889363602151653384) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 8781559997477323096102) (lf 66527500755017) (lf 66527500755017)) (lf 7822239228152575868956)) (node (node (lf 122056462254230) (lf 1130522263792844822) (lf 122056462254230) (lf 122056462254230)) (node (lf 745547) (lf 7969687071156861091852) (lf 745547) (lf 745547)) (lf 8523817079) (lf 116559775957036)) (node (node (lf 102266259734699) (lf 1130534359494672422) (lf 102266259734699) (lf 102266259734699)) (node (lf 66526426865737) (lf 101165002719252) (lf 66526426865737) (lf 66526426865737)) (lf 3293455) (lf 139654620758136))) (node (node (node (lf 1695919) (lf 139651399532616) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 675614713043927048) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321433) (lf 108858631045152) (lf 15101321433) (lf 15101321433)) (lf 3359083)) (node (node (lf 10404369013426501156891) (lf 1130525561388253192) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 125908377215173) (lf 972878683709308936) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941733) (lf 909828291610361904) (lf 1941733) (lf 1941733)) (lf 8486403079600620503068)) (node (node (lf 11476983971) (lf 137999044902938) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 7969786150348663422988) (lf 7449731147) (lf 7449731147)) (lf 1693419988264583256) (lf 109963645616186)) (node (node (lf 103915460010125) (lf 138000521297968) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 7305604289999667413014) (lf 1794139) (lf 1794139)) (lf 3227943) (lf 109963377180726)))) (node (node (node (node (lf 1597587) (lf 7822320309438543102010) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 1130534361507938372) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956382669815962) (lf 6494019608349008805910) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375425)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (node (lf 12685107357) (lf 792708304429383688) (lf 12685107357) (lf 12685107357)) (node (lf 130307497435301) (lf 8191327236412815376420) (lf 130307497435301) (lf 130307497435301)) (lf 3219847)) (node (node (lf 18143888187405) (lf 134699570495500) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 8191327221019652587528) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 999910180299456586) (lf 974947) (lf 974947)) (lf 100067101294636)) (node (node (lf 100617059360931) (lf 1130496975964553252) (lf 100617059360931) (lf 100617059360931)) (node (lf 1728595) (lf 7969687075554907602964) (lf 1728595) (lf 1728595)) (lf 1126034063100707004) (lf 136352864600136))) (node (node (node (lf 13221798021) (lf 9371954898024021098554) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 1130534363252768862) (lf 12550856883) (lf 12550856883)) (node (lf 15101304989) (lf 972862187813208090) (lf 15101304989) (lf 15101304989)) (lf 3391829)) (node (node (lf 85771907383428) (lf 9372063005305799114848) (lf 85771907383428) (lf 85771907383428)) (node (lf 175926223028256) (lf 8781388844198808289288) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941351) (lf 101166210678822) (lf 135805726941351) (lf 135805726941351)) (lf 100066027552796)) (node (node (lf 2214846487) (lf 134700107366420) (lf 2214846487) (lf 2214846487)) (node (lf 14564270279) (lf 7453151215494289850380) (lf 14564270279) (lf 14564270279)) (node (lf 2056371) (lf 972885278631592004) (lf 2056371) (lf 2056371)) (lf 8043618180232095678508)) (node (node (lf 7046733833) (lf 134702523793446) (lf 7046733833) (lf 7046733833)) (node (lf 121510599237781) (lf 7305658332095684329492) (lf 121510599237781) (lf 121510599237781)) (lf 3350935) (lf 125358956118106))) (node (node (node (lf 774704907479523460) (lf 9371954901322555981888) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107859607) (lf 6124985639985762959368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621479630) (lf 93465468026912) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3490145)) (node (node (lf 5972959255) (lf 1130493675550572552) (lf 5972959255) (lf 5972959255)) (node (lf 14161600707) (lf 765686710423339016) (lf 14161600707) (lf 14161600707)) (node (lf 8121032805) (lf 8781650069469870669862) (lf 8121032805) (lf 8121032805)) (lf 7084387479601361141788)) (node (node (lf 4362346513) (lf 1130534358420930582) (lf 4362346513) (lf 4362346513)) (node (lf 14631420107) (lf 891789696731185164) (lf 14631420107) (lf 14631420107)) (lf 8523800631) (lf 8486484153190006341676)) (node (node (lf 26941055131685) (lf 1130512369530224682) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120967257) (lf 81370840285204) (lf 8120967257) (lf 8120967257)) (lf 3277079) (lf 8264979114614571089974))) (node (node (node (lf 2214731789) (lf 9150620998433449492552) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 828744803935240200) (lf 16644571321) (lf 16644571321)) (node (lf 6913040483) (lf 6494001601647080685604) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 102814874558611) (lf 1103463281961631756) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026937276696404162) (lf 891787497708175368) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523735143) (lf 891809490222497840) (lf 8523735143) (lf 8523735143)) (lf 8412670146501176623132)) (node (node (lf 15235113123) (lf 137999849668640) (lf 15235113123) (lf 15235113123)) (node (lf 1695947) (lf 101164465848332) (lf 1695947) (lf 1695947)) (lf 136905708437688) (lf 136351925076026)) (node (node (lf 8707655931444491223180) (lf 138002266783818) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232909905995) (lf 101165136347158) (lf 52232909905995) (lf 52232909905995)) (lf 3195179) (lf 8486484158687564480566)))) (node (node (node (node (lf 1409359877) (lf 8265096210403906191418) (lf 1409359877) (lf 1409359877)) (node (lf 1071953480082866342) (lf 138001997692998) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 761947) (lf 972878684648833046) (lf 761947) (lf 761947)) (lf 3522881)) (node (node (lf 14161191059) (lf 139653010145376) (lf 14161191059) (lf 14161191059)) (node (lf 864795044787617948) (lf 909801896485847048) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074083391570215076) (lf 828759099599880230) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441021)) (node (node (lf 103914386186389) (lf 1130485979774369812) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745223) (lf 1071931485487693832) (lf 57730333745223) (lf 57730333745223)) (node (lf 13651122103079349665842) (lf 1071975470918910040) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 116559775957036)) (node (node (lf 126455515504802) (lf 1103489671851704356) (lf 126455515504802) (lf 126455515504802)) (node (lf 14295916691) (lf 792714901499150356) (lf 14295916691) (lf 14295916691)) (lf 69826438225983) (lf 123159530176596))) (node (node (node (lf 4899086345) (lf 9372062984415078187066) (lf 4899086345) (lf 4899086345)) (node (lf 12550824083) (lf 5682227753418909384712) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 972878684917268506) (lf 69825498701915) (lf 69825498701915)) (lf 3539285)) (node (node (lf 116558702747780) (lf 138000118751274) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953551032) (lf 7231871349203642138632) (lf 12953551032) (lf 12953551032)) (node (lf 1108016365720846502) (lf 999890383050096678) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1277980)) (node (node (lf 4228112411) (lf 1103472078725873686) (lf 4228112411) (lf 4228112411)) (node (lf 119310502109321) (lf 8781316788803793485836) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224480056518695862450) (lf 972886378143219782) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7379562415175108132908)) (node (node (lf 1400875) (lf 1103490771497566246) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 7305676346494193844244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195149) (lf 126458870415456))) (node (node (node (lf 94568470126724) (lf 9372062987713613070400) (lf 94568470126724) (lf 94568470126724)) (node (lf 135801968320663) (lf 666607515802435592) (lf 135801968320663) (lf 135801968320663)) (node (lf 1144037465621381278) (lf 118759604551712) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424613)) (node (node (lf 5972860937) (lf 134702523547656) (lf 5972860937) (lf 5972860937)) (node (lf 8338874188302428700867) (lf 7305703361494888349704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449894987) (lf 972878685991010346) (lf 7449894987) (lf 7449894987)) (lf 8043645193033766928412)) (node (node (lf 1335331) (lf 1130496975293464602) (lf 1335331) (lf 1335331)) (node (lf 6241738765) (lf 6125057699778824273932) (lf 6241738765) (lf 6241738765)) (lf 16712130743) (lf 109963377180726)) (node (node (lf 97318390292645) (lf 134701583761450) (lf 97318390292645) (lf 97318390292645)) (node (lf 136903762026697) (lf 891794097059708948) (lf 136903762026697) (lf 136903762026697)) (lf 3277083) (lf 9371783759039157452854))) (node (node (node (lf 3288604689) (lf 125358553464916) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 7969669054559328321544) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 747687705076613156) (lf 15369789635) (lf 15369789635)) (lf 3391859)) (node (node (lf 120407194820755) (lf 134699569905676) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276495052932) (lf 7453367386077380771848) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718439) (lf 111063023042622) (lf 17114718439) (lf 17114718439)) (lf 125354795368476)) (node (node (lf 10773348923200854310916) (lf 134703328296992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893198023) (lf 5682272796012252938260) (lf 13893198023) (lf 13893198023)) (lf 2056411) (lf 119859653066816)) (node (node (lf 1433647) (lf 16845832296) (lf 1433647) (lf 1433647)) (node (lf 12765570287955625001034) (lf 6125057705276382412822) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178801) (lf 8486529194683838267446))))) (node (node (node (node (node (lf 286739) (lf 105565599039546) (lf 286739) (lf 286739)) (node (lf 4228243499) (lf 16845176894) (lf 4228243499) (lf 4228243499)) (node (lf 121510733373595) (lf 7969732112650693017622) (lf 121510733373595) (lf 121510733373595)) (lf 3359035)) (node (node (lf 1187977) (lf 8412724220483030745172) (lf 1187977) (lf 1187977)) (node (lf 1126003273486450858) (lf 693629113566707720) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876069) (lf 792723701350400036) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 981886983952629915) (lf 1130494775330652172) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468229558850871362) (lf 7453376393276635529224) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1144045712428351662) (lf 972885284000301124) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 9150566931048665137180)) (node (node (lf 1026915284114751620) (lf 138003608223776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 7969669061156398088212) (lf 16040845519) (lf 16040845519)) (lf 2056381) (lf 139650862661696))) (node (node (node (lf 11074084997) (lf 139650460008506) (lf 11074084997) (lf 11074084997)) (node (lf 12953460911) (lf 1130525565817438282) (lf 12953460911) (lf 12953460911)) (node (lf 761941) (lf 8191246163922941165590) (lf 761941) (lf 761941)) (lf 3293511)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705583) (lf 6272631650169745866760) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 792724800862027814) (lf 57731273252903) (lf 57731273252903)) (lf 3383707)) (node (node (lf 990878240020267148) (lf 1130496974890811412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259970569) (lf 6124985642184786214924) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 108858631045182) (lf 2007219) (lf 2007219)) (lf 126455380754476)) (node (node (lf 2617548809) (lf 1130525563267301412) (lf 2617548809) (lf 2617548809)) (node (lf 102762974726248130400632900) (lf 81370840039444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555360443678942) (lf 1785946))) (node (node (node (lf 13422895236) (lf 123158187999296) (lf 13422895236) (lf 13422895236)) (node (lf 34638307581975) (lf 6493884492663606050824) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 101166075904032) (lf 123710025195727) (lf 123710025195727)) (lf 3490139)) (node (node (lf 12215050386) (lf 1130480481410842632) (lf 12215050386) (lf 12215050386)) (node (lf 4765294659) (lf 8781397851398063046664) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 8191246172719034187814) (lf 66527500755045) (lf 66527500755045)) (lf 136349911810076)) (node (node (lf 10671579287) (lf 137998776123414) (lf 10671579287) (lf 10671579287)) (node (lf 647243) (lf 6125012663782550487052) (lf 647243) (lf 647243)) (node (lf 2007269) (lf 1071967769371410506) (lf 2007269) (lf 2007269)) (lf 8486403088396713525292)) (node (node (lf 102815948431523) (lf 134701315325990) (lf 102815948431523) (lf 102815948431523)) (node (lf 53332287332425) (lf 101165002375188) (lf 53332287332425) (lf 53332287332425)) (lf 3211535) (lf 139653278580836))) (node (node (node (lf 1695889) (lf 119860189937736) (lf 1695889) (lf 1695889)) (node (lf 1107986125593821334) (lf 8191020976244990836744) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12986944728738600517664) (lf 107759119400992) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457383)) (node (node (lf 50031738724379) (lf 1130514566271811592) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853827) (lf 101164197068808) (lf 117111478853827) (lf 117111478853827)) (node (lf 199018987405354) (lf 972870984980430890) (lf 199018987405354) (lf 199018987405354)) (lf 109961632350236)) (node (node (lf 11476967587) (lf 1130514567479771162) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 747674510937079820) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 125356540198966)) (node (node (lf 97318390243469) (lf 1130514568956166192) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354006204616) (lf 972858890352525332) (lf 136354006204616) (lf 136354006204616)) (lf 3244321) (lf 8486367065097252634678)))) (node (node (node (node (lf 1335429) (lf 8486367067296275890234) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 1103500669115629636) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675162) (lf 7305658333195195957270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277119)) (node (node (lf 1812111379) (lf 9372062998708729348180) (lf 1812111379) (lf 1812111379)) (node (lf 1126002723126591642) (lf 693629116385280008) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13134604253569890156580) (lf 101166076461092) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506553)) (node (node (lf 18143888236565) (lf 1130512367516958732) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457260597442) (lf 8781541966586139164680) (lf 126457260597442) (lf 126457260597442)) (node (lf 1941681) (lf 108864000032838) (lf 1941681) (lf 1941681)) (lf 9150593952646429409308)) (node (node (lf 1368103) (lf 1103473179177041956) (lf 1368103) (lf 1368103)) (node (lf 1646737) (lf 6125012668180596998164) (lf 1646737) (lf 1646737)) (lf 1941725) (lf 123158724870216))) (node (node (node (lf 13221601413) (lf 9371927876426256826426) (lf 13221601413) (lf 13221601413)) (node (lf 864788446912544912) (lf 134704670769240) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853205) (lf 747682203089240090) (lf 14832853205) (lf 14832853205)) (lf 3457357)) (node (node (lf 10182981046450943836164) (lf 9371981937213971415130) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 7305649318299359805448) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 909828290939273254) (lf 131407143526567) (lf 131407143526567)) (lf 94568469331996)) (node (node (lf 990895282651824268) (lf 1130512368053829652) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13490512069) (lf 666609714825691148) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 7969885260326791331908) (lf 2023603) (lf 2023603)) (lf 9371765739143089799212)) (node (node (lf 7046750217) (lf 1130534359360454692) (lf 7046750217) (lf 7046750217)) (node (lf 119311307530389) (lf 738671709728833556) (lf 119311307530389) (lf 119311307530389)) (lf 3195139) (lf 2031736))) (node (node (node (lf 3020136461) (lf 9150566950839874437184) (lf 3020136461) (lf 3020136461)) (node (lf 11437512784544503578646) (lf 5682263782215928414216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862815) (lf 101166210138144) (lf 140202833862815) (lf 140202833862815)) (lf 3375457)) (node (node (lf 1543675913) (lf 74774642688008) (lf 1543675913) (lf 1543675913)) (node (lf 14161584323) (lf 7305676339897124077576) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 972868785957175334) (lf 8121032807) (lf 8121032807)) (lf 8043600157037493141532)) (node (node (lf 4362346525) (lf 1130525562327777302) (lf 4362346525) (lf 4362346525)) (node (lf 6107553867) (lf 738667307118886924) (lf 6107553867) (lf 6107553867)) (lf 8121147495) (lf 119858310889516)) (node (node (lf 102266125508770) (lf 1130500274902138922) (lf 102266125508770) (lf 102266125508770)) (node (lf 5973385289) (lf 1071957876316946452) (lf 5973385289) (lf 5973385289)) (lf 3326223) (lf 7084387493895012302902))) (node (node (node (lf 113261375897744) (lf 9150566955237920948296) (lf 113261375897744) (lf 113261375897744)) (node (lf 136352328261814) (lf 6051207670890045292552) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305049) (lf 118754235842592) (lf 15101305049) (lf 15101305049)) (lf 3391851)) (node (node (lf 10404369013426501148690) (lf 134699302060040) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 117111478853765) (lf 999900281473581064) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941677) (lf 972878686393663536) (lf 1941677) (lf 1941677)) (lf 9150485866255372320796)) (node (node (lf 12013854883) (lf 1130534358689366042) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 792710507210866700) (lf 6375989319) (lf 6375989319)) (lf 1693419988130267224) (lf 116560715481146)) (node (node (lf 130303739076749) (lf 1130534360165761072) (lf 130303739076749) (lf 130303739076749)) (node (lf 52233044189259) (lf 7969687076654419230742) (lf 52233044189259) (lf 52233044189259)) (lf 3260711) (lf 8486457137089800208438)))) (node (node (node (node (lf 1597603) (lf 8265042167208377647162) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 1130514570432561222) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 7305703369191469744150) (lf 1810525) (lf 1810525)) (lf 3408193)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 101164196823048) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820260036) (lf 972867686445547556) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375485)) (node (node (lf 51129505521677) (lf 137998105378828) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933166964805) (lf 972852293282758664) (lf 48933166964805) (lf 48933166964805)) (node (lf 974931) (lf 111063023288394) (lf 974931) (lf 974931)) (lf 102266124582956)) (node (node (lf 127005875298467) (lf 1130500274499485732) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 693635713455046676) (lf 6107603027) (lf 6107603027)) (lf 2089087) (lf 139651399532616))) (node (node (node (lf 7231862348606289805445) (lf 8486529196882861523002) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388643) (lf 134706147213416) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 84669374922778) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 954848892909928580) (lf 9371981942711529554020) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926222913568) (lf 6494001586253917896712) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 1071957877524906022) (lf 131407143297191) (lf 131407143297191)) (lf 102265050841116)) (node (node (lf 4228128799) (lf 137998642249748) (lf 4228128799) (lf 4228128799)) (node (lf 13490512009) (lf 7969660049559096819724) (lf 13490512009) (lf 13490512009)) (node (lf 1859795) (lf 1071964470836527172) (lf 1859795) (lf 1859795)) (lf 8264979109117012951084)) (node (node (lf 7046832137) (lf 138001058676774) (lf 7046832137) (lf 7046832137)) (node (lf 119311307415701) (lf 7453232284685629177876) (lf 119311307415701) (lf 119311307415701)) (lf 3449251) (lf 136354072559706))) (node (node (node (lf 85771571798148) (lf 8486529200181396406336) (lf 85771571798148) (lf 85771571798148)) (node (lf 135802102669479) (lf 6272559592575707807752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008928926708908190) (lf 96764002959392) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795)) (node (node (lf 5972877321) (lf 1130494775062216712) (lf 5972877321) (lf 5972877321)) (node (lf 15235342531) (lf 828759097586614280) (lf 15235342531) (lf 15235342531)) (node (lf 7047258185) (lf 1071947978162110502) (lf 7047258185) (lf 7047258185)) (lf 8043618171436002656284)) (node (node (lf 6509830161) (lf 137999044313114) (lf 6509830161) (lf 6509830161)) (node (lf 14631395522) (lf 909804095509102604) (lf 14631395522) (lf 14631395522)) (lf 7986798647) (lf 9150566939844758159404)) (node (node (lf 26941055131661) (lf 1130514568553513002) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901705) (lf 7453376399873705295892) (lf 8120901705) (lf 8120901705)) (lf 3293463) (lf 8412553067204515938358))) (node (node (node (lf 3288473613) (lf 9371981927318366765128) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 675614715057192968) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 828753601907441700) (lf 827491) (lf 827491)) (lf 3309935)) (node (node (lf 120407060603027) (lf 1130484879725854732) (lf 120407060603027) (lf 120407060603027)) (node (lf 954873085387358340) (lf 999873890375680008) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8523735119) (lf 972874283515314224) (lf 8523735119) (lf 8523735119)) (lf 9150539909450900865052)) (node (node (lf 8338730055520019054755) (lf 138000118136864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695943) (lf 891789699013197836) (lf 1695943) (lf 1695943)) (lf 1121531563521802424) (lf 109964048269376)) (node (node (lf 8707709976289488486540) (lf 134704671424600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909905947) (lf 891795194289324054) (lf 52232909905947) (lf 52232909905947)) (lf 3244331) (lf 9371927874227233570870)))) (node (node (node (node (lf 1409392645) (lf 8486457139288823463994) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 1103512763877933126) (lf 1450033) (lf 1450033)) (node (lf 6241869853) (lf 999900282413105174) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 972852292208558088) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820014244) (lf 792724798043455526) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473789)) (node (node (lf 121506572230797) (lf 1130488178797658132) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964745) (lf 5534689831825006821388) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 122058139566174) (lf 2023669) (lf 2023669)) (lf 1409068)) (node (node (lf 126456052375714) (lf 1130512369127571492) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698569923) (lf 101165002129428) (lf 14698569923) (lf 14698569923)) (lf 1720444884563640414) (lf 125358553464916))) (node (node (node (lf 598025) (lf 109964048269376) (lf 598025) (lf 598025)) (node (lf 837769598262853778) (lf 630578716770140168) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12913153249393756454942) (lf 101165405372442) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359067)) (node (node (lf 1237015) (lf 138000521404464) (lf 1237015) (lf 1237015)) (node (lf 12953551024) (lf 7305658325498614562824) (lf 12953551024) (lf 12953551024)) (node (lf 1071983720075411622) (lf 91266444935206) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 119857237147676)) (node (node (lf 6375596059) (lf 1130493676490096662) (lf 6375596059) (lf 6375596059)) (node (lf 14564270217) (lf 6051207673089068548108) (lf 14564270217) (lf 14564270217)) (node (lf 991349) (lf 999907975907491910) (lf 991349) (lf 991349)) (lf 8043645201829859950636)) (node (node (lf 32438747504683) (lf 1130512369261789222) (lf 32438747504683) (lf 32438747504683)) (node (lf 9002984002601856041108) (lf 7969759133148945661972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301) (lf 136354475212896))) (node (node (node (lf 253969) (lf 116561655005256) (lf 253969) (lf 253969)) (node (lf 828762948696850582) (lf 7231790284410349322248) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1144036915530023070) (lf 122058139484192) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3457381)) (node (node (lf 5972959241) (lf 138001058430984) (lf 5972959241) (lf 5972959241)) (node (lf 1613893) (lf 7969786148149640167432) (lf 1613893) (lf 1613893)) (node (lf 7449894955) (lf 101166479114282) (lf 7449894955) (lf 7449894955)) (lf 8486367050803601473564)) (node (node (lf 2617548835) (lf 1130500273828397082) (lf 2617548835) (lf 2617548835)) (node (lf 182525104832580) (lf 7969732107153134878732) (lf 182525104832580) (lf 182525104832580)) (lf 17114783975) (lf 116560447045686)) (node (node (lf 97318390292621) (lf 138000118644778) (lf 97318390292621) (lf 97318390292621)) (node (lf 136904298930377) (lf 7969903248337021779988) (lf 136904298930377) (lf 136904298930377)) (lf 3293467) (lf 7822284278442500816950))) (node (node (node (lf 9731940489) (lf 136353669906516) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629418) (lf 8191029983444245594120) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 8781397866791225835556) (lf 15369789603) (lf 15369789603)) (lf 3424627)) (node (node (lf 120409073901723) (lf 137998104789004) (lf 120409073901723) (lf 120409073901723)) (node (lf 1026937276696404100) (lf 7969876220142187741192) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911055) (lf 118759604551742) (lf 16040911055) (lf 16040911055)) (lf 136349911810076)) (node (node (lf 125905692565667) (lf 138001997414432) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 675621310113693716) (lf 14966972619) (lf 14966972619)) (lf 2056379) (lf 123158187999296)) (node (node (lf 3288719403) (lf 138001863180350) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287955624935450) (lf 6272631657866327261206) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244337) (lf 9371972910223507357750))))) (node (node (node (node (node (lf 548899) (lf 8043645209526441345082) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 138004682096702) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066907) (lf 738672809240461334) (lf 122610245066907) (lf 122610245066907)) (lf 3391803)) (node (node (lf 1450129) (lf 8486511196778003169364) (lf 1450129) (lf 1450129)) (node (lf 1126003273486450842) (lf 7453178234893030866952) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731139018789) (lf 8781442902787499622436) (lf 57731139018789) (lf 57731139018789)) (lf 3424633)) (node (node (lf 981886983818403986) (lf 1130496974353940492) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 127007083520195) (lf 7969885227341442498568) (lf 127007083520195) (lf 127007083520195)) (node (lf 1958125) (lf 999906881764573252) (lf 1958125) (lf 1958125)) (lf 9371927859933582409756)) (node (node (lf 125355399856260) (lf 16442523680) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695945) (lf 8191029990041315360788) (lf 1695945) (lf 1695945)) (lf 2007277) (lf 116561655005256))) (node (node (node (lf 13221568645) (lf 8265123232001670463546) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 134703731245130) (lf 12953460909) (lf 12953460909)) (node (lf 6241820701) (lf 972859989864153110) (lf 6241820701) (lf 6241820701)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 139654620758136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96111964126363120197550110) (lf 6493992579054663139336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 101166210334758) (lf 61029808136231) (lf 61029808136231)) (lf 3408255)) (node (node (lf 990895282651873428) (lf 1130500273425743892) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333745161) (lf 6272559594774731063308) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056439) (lf 118754235842622) (lf 2056439) (lf 2056439)) (lf 136350985551916)) (node (node (lf 7046750245) (lf 134701181108260) (lf 7046750245) (lf 7046750245)) (node (lf 102762974726248130400518164) (lf 6125057704176870785044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204511772910) (lf 1835104))) (node (node (node (lf 13422952585) (lf 125357211287616) (lf 13422952585) (lf 13422952585)) (node (lf 65425170161703) (lf 7453115184498247565320) (lf 65425170161703) (lf 65425170161703)) (node (lf 140202833862875) (lf 882795691481792544) (lf 140202833862875) (lf 140202833862875)) (lf 3162463)) (node (node (lf 12215107735) (lf 1130484879457419272) (lf 12215107735) (lf 12215107735)) (node (lf 5033746499) (lf 6494019600652427411464) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 891803992664358950) (lf 57731273498697) (lf 57731273498697)) (lf 139648446742556)) (node (node (lf 14966579355) (lf 1130512368188047382) (lf 14966579355) (lf 14966579355)) (node (lf 6107521091) (lf 828747003226963980) (lf 6107521091) (lf 6107521091)) (node (lf 2007253) (lf 999917871512141912) (lf 2007253) (lf 2007253)) (lf 9150485875051465343020)) (node (node (lf 837765199746654370) (lf 137999850209318) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 66526963769429) (lf 972878684514615316) (lf 66526963769429) (lf 66526963769429)) (lf 3244303) (lf 136354877866086))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 666607518621007880) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401323098144) (lf 909835981346619424) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3178857)) (node (node (lf 10404224882845128286226) (lf 1103500665089097736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 125907571876035) (lf 891813890416492552) (lf 125907571876035) (lf 125907571876035)) (node (lf 199018987208746) (lf 999892582744703018) (lf 199018987208746) (lf 199018987208746)) (lf 8043681221830785957916)) (node (node (lf 12013838499) (lf 1130525562596212762) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 7969759128750899150860) (lf 5302214727) (lf 5302214727)) (lf 13872496543863466164312) (lf 136351656640566)) (node (node (lf 103915728511117) (lf 1103500667773452336) (lf 103915728511117) (lf 103915728511117)) (node (lf 136354476007624) (lf 999880488116797460) (lf 136354476007624) (lf 136354476007624)) (lf 3277089) (lf 9150449851752004452406)))) (node (node (node (node (lf 1597573) (lf 9150449853951027707962) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 1130525565414785092) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029609626) (lf 747680008495218710) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309887)) (node (node (lf 1812127763) (lf 125358956118106) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 738665108095631368) (lf 12953559227) (lf 12953559227)) (node (lf 13134604255219358924836) (lf 882795693897973796) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3539321)) (node (node (lf 18143888236557) (lf 1130514566540247052) (lf 18143888236557) (lf 18143888236557)) (node (lf 126457663258823) (lf 8191264170624869285896) (lf 126457663258823) (lf 126457663258823)) (node (lf 15973843120) (lf 1071965575314260038) (lf 15973843120) (lf 15973843120)) (lf 9371954881531346681884)) (node (node (lf 6912663591) (lf 1130494776941264932) (lf 6912663591) (lf 6912663591)) (node (lf 1843345) (lf 828747003763834900) (lf 1843345) (lf 1843345)) (lf 1941693) (lf 125357748158536))) (node (node (node (lf 11074183301) (lf 8412724206189379584058) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 134705073422430) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 101165404782618) (lf 14832853149) (lf 14832853149)) (lf 3490125)) (node (node (lf 117108525670547) (lf 9371972933313251541088) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356162593) (lf 7969732104954111623176) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 972878685722574886) (lf 127008828350631) (lf 127008828350631)) (lf 94568469331996)) (node (node (lf 1302559) (lf 1130514567077117972) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 7231790286609372577804) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056419) (lf 891820485338775620) (lf 2056419) (lf 2056419)) (lf 7084387488397454164012)) (node (node (lf 3288637449) (lf 1130496976098770982) (lf 3288637449) (lf 3288637449)) (node (lf 117112149942421) (lf 6494001592850987663380) (lf 117112149942421) (lf 117112149942421)) (lf 3227907) (lf 2080894))) (node (node (node (lf 9887652997286160605188) (lf 9371927879724791709760) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101717107957927) (lf 666607513789169672) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612367) (lf 999890383049900064) (lf 140202699612367) (lf 140202699612367)) (lf 3408225)) (node (node (lf 5972877333) (lf 137997836353544) (lf 5972877333) (lf 5972877333)) (node (lf 15235326147) (lf 7453250292487068925960) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 8781623047872106397734) (lf 7047274569) (lf 7047274569)) (lf 8486322014807327686684)) (node (node (lf 6509830173) (lf 134700241584150) (lf 6509830173) (lf 6509830173)) (node (lf 119860593516738) (lf 747674506507845644) (lf 119860593516738) (lf 119860593516738)) (lf 8121147447) (lf 123156845821996)) (node (node (lf 102266259726498) (lf 138000118300714) (lf 102266259726498) (lf 102266259726498)) (node (lf 8120901717) (lf 891794094777942036) (lf 8120901717) (lf 8120901717)) (lf 3227925) (lf 7822257256844736544822))) (node (node (node (lf 1187857) (lf 9371954905720602493000) (lf 1187857) (lf 1187857)) (node (lf 16644513974) (lf 6124994647185017716744) (lf 16644513974) (lf 16644513974)) (node (lf 123709958095064) (lf 122052770775072) (lf 123709958095064) (lf 123709958095064)) (lf 3441003)) (node (node (lf 102815008792731) (lf 137997836943368) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907571875973) (lf 101164197412872) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 101166881767472) (lf 15906676909) (lf 15906676909)) (lf 8043735265026314502172)) (node (node (lf 15235080355) (lf 134701180551200) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 972878683977744396) (lf 7449731143) (lf 7449731143)) (lf 136905775325369) (lf 1523770)) (node (node (lf 6936768500368374268044) (lf 12348989502) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52233044189211) (lf 738672804677025814) (lf 52233044189211) (lf 52233044189211)) (lf 3309863) (lf 126456051843126)))) (node (node (node (node (lf 106663500726404) (lf 8486403096093294919738) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040452267) (lf 1130525565549002822) (lf 16040452267) (lf 16040452267)) (node (lf 6510321755) (lf 7969786155846221561878) (lf 6510321755) (lf 6510321755)) (lf 3440961)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 882780298318970888) (lf 12953559197) (lf 12953559197)) (node (lf 1099008066820260004) (lf 1071946878650482724) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391869)) (node (node (lf 10478164980977407000588) (lf 1130534357749841932) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 999873891047030792) (lf 57729259987013) (lf 57729259987013)) (node (lf 811091) (lf 999917876880851032) (lf 811091) (lf 811091)) (lf 105564659515436)) (node (node (lf 127005875364007) (lf 134702523777060) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 738671705165398036) (lf 14698586323) (lf 14698586323)) (lf 69826975227967) (lf 1736788))) (node (node (node (lf 1122313) (lf 9371972912422530613306) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 138004682096744) (lf 12282388627) (lf 12282388627)) (node (lf 1008927827197329564) (lf 828753601236353050) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3473749)) (node (node (lf 116558702747794) (lf 9372063008604333998182) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115557171377) (lf 828753600028393480) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805189808295) (lf 891803990382592038) (lf 135805189808295) (lf 135805189808295)) (lf 109961632350236)) (node (node (lf 6375612447) (lf 1130534358286712852) (lf 6375612447) (lf 6375612447)) (node (lf 14564270277) (lf 8191020978444014092300) (lf 14564270277) (lf 14564270277)) (node (lf 1859763) (lf 909835983359918150) (lf 1859763) (lf 1859763)) (lf 8412553061706957799468)) (node (node (lf 1333122666856742920) (lf 137999849865254) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 121510330671253) (lf 747678908983590932) (lf 121510330671253) (lf 121510330671253)) (lf 3383707) (lf 139652607492186))) (node (node (node (lf 94567664820356) (lf 9371972915721065496640) (lf 94567664820356) (lf 94567664820356)) (node (lf 135802102669463) (lf 6493920521460625080328) (lf 135802102669463) (lf 135802102669463)) (node (lf 1144037465621479582) (lf 108863999754272) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375461)) (node (node (lf 2214764553) (lf 1130496974085505032) (lf 2214764553) (lf 2214764553)) (node (lf 14161633475) (lf 792708305369038856) (lf 14161633475) (lf 14161633475)) (node (lf 8121032777) (lf 7969786166841337839658) (lf 8121032777) (lf 8121032777)) (lf 7379562406379015110684)) (node (node (lf 6510092321) (lf 1130493676758532122) (lf 6510092321) (lf 6510092321)) (node (lf 119860593516738) (lf 972854491231813644) (lf 119860593516738) (lf 119860593516738)) (lf 17114800375) (lf 8412724198492798189612)) (node (node (lf 24741897609229) (lf 1130522265135022122) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709622493385) (lf 7969885233938512265236) (lf 123709622493385) (lf 123709622493385)) (lf 3522841) (lf 8486340043499488362550))) (node (node (node (lf 2214731785) (lf 9372062992111659581512) (lf 2214731785) (lf 2214731785)) (node (lf 34638576115755) (lf 7305586267904576503816) (lf 34638576115755) (lf 34638576115755)) (node (lf 843875) (lf 7453232293481722200100) (lf 843875) (lf 843875)) (lf 3482023)) (node (node (lf 120409073885339) (lf 1130485979237498892) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026930679425286276) (lf 74773770518536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735087) (lf 1071953475720249392) (lf 8523735087) (lf 8523735087)) (lf 119857237147676)) (node (node (lf 1351717) (lf 138000520839200) (lf 1351717) (lf 1351717)) (node (lf 1827023) (lf 909804097522712588) (lf 1827023) (lf 1827023)) (lf 136905573990584) (lf 116561118134336)) (node (node (lf 8707709974640019669132) (lf 138003608961118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909840411) (lf 972859988789952534) (lf 52232909840411) (lf 52232909840411)) (lf 3260715) (lf 8412724203990356328502)))) (node (node (node (node (lf 2483134469) (lf 119859250413626) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 1130534361642156102) (lf 4362477613) (lf 4362477613)) (node (lf 6510321749) (lf 101165136936982) (lf 6510321749) (lf 6510321749)) (lf 3162439)) (node (node (lf 12013723795) (lf 136354743648356) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 999873890375434248) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 7305703377987562766374) (lf 1892455) (lf 1892455)) (lf 3506557)) (node (node (lf 103914386137229) (lf 137998641659924) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 5682263784414951669772) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056437) (lf 130854232637544) (lf 2056437) (lf 2056437)) (lf 119858310889516)) (node (node (lf 126456052433063) (lf 1103492970386636836) (lf 126456052433063) (lf 126456052433063)) (node (lf 14698569875) (lf 891794094777696276) (lf 14698569875) (lf 14698569875)) (lf 1720444884563640382) (lf 126458065109076))) (node (node (node (lf 9664798852) (lf 8265042170506912530496) (lf 9664798852) (lf 9664798852)) (node (lf 1499191) (lf 6051162634893771505672) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 972862188887408666) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391835)) (node (node (lf 1252030385236402194) (lf 138002266234954) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12953518256) (lf 7969741112153366380552) (lf 12953518256) (lf 12953518256)) (node (lf 1108012517094375590) (lf 7305793449980110340134) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 123155772080156)) (node (node (lf 4228112407) (lf 1130494776001740822) (lf 4228112407) (lf 4228112407)) (node (lf 972888033719779464) (lf 6272568601973985820684) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 958565) (lf 8781650087062056714310) (lf 958565) (lf 958565)) (lf 8486367059599694495788)) (node (node (lf 3959791659) (lf 1103492970520854566) (lf 3959791659) (lf 3959791659)) (node (lf 9003002017000365523092) (lf 765693307493105684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685) (lf 139653010145376))) (node (node (node (lf 1216014783430770704) (lf 8265096218100487585864) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1107986675685277862) (lf 7305577260705321746440) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843297) (lf 12348882976) (lf 1843297) (lf 1843297)) (lf 3506533)) (node (node (lf 1261056276323008520) (lf 137997836599304) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 5704851525) (lf 8191147077034557440008) (lf 5704851525) (lf 5704851525)) (node (lf 7449698347) (lf 1071950177185021994) (lf 7449698347) (lf 7449698347)) (lf 9150449837458353291292)) (node (node (lf 2885984291) (lf 137999044558874) (lf 2885984291) (lf 2885984291)) (node (lf 182525104832524) (lf 738667311682322444) (lf 182525104832524) (lf 182525104832524)) (lf 17114783927) (lf 1490998)) (node (node (lf 103915460059301) (lf 1130534359763107882) (lf 103915460059301) (lf 103915460059301)) (node (lf 1117015867454554312) (lf 8191264177221939052564) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3473693) (lf 8043645207327418089526))) (node (node (node (lf 11879456909) (lf 139652204838996) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629402) (lf 675614717875765256) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 7969759141945038684196) (lf 15504007363) (lf 15504007363)) (lf 3506547)) (node (node (lf 120409073868947) (lf 1103472078054785036) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 8191237149027105013768) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 122058139484222) (lf 16040911023) (lf 16040911023)) (lf 139648446742556)) (node (node (lf 125905692565637) (lf 134703730999328) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 6493929535256949604372) (lf 16040714443) (lf 16040714443)) (lf 25502318684) (lf 125357211287616)) (node (node (lf 3288719399) (lf 138001997414462) (lf 3288719399) (lf 3288719399)) (node (lf 12765561280206010400794) (lf 6493992586751244533782) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3309873) (lf 9371981917422762115126))))))
set_option maxRecDepth 524288 in
private def p27436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c097806900ce15ec29985270af215f40c682651c8e3aac49c8945129a01dc1048ea51d663a9c02f88f70b8617142e380190d221a4c34085b90b5a17ac0d2893d1d1625040b083490322041c24f810b0a0a013c4a981bf0b361f6a759c18b1d5606a44a14eb186e237523e8c57b0af215f43fa829f0fa13abe4c08d9712f93aae0d68eaa9d5b25d474589709d5703444c44e479c8e09140d68a049c8f062c72381a91d45391e0c58147129a3a944a28209127201dc09780690af615f402f85c30d2216e475388f7003239d448d8097020e042c02781d106a6391c4a4894109be39e2754c2ad03a208b21a4c18b00d215ec009808906ae00241a489489d4f062c49c811901ae246a752c57b06d20db44a48d97128d3a8e4f08245128517e632585f8932b15f44ca8def13993a8604a8e9e9d3b3a744b64e8b82ca3a2a74fc14901853a7613d89de9d370d5c4f24e9582763a5274cc16503e9189e10789ae8c2318443134e978afa07740e54e95854e039c307864b0bb93a4e0b281809d23171402f4deb84f6017c6f580e69d1f02240834e8d939a09ec4f04e8b8afa076c0e64e75819a39d24c1c2190a1d252e4c1894a9d1309ec0734e8784f60702742c27304c13a0e72f805e9cab14f472a4e7f89fa14bc2938e7e9d03087c15a4e618b0a160c2bd857d001600bc0158e609cff0dd425c4e7d8afa39b273dc50b131539e628589529cef1a9c303c6990c0d39d606b89389ce7008c6cc4e7186ea0b2418445c18bf2192c2e04e6f80fe0794116405380fe079402946178d0e185a736c16b042a073a735c45f08a539a610881989ccf15a4732c57f0d0a1a6434b4e6380160084730c12d020d397e33985c89307260c49c80dd1191260e06a80d3119d252e4a5898301a223a272ec0611c05396e04a80c49cb3142c15e4e578422374272ac54b0ad118fe34c863e9ca713c428746878d121a1a728c5cb00bd393e4af818b128939361bb845c8c671a643194e4b839e273a724ca0106d6281a723c57d039a072c00880671b8d062e0a2818a823315ec2be80970232041a351c6a50d463702722c95b09be2592721c0251c7539066bd88ca9c7f0de40364dd7836a271a4aac0611bad24764aa891d11ea043447c491d8226043c48e4955923e255408888fc9c7b01ec47e4e3b810a00fa71cc0851c6f0cd40234e358af627546cb89d29c67058425381909c63250449280cd11ad38be03c80751189234e0d181a911a538b62bd88e51b2e238a2e8c05f0ba202fa302c6a50c0938ae25184a7143538a603d8079119d389e2c0850e9c4b27042538a148b771a4c2dd4d6b8af625644b284a71b2e258a33cc51b0afe35ac33c4e238102014e01580529c431a4c2f94041866a010270fc3811c1938760208e1b8b0a160c0108023025538661b98e0e9c2f0dac1b78a148b67189c02f85b30b9938562e3805e9c271a0431046258bde192c3124e1182b6073a707c57b06a50c1616383049c1b15ec2bc845c9c1700440e74e098af60dac1b78e0793ca365c4f14e059b2e285a701c023007d38061b9806c8ba3174434085c68bff23740da89fa8b63017c2e582210b6217fa6ffc4df129137f60b1802b030137ee27987249bf30c1c25c45db8ce6176a6fbc08100ad37d619682f69be71a4c2ec4df183f237be0b281ce9bdb0df422e461f8d22187a6f5c5d90d2617126f4c57d0af604126f3c061045917b603e803e8ba7174c33985ec9bcb16c42f74ddf87ee377a6f1c021007d3786353866d8d3219b26efc3531455062e2be857b1bb5060e0c1800d0315377619d80449bb702740844dd9821604340878937122e375e01480529bab15ec1b683691ba7287c6cb8a2a9ba3058c0cc4dcf85920c326e6c00f1b9700540c04dc9804e35ca2dbc5510b3e1a8c2db86958d2a15fa6e3c57d0af604226e2c4fb0b4d05be0b6816f0a7515c62a183db0ae1370e2a385929b83152c2d045b58d0e16d430b82b09b7f156c2a182670ae936f66c480169b7700ac0c24db98aa61682300c6a50c0136de23186330d32193a2b5c53d0ad519f633e851a8c6b1a2431a4db58af2155c2d346318c6218f6352863c9b67163c15e4db18a8615c26d7c57d050e0a2411c81c89b5b36a429d4dab845608940364da98022004c2414da7852e164a6d2c2150391368e294852107b215c26d0c4630ca31a1c34486509b3f151424a858d07713676005801305e9366e0b3816505153666041803e9b2f0dec16883569b2b02cc0088186851715f41454d9380c2019422a4d918af2363e14a85928c47188c6c6c6730ba5362e2bf865b0d121a6a6c4c16702d214ea6c3c37b061136161be83569b070cf40204d8181360e82323c6910c8d15de2a185769aff020c0214d7d88d2164a6bdc8e507ee23aa6bcc2cb069d35de1ba8457865a0b24185445388ae01a42294d7586ea0cd41854d73810a0ce4020434f86e60d3a6b8c375066a0c226b7c57f05621a5c34c86149adb106c1a583fb0afe18f46b5c6a50d2935a610b81ca9acf05ac0e344e78696139a6b2c53d0ad2122c6b1c6850cb31a6432c4d6188360d2c1ff4d5f8b3e35763418d5b8d4a1a8a6acc0a50205355e29a852b097e12e46aac2190331354e29e84d707a215b26a8c53d0a9e15aa6a7c3990736005a6a6c231053a09f26a5c16b042a06822b3c53d0acd) (ReplayFast.packedGroup 6 0x3b362bd89ff1406365c1fb8a009d8f38d41fb89d893d7273c1038a0693c725e406889a486930d242ff82471cfa273c5038ec9048e39f44f1812f069217fc50389cf040e017c03480670af60d5c4f582cb13f93b164a088f7127a255475dc15f1d890d261238e7d13c604bc2ff8e1700be1724339864906923a9c75d89df13aa25d47238ecd13b13aee2ff83491d4e091c73e89e3025e385c02f85c50d2617cc13d8ec70382074475d4ec78bfe091c17f806702b614bc29384b903353aee2ff83491d4e09ec1238e7d13c604bc70b805f0b9219cc30682ff04920184033852f0a4e12e40cf822d047e0ab41534ea980be1724339860d0b8e1a0431085c50d2617cc18c82c50606127c0cd819f02b608fc0e08ea9054d3ab6156822c904b15e42be88249d4f091c73e818d1d3739144b64e47848e39f47234e7b848e39f44ba818d12b616142c189070252043c38389d91c8f052406889408e0f15ec2bc859b07ee1c1a70bc2051d4d27ae2e386810c420b0c00a831912720c0a4f1c5ff06de0db45198149131603444a945ff8a16092612489e1048e092403480670af617fc70489ed123e278c1b3835313c917fe1238e7d0492273403480670af617fc4f18d9713ca247c4c4c4df13d9247e2bc8eba8bff091c73e8249139a0814097805f0b8e1a0431080690af627ac18f85ff06060b0c1638e9a8bff01a40338579093e128448f42498bfe06d44c442438492090c33c4dfd9b2e28922ffc5810bfe143a4fbce17143e0d9c51549a5940605244a245ff8bfe391c0e88e7b03a607544d249d18b86017a4d2c2471bfa05244d289d113ed37f606888f71bfa24f273dc2471cf339f473c4e47848e39f47238e79836a2772723c2471c3201a403385790a0a12d40c6812f03fa377c72382af12c625941b385b09c8f07f42c28e19025e15ec2be82bd1bbe0abc13d85b1100e0d34702c1b51451377e0da8a049baf0abc6eac27b0e5d17fe21c85fe93a3094c73c49a99d8608044e745ff848e063401b89a90bfe39e4129814a848f27441238dd71361091e2858246941f01e4285897693a3091c0d481ad0a1627aa4d6cd9713fd091e12389019202082c10689b69203272c1048a06848f3b1c73d80670afa091c4e5898b140e28cc48089df039e05940d289ac920306344b6812f1baa017c2e286930be6176403480610af609ec0b081c103a237646ef80ea848f3b1c73d857b048e270c480836b06de26567028a24920324044ec812f00d215ec02f85c70d02188426f8a251b2e0d5c50b82c30596129c7238a0e9203019c2be81cf02ca06944d242479d8e04bc2c2857b0af20dc448082bd048e3ab402f85c70d0218844e8899512e626dc4e089b10b363b3a4cac067035206944ca4ecf855e0fdc4274ead831a35aa123c901031a091c6b5c95903522572480c3711d8e063409780690af624044ac8ead12b6391402f84df1b2e0d5c2e38d6b12c60b0c165868112c218847234ead831a398674581a512ad2406123890112e60694756490186e23b1c097805f0b8e1a04310824713a2172433986490b861a442dc80670afa2404768859b1d9e0fdc4ea81cb1d2e0744730890e9da3019c2be89cf03963a5c0e88e6112153b3e09780690a5e149c21f84611d9e274c4eb833309760c3a767c18d00ce16142c1857b0af23a5c094814f0e0d24061b88ec7025e017c2e386810c42091c4e885c90ce61924297852705fe130c48089b713823b362cd83f7088524061b8812f00be170c34885b900ce15f42538ecb03963a5c74581d1034a39844804ecb8af615e44e789d50b360fdc45649d180d2019c2bd857d06820d5c00a82c30596073c4e889af1d9638d2123c3711d8e04bc02f85c90ce61834034857b06a6091a765c4a71c8d091e09782471d93137c50042478af615e42be859b04f620b415583f707ea0fbc26e89c1117e090612382410cf13b1e033807700f201c44c5897711fa3a5c70c89751d83137c4c04e7b9cf6052449f81ad12a13abe2bd836b06de3aba75bc1d1039519ee34c867b0a3539ee75b8ec11cf606b45184e7b817a00dc73d894a9d8b07440e04e7b8af615e473d4ec1817a063421c814a8fa315ec2bc857d0fa20a74150882c8fbf15ec2bc857d0fbe213c15188069d7f06a40d689ea9d6b089c15e4eab84f60a9a725c0670afa056c0b08e4a9cf711ac2294e75821a043c495890b00520152730c019021e013a714c9df1d1626b248fc50513d90d260348e0e831b06341a48eb700d2019c2bd85791d7e3ad473e83491d560d240c5812f0af615f47148e7501a225e4760891f040a006404b805f020e170c08586910b72013c0e881d71cc225c2714c03700ee38a473d89769d8708140fe89e09d8323f408c891e9cf701dc70c8e7b130139860b18e6103013afe1a4814701a2261275ec06900ce15e41b3836b142e28cc75dc4b50a093ae626f8a249d6f03444b94eb586d20dc41b68dd50a0a12d41a98a149d6703444bc4eab81a225d2753c20d13bd39ee26f8e7a9d4b264c0d989dc9cf3019c6e84a1b896a26740d98a1a935306bc0da89a89c8f0c641814939893e066a1a4c18b0692250c0da89508693062c0a3894d1d4a25140c6893f1cfa2504102893900ee04bc02f85cb0c9619d40338349127a058c0cd849f1cf2166c27c4349831606cc4a8418d828e)) (q (ReplayFast.packedGroup 6 0x3b3c7084ed3810e3b02767c13b01c6110a766c10f0e0d3b1e09d805f0b8a1a4c2f985d901c6383c043827b02c203ac0e0804d0216074402c891693d7240407180530af614bc29385790afa130c75e89eb094e20a4456827b1d77166c708cebb13b127ae2e286930be6176409d80e31c1e021c13d89eb01d526761bc89011c220dd44ce4e1181c615ec29785270af20bfc2618e111386272c2cd88bf1159384609d805f0b8e1a042f5806b01c615ec2bc857d1d8e129c41488ad04f60a8c2cd89d91c220642763c13b00be171434985d901c615ec2bc857d1466230c7078373031a09ec762c82d01d603b427085990852024c04886789d83083c0364ebd8af615e42be8a17143e166c416827b13a63aee107857d03963ace114806c8887166c221499d81c615ec2bc857d142e26f450f859b105a09ec4e98e8b034a2672757c9af09b62412756c9cb094a28da485c90b09b6273a74bc01306a9038e071857b0af2014c74b845c9d4f04c44bc4ea58af60d5a74bc37701c53a26108806c9cf714bc29385791cf5247e10c891e925b04ec4964e7b8426091a73ac57b1c8f0df41a94e0d80a63832714c0531c2f15ec2bc8e4c9c1f277c73e89cb034a38a2702cdff0692274a6ffc2ff06ce0d244ea4a0f840208244d84825842e20924e3c57b0af2014c4aac38508b924b60478243848a1742071ce190486038c03b898489b7083c74b40e3848628945018955048628cc0718e7d09b5038e4aa82431466038c26dc4df13b1038e12189c312aa28cc1b5813b041a017c07181a913d10d1e26d867881c7171434985ad0b861a442dc82430afa083c74b81cb039e24440e8815b0032013c1a380e3001122fe25089c689bb0dcc1a942439c32090a1fac37307df021c036424387ee28041fb8dff13aa283c0fd8955145622fc1f783f51d6204f4029827b0b361374702821113ca01e402f85c90ce61834155823f048624b2702c95507ee28ac6ff89d5141e07ec758813d048200e402f492d818e24b2120c3f71382166c13d84dd117e0fbc1fa813d0b9219cc3068241055537fe4aa8eb1027a283c0fd83f7041e279403c8e7d138228ac500859b1bb2128c5144dd980be172c325867509f1246e03680871235375e1ba8a150af215f473f8a29094220e2507c95507ee283c4ea8a01031b09ec0c64dd3847e031a518ca2b0a5e149c2bc857d0986389441c4a0f87ee15f473e81cf138205940d289a093c70dfc707495592aa142c4f481b5146125f64f281a9138125561fb83791c1e251e2858e0513c9246e4f289d50b0a16042be808113020af448781f5121b07546eb48258b0a16042be81cb039e01b40b2808103f117fe2be8217039e00542bd837f06ad0d261bc852f0a4e15e473e8217048f12fc282418d945628942cd882480a7014c03b8e191302091c73e8975031a092626f898a831b014c03b8a0e80a7091c0c6806900ce15ec1a4805312c6365c48f8ea680a7014c1a48247025e01a4033857b0af215f44f18149123617fc12489471b2e255448685d90d26171402f897d1c9209ec41680d109ea262a486c0e901d6023c13d8944849317fc029834900d215ec2bc857d02163764124890d1b2e392413d882d09ea0d146e9490d9c1e27da124c10b1bb217fc0338069048e0d244f1891b0292014c124812f00c215ec02f85c50d2617642f989eb121a365c6ff808f01da09ec759490d93fe09ec4864dd98bfe39ea4f1c24713c6019c03483491235278e2ff824704920d2475e80531cfa04bc02f85c90ce619242e286930be61764097806900c215ec4f180eb13ae09ec4ff8a071b2e3b224ebc5c90ce619244e789d312ea27644ef859b087e117c23089d706660e424f1c12f00c2042c4f189eb1bb239d44bc4dd98af615e42be827b121a20b46cb8a1b8b363ae24f5c98b140e376413d81d101da00140e049e3939e25d44ec89df0b36053c21f45cd8b9a017a496c94d07ee2522154ca3307ee374a029c349048e01a4033857b0552052448d8053128e365c48f897d01a224b24bec95306d625224a3c149069225f406889469237246c102820713fe247c503491b9cfa273c4e9891f1c2d014e02982a902920d241238e7d025e01a4033857b00be171434985d91236365c48f895513c6039c0478dff12a5278e1548955087209ec4f14955848e39f472389749237251c4e989ff011e3a22029c2a90292014c2ff891b125b3abc4c5491b869201a448d836b1c1e03444a4491b869a374a2d7c6810b5d014e1238e7d1436014c47bce1713d5014e1548a1b01ca042c1a48249025e15ec02f85c50d2617cc73d890d1b2e014c760898a80a7039408581490492091c73e810d021e034448d88f700a63b12486c10b12fa0434087892d121a014c4aa8ebb133939ee1238e7d069209244e78e3513be39ec0298ea49437042c1a48249048e01a403385790a0a247c4be810f121a014c50d42a9848e09241a48ebd1cfa3b1c097857b1d9a09ec102805f1d9e171434985d90be617fc073800503820744769812f00be1724339860d06920924030806707ee374c2cd8ead05513af62bd850b1d62285c75e8dfc9d9f091c73e83491d8e3b34102812f0af6017c2e486730c1a17fc7678ed3942e3b465198d971d713b3e766820504f615ec1fb8dd30b360aa40a6897d1b2e3b026e9c57b1ba5) (ReplayFast.packedGroup 6 0x26da029c7d1139d00e61c28e7a803700e400d8e4f12be15ec2be80530212025c066892a80f30d941b3891f13fd006e0c6803900a615ec2bc801b069e39f41a289e307ea15ec6cb803900a615f403c83f312c501e62bd80530afa0fcc01c895d12da01e41b7805f0b8e1a0431083731d4a0b0c165896106320c021facded01d50d3e0c6801b0af6014c2be834f07e73a5c084401b80360fcc73e83f50af615f40298109012e062c396892e8fb71174512472d80360fcc73e83f50af615f40298109012e062c73e86790e5a137c49b472d819a249233cc8f712a5091e4f289891399006e01c80530af615f41bc801b07e6086448f89631bd204240368097048d0fce0c6834f0316014c2bd857d0212025c396818d1d7d091e2c28583048d0d3e01c8d6a86930fcc1f6867880370de402985850b0615ec2be83491bd2042404b801b043201b4123c0810259006e1bc83490fb606341a78247042e006c4be47db8072014c2bd857908ba03aa1a7c07700f225da00dc2c706ce283c2bd857d00a6042404b818b00be171434985ad069e006c396c93f019a248a00dc57b0afa014c084809701120584004801b0352249a1a7c57b0afa014c0848097031624521a4c18d0072257401c81b512d5091e17f852f0a4e15e412343459d8626a44e6418d8072014c2bd857d0a1606344af8a070212004c1a284df069e28021a2c18d068a083c4e7418d8a16014c2bd818d0e5a39f4108834906a60fd2396c18d0072014c2bd857d104a1cb46cb835712c6004c084472d904a142c0c680530af614cc2938579129a062c1a4826508ba083c2be818b0af2251c4b38e350c4e27044a4859b048a1f6c0df82230e59259e2bd857d00a6042404b818b09be24524a3c57b0afa014c08480970316251a412c18d00a615ec2bc845d1c32149c285852f05fe130c480818d00a614cc2bc89f7129a062c1a48265041e20944b384df1c4a28942cd88a492cf15ec2be8053021202240c5803901d6254c4e582450ba201dc4c5494d80a63b4c1fa43498b0a160c2bd857d06910fd601c8e9a831b014c035894d1cfa0fd44b3818c87eb01ac2858e7d07ea15ec2be8053021200440cd852f0a4e0bfc25c43f58072014c4b683f51c89259e04984df07ea0dd450a494d80d6014c1fa850b00d6014c2bd857d12ce062c0848011012e073c4a648258a4e14bc17f84c313b220b44124967807225b44ac8e611c89253648a894709be24be4a480cd125d251e4a98937819a24da48ac0371c6123de26f8940905b277c25389ae904b15e44ef89af1282166c12287fe8fa308244d743499bd2042404b806d00fe04b21a2c03900a615ec2be895f139e382c08440eb827e050c4a6818b12cd038e7648a06812315ec29785270af20bfc25384c31d7622b201cc03901d6024407185850af615e42be8349068a17643e8827b105a13d415e898b0fbf0abc40347d181d60d142bd8e491b2e27aa1a2c0eb13c60d144a345f38fa21f7a1a4c0eb0122014c1a48eb10bb217cc1b7836b11ee189e2bd89948be7277c73e81a91395176670489ec869303ac04880530692176471a8369138e27622ecc36d1bfe39d44ec434986ca2092075c627142e0d2404880eb1cfa26a402f85c50d2617cc2ec8e791bbe0864071805304f603b400281c103aa0de40368081036a2452075c0eb0c4f024471340eb942e0d2404886271d8603aa313c3790692024450d89c281d7038c02f85c50d2617642f981a9136e09ec07680eb000a042c0e081d103aa074c4828e23131d0d260488e270122278409d83491cfa189a1a4c09106f2278409d88bd01c6014c2bd85790afa283c02f85c50d2617641a48dfd104a38344e68e8d1d8a27a21a4c09113c204ec17f83490c4f189c4e64dfd8af6381a50dc0531049284e2cd84a71159189e0488ec300be171434985d90376038c0298e8d01da02240478626938706a44d7494382160152313c0c3128502460298627042202441b283ee91ef387c4f54091942e024431382111cfa038c02983ef11870ddc1bc8093031a230c2218a0291870dd44ff44438af615e42be827b0b3620b20c6c37906ea287a049c37513a5024631382110122014c1f7409181220de43138e7d06ee270a048c627042239f4029837911ee02444e78a0707ea3b22048c05f0b8a1a4c2ec843900ca189c10880e30af615e42be844304f620b475480ed01d6166c2cc8a13012602444618d79031a13846fe44438b9219cc32480e30886383a50bc13b1d4d280e2bd8a171da227624e1ca3313b2386475c49ad827604f4501462781c6014c2bd8627010e270c1b2850b1c92286c4d649c38c4e014c2bd85791386393450149c38c4e021c07180530af604f44e1850b140e286c4ff8d97140201b410784df139d37f621486789437281c4db857b0a5e149c2be82ff094e130c414806d041e273c11181bf0ea5270e31389b706e60dd41bc8a0113fe240450382c7094e017c2e386810c420c0c18f8a048c4f038c029857b0af2189c1b2845d138527ae2bd836506a627da4e1c3650af6142c7588a3306de0dac6fe8ebc8c4f38a4313499d844e072a313c0e300a615ec2bc857d133a142c4f589c31396166c043882d00da09ec31349eb82762674285890100be1724339864901c615ec2bc857d13d6365c7638e1104f6286c4164e1180a6))) (q (q (ReplayFast.packedGroup 6 0x10404984db1c2e02f22dec45f00fa00844a18158817b161400482bd008202f401c801b0af615e447888cf1c8223ac157818d8b36213a05ec585057a160c09483f300c606342c28583025202f44c589850e0e380c48e418d8af615e42be82af0b7a0dac0a988c11222043c36d86d3031a1b822dec57b1466245c1fb810f0db502f600d88f1119e02f447544db8b0a0af42bd857912ee17644f681531c9a27a21f9c5850b0215f46f881ca82a7283c09d857b0af20fdc2cd884f02ae054c21f805f1cbe1922049ce1701c501060048093042e15f40e78165001a14bc293857907e6018403485050b7a010426d45bd802a006c297852711b235c425f43f38b02161410b857d0396073c0b281f9001a0fcc2f684db8036234c46a43f38036236403e8e3e8127002404989c113ca06ac51440938af2136c03480670a0a018400485850a6614bc29382bd01c6052413283f3012609ec2de80210083010425f45bd803615f446a88d9119e232415782450f990fce2c28009057a14cc29384db00d215e4033850501c6052413285f3093e283c09d85830b0215f40fa81290b7a09ec1f985c512e6243448245c582c217140c881ab048a25422e2c1610bde17ac32586810b9617d40e0834d03aa38f402f43f38a66149c132857d136225dc75183f3121116f64e689af0356277226dc00909b6275413d89e50b0a0af44c082af0b5f15f440245ad84f60abc1a5880689b70de42bd857908ba038a221c1f100ad0fd609d857b139a241c4ba810f00ea0abc0ac86db0bce0d3474143478b92017a071c58500120af4071803904ef16142c185810afa07d4094827704f60d1c1fa83f7130a243448843f58af615f44038733055e075447e43478af615f44bb890913d2043c1fb86d484ef15ec4e6890712ea276408782af07ee1b6a071c01b0af615f446b88d9119e390413d87de807300842f640098afa00e4033800912ca142c74d84db039e23e4006801b11960d646b98960801300e4033801b0a5e149c2be800904ee237c28580e3139e073c00a834681c709dc28580e287e300946cc42a98042366213bc2770012006c71c88e484ef142c004803900ce16142c185330a5e149c2be82a904ca09dc26d81cf025200541a3801b0af6235446488cf118a0914087834b0d9909de01c82a90a1600240308279066a09dc299852704ca16142c1812907e209ec26f857d1396262c48b8953048a0fce08786c887e315ec2bc857d13be22ec4d78907128225d4122810f0d9a1b240c686d0868f12ec6ba42a98a16002417f803900c2019c2be814902b60cd470e82a9001a00840e782408553018402142418af615f4120827b0552280c22186d5104a262a154c4df055109064ef890712ea3b344ec415b803616142c188f11c8223ac467844311ae136c09480bd9d9a2312049c0610036378c46b4009807204bc0348e7b13ee24040498a01136e281c4ff8e4b058e02f44a2808f09be273c4858e8b1332007c00485ad0d26171402f807312f102f64db80691cf6281c4ff84a70a4e14bc26185850b0615ec05e89a512f20fdc26f89cf1216136c08781290e05024e293803900d239ec29784c300ce14cc2bc857d012627045158e2507e601a473d8a2b1c4a149c29784c30b0a160c2bd8579029228942cd8a31115a09ec07289d50e22136c0944093807201a473d85270a5e130c03385850b0614cc2be809304ca0fd412081bb1d16136c0e581cf025207440ad83470b5e26f449f89731d5e263c163808f021e007c039800907e2013a2d7c245127a069c4a84347868e16bc45f89bc8b5f38ac1a3c57b0afa1f5c3f980e50d9d0906120834709be26ba1fac5270a5e130c2c285830af615f44e58953143e091451b84a50fae1fcc74e80e509b604a436743f384ca252412287d70ffe09ec14f89d5133a1f92120c4df048109e600d827911ad024e01c80691cf6019c2be814907e60fd42de809313b100e601c801b0c4e237a01cc039041e16bc043837500d9189e01c857d041e16f62cb81ce8b5f15f401c820f039e142c2cb83f30b33021c1bb806c8b2f020c02943f38a4e14bc261801b0af615e446a88f111c6390450988ea87e316bc2de4053801a00fa01cc05300723a6c09d834994021cb44e740398692257c01c80ea869326b401cce1f00710d1e122867884f3006c1a742778042010a120c9df117615ec29785270af215f44e984c3105a1f5c3f987ff031b09e41fc83f10b2e0d1a048c59904ee0d22029c0910a163a6c3e887db07e6014c0718e1f05fe3a6c46184df1302189c758844304820cd402f818d00e6243a461c27b1c3e0bfc041857b0afa262c15483351c3a063436a8825821e245a3edc0e30af615e413d8825145628c42cd87da904b15ec2bc845d07eb137c293852f0986287c51983f707e91f46048850b06ee0dd43e88a01144a28ac13d859b14611f463e884df14651f46293852f09860fdc46183f50e5b137c50343f58af615f413d84431d5a20a21f9c01b11ca0d3e26f88f08127277c297852713a6130c4168eca8123275428589df06d6006c46b808312b6014c4ba80930122017c0398de3120d06360108d7e812315ec2bc845d13be0dac00d88d7010626bc4e789d907ee02444eb409393be14bc293809306ee0dd441689d909863b2a024c0270091014e02982050406) (ReplayFast.packedGroup 6 0xdd418441ed86ea0e420f5c1ed03d6164a334c08102420152332c2c905e9198e00a82f68cc3150c2c9465d9b36060232dc02b00a919566c481888ca71294162830283e70dd418841ef83e6163c0f7464b80561926040805485f30b2417c42cf859e0b3429d46458b5217bc231463983aa0882317c35d0bce16a2316c0950185098e015805684bb097429682628c4b1894181430586d20c12315c02f1b29006e00d8e408c5300bc0c04627803635ea246c53f09190e9e2a083a68ad314f42b4456d8a7a15b21d2c5410749123e29f848e891314fc244448b8a7e122a310c6890cf9187634486628c371a2432d45a78d32169a307c6990c55183634086688bd31a042f445cf8d02173a2fac69113a117ce30e861a8baf18742eb45ef8caa194a2f6c6550c8917ae32a86388bcf195431745d98cee19c22e5c6770cc9172633b862c8b8f19dc31445c58cee19722e1c6a50cd516f635286608b5f192c33a45ad8ce619222d5c6730bcd15fe350857e8b531a7c2bf45a78d2e15fa2d2c69d0afd165e34d857e8a3719fc28d457584f604ec10282a6824704c409145738af2371224bc545092d149e2bc85aa8a3f15e42d342878afa0a1a27ac5790b4913862bc85a88777151c1dd440d8af61032207c57b081d10462bd8410881715ec20544958a8a125224ec545093912662a284988937151424d43c18a8e0f021dec54707790ee62a383b8877f151c1df44db8a8615ca243c5430ae90a362be828c851315f414442858afa0a12209c57b082511861a0800881d704ec0754443803638b21fcc5591b610fd61688d8687e700946bf434f803623c21a6c01b11d50d2600d88e8868b006c47242ff8036238a17dc01b11b109e600d88ce84ef006c46442498036231a0c6c01b1195062e00d88de824b006c4774123811a04340734119852a07c2048c1250b22048a02fc64b0c1d01062c882b880130024020805f01c501e603a81d9003e013a020c00900360924004801b031a010403c8e7d0b0a0af4004805f0316006c46c88c9119e0abc04880cb118d024600d88d711b222e42c2857b0af216042be8119012e23140fa8dc703aa1cf40a387410e5e138404888ea8493017c46f418d80be239203cc009031614cc29382650b0a010415e826880bf063403c85850b0600fc2f6806100bd063604b8e5d1b8d024e030803e8083002404980411cfa006c47288d70a160d3a0adc1470b31038e00d88dc80830024020801b0126237a020c009031614cc29382650082024e6cc8079804616142c1857b0afa398a02fc12d1bd101060c5801b0af615e42be88d511ca2324122850b11e2137c46b820f039e00446e3834b028e1fd42cd88ea80130104004801b1196390c4ae8957036225aa004c041001239f42858e9a80a7005417d40418012014c0498a011c4e27844bc807b0262006c46f8e7d068a15e410c804100f227fc163805f0b8e1a0431083790a0a127c5028303062e37244fe40938b0a014c15e80091cfa024c4f2898113aa0abc13d85ae812700240298585057a024c0ad818d04f60924071809304f609240428e7d0b0a147c29785811ae612542218163030d038e73e80e304ed06362c282bd1cfa0d144ef8e7d139a25d4157818d13b201ec1b5813b0af615e402f85c30d22178413c85bd08a509e64e68975055e06344ec85850b0615ec2bc81291cd60fd20c6c57b0af20fdc0c6424180c2019422e415b8012014c2c282bd012604ec73e83450af208640208379010a141424f815b048209ec07182498af615f401180211c3624741a586d481c702142bd857901c509064e689751c0a274c4ee807b058e017c2e386810c420c0c0d88313017a264a0adc0850b0a0af473e8de304ed024e73e801b0af615f446b88d90b5a233a029c0091cfa142c1a4850b0012084473e801b0a3e14bc29385810afa014c47289d5145609ec0ad8a15097228a40cd84a1001a058c6b989a1092e282c243883480a7142c0298009042215ec29785270af2024c041815b0972066c00680e381c6010a0adc0831c6d024e73e827880a7002473e80531402273c285872c80a700241088e7d0036014c4728a2513aa09ec2858a2b0b36375c48d89f30296165c1298e6880a70024285815b0106084473e85850b0614bc29382a90252090417f84b900a6066a020c383123d0026004804112b225740d5896a808301040048093136d091e10b850482a7019c22e40e38716114a05ec0250085024e4f081ab140901060208009141e04ec2c285330a4e15e42be82bd0126019c05e89c113ca28ac4c082af00f61184512814904ca252412287cd0fd209ec27a89d51d6e16c205ec09300ce161400482bd008215f405e84390292038c0e583f303c2054c4b98977034625c20a9c1d10a66149c13285f3141e04ec0a982af00f60d342d841538a66149c13285f307f222f46b640e38a66149c1328585057a283c12380e3049225d2071c5f302760abc03d834d0cf2017c2e486730c1a038c26f892d135d038e09d89cb13be091475540bd8b0a002415e804101c602f44bb85d913da054c4f440938b0a002415e8041141e15ec2bc809313ca2604157807b08c239345124461803623944c08a2b027616142c1857b0af215f4758859b00be213c40885c301ca1a4437085e11c3604a40ac807d08c2360c51040938012)) (q (ReplayFast.packedGroup 6 0x72403583509c0f03dc2074e058b1e16346ffc0f7081a14e41454dfd80c601940e48df1802a0d426f6c385042e01b26f5c52d050937a634385689bc703dc6bd4ddf8466097a6eec4c902f224026ebc211033d06de2648179036e24042f8c6590be1371e008800b030d3716127819c9b4b058c0ce4d9f8a6e12fa6cdc08100b126de0b089b69867345468f84df19b92d2e171848c928f2d2c4a38c329b2b28145754d8788620eea6c1c56108f212e26bfc42b1af70e5c2064d73828e02ea6b5c53b059e357624080169a7f05ac6d24d3d8d5a05e436042fd88660bf212dc4bd0972096c0644d3382c60682697c211033526762a68473133a15a2696c419072a0e92669c59d1aba15aa48bc91708cd33462368592998b060424d4b4b822604345a54c4f856a119c30cc5ef0c3130c6071859297f70a7c3514bc38a6a0efa5abc50b09792d562758976969306fc6a64af9887211ba190c31b06422be2570ca630636299a54fc31f063a2f92541ca831a5a0c9c6974a8386460c9469d4a3d86320c7c18e8d328d471a8c72a431596160c54580446188c20d1251dc0f7146f08cc14349f788f2125a260c9f7158512f62608529097928ce5198c3102222d4a519c113021a2d22518c54511d128ae2a5859c945328a45278a39021e2932514ca29147a04445414a298226043451d4a2589d61252510c295044e0b0250fc0cb1521286e2ad826709b5285e0658aa0942b13bc2c94a138346069456e4a0f81aa2fea505caeb01a629ca503c0cb14e5281650280d101ae2e02502cb9d019a2fca501c0d118b928065768c1d019a2f22482c90519a233142508cd2920b241469e84a31a7d241625284a71a911936482864c93ff0ac44fec5f30d5527de0d18ae093e7091463049ed8b2610d417a49eb952206ac54949e9835a06d462549e5989e2a7c0d68c6e93c70a3c15e49e1852e0af24efc42f0b2527765e18a57035a2eba4ecc1a9034a32024ebc479097d27562858db4929b162c4a649d3839e072411989d185220a1a4e7c145018501f6217812c8043008403e49cd804e37724e5c00f002a353c1de430b87060c2a0e0cc5503523142002c55f0a3d000e0b78198800309ec0ea800301ce000400281c0800717742ed85f90b7e3a1c001804e938f0fdc07641c183fa07024e1c139011e02fa4e0c2d90a7526f600680b2936f080c0c8407d80fa010a4d8c37f05b20d424d7c5a50bb2138a4d6c5d90c8526a60618264934b0a3c48449a18d8202ac3ce499d8d0a196424449998aae36c24cac57d051e164a4c9c4fb0aba13d24c7c54d0acd07ce0f9833e9317008c022498988ea12224c2c55f09c1260617084d1091125f62a5856692f3163c2c681290d271a4c093497788f212524bac4c708e612241ae85e70cbd237e24b84950066237a4b9c04d0b4a17241b143fb882e10ec1fd497185ce0bbc00b496d85420aca4b5c02d00b5259e55b8ca9063232aa2b9c55d0ae5123e0bc848e92cb155c26d49638ab2136a28dc51b0bd60e924b0c0b90255257e22a852692bb2e745c7810f1655256e1eb83b892b32e5c0878b2292af11d424549539732293c0d68ba492a310842cb494d8e5e07da305c5d90c1525262d285c5091120b641684e491b323641d2494782222d5a4a2c5b30601250e10a816b0335250610889368b6f13cc2db493f82e205cc29d493d83fa394249bc163033524be6fb829900a924b61b485f4925715442cf49279af210341d8846d07d1249610781c88d471a8c34149239ac615a2246c4750919247e7328d50923b2cd406a8b1c890f09a424341c183aa070248dc02f0171070602785c10381245e2f785a8922b13b402b49118066005a487c47f121b158429d490b86de128418145df828a02740644117885201341b185df022d24261198284920f0a8c6a88d5d0b4124166ad859c920311cc24545bd8b7a195a47ec4310b2523e621883b891ef156c26d40bb812e040205bc0bb001602da478c535092923be1cb83b891d7186c33748e989d6164a472c54305fb0a64276859285e70bcc00782fc91c714bc2c948df85960bd246ecdb10a52125a46cc5eb0b51235e21683970775235631986590912145c1d248d3872e0efa467c5a50bb213a2465c535092e125401982cd05e9232621780f70819231e1758d9e918b10ec1fe48c38bd61a342b548c18a9615aa45fc47d08f6005a45ec397081522ee1118eb291730a442c9484f8fea149a3f4c4190fd11fd628185010fe920d6281806c8c2f185c159482d8bb21692412ce650acd20460b281c8900f39942b5480586ee1fd61c7806c8fe711d427447e9872a0ffa2efc5c90bbd1f7e00581808fb70b2419783088fa300b402a47cd84f60aaa3a0c3050c4602fa397c545030d0a9e10082af1ca2017c153472d886604b2383c707153601c45aa470780ee01cc5234703828a027408046db880e356236ac02d00ad1b4e19e80468da314242c944b186ee116a255c4ab096214ea367c4350b251b3616a82d30a751b261028dea8d4b0b3c17a46a186660c3a34fc6210c820fea34ec50109e91a6e3148699802202ca34bc2b70b251a4e01480568d23084c11646898a1a164a340c22d0cff01ac1c8467d80fe00ac0f280568cf30b14180467780660bd21c0c381062119d61c0830e8ce70b241c083088ce30bdc00a81868cd7) (ReplayFast.packedGroup 6 0x14ea76ec43b11313b6e76d88a9083a1c3276dc41708461c121afc35f09b93b6620d87b09daf13b424a4ed59a7e0a12768c7b3082e1ee2756cead1d9f1afc20e87b09d5b105c21186bc915710844554e0d8a7a201a455c41b1155212e210841b109522962a688a4904b14f44124e099ac6159a6f4c42d072e0ee446b82cb00620bda391c4cb1bd21c8a6e2c4eb1c110d7e1af8dc5072e10b4756837306a200540078e0c9d9b10a4210870c8e13108421487089ad715846b54ecb884210a43874ec9884222ba763c42108521afa762c4290d813b0e21683971d7f00cc01783be9d77038414346f189d61bc26f0c4f30e4637844954e379c6e072275cc7990f461e6c3cf843b1d5d16d62da85689d6f08cc146492392462622757c7231bc23592246c4eb09193a9e6c589889c6f11f471b4d6589e615442ce4961872a175a46ac2e311a91bce0bc8d6486bf0d7c26e448d8de20d521afc48d09da1bcc1af871b0d7210a402684eb0f3a14fc1a089609c0b06ec3f945c99d4e197a1afc48d09da1bcc27583411c0a3abc360804d084a3adc2e4835e9c0b3814246435d8c6e17241ae4e0589da1c72379c58d0de6381275bc541084a1692757c42506c13a0607e840d0a561382714c3c70f75387e29b82869bff17cc7404dfb8ab623661f08db08c770f2c43345d78a82236206fc63b0bae037a4b6c7cb09e61f1a467ceb70f0918be6fd87288c37155c27a45e787ba36c2246c96d1382179c24684250d71179e214848d92da27042f386b9091a38242f3848d06821c6c3ce804d0a7e25822f3c96d1382123431786ad1c120d04360836185c615042d48597119e179c30d836103ae2d2a4e0c42f052637fa16bc2d71381382e2d285d90e4522561e388948c5f12343178e099d521bc600a800f0de11c8e23b84f309c518be24683410e4615043174cc58a1e08445e6c08704591c8e2a083410e4525862d485e706bd1c8e2d487230bce01341af46f38de6382c02b8960931f0a3c51b496d891a25b24b0c29301ee25824b6c37306a2005437ac1c9041e387a379c01100263822378c2d905963312337c42508521084378448d979a12343378425052210a421086f11d5e1494142466f979a12341a081bb0afa0a4420a8661084a19bc21486f48cdf10a421086f11d5e151437984750fe619bc30d898107161b8a246c2910afa38a42468661080a0a22246c2911c5237ac5e6848d0d722f3424682911c523aec74e83410eee38c43d1857f12da1e6c757851d0a4215143ce89af09e213cc25c879e92db17cc0a88651046625b43ae448d852238a46f5848c92fb08740f844c5898a263a246c2911c52123475785450a820d044be8eb915063af61e5838b0f113ae62a083411d7112363d382911c522f3475d845f091a1aea75dc2271c8307c432581f4891b38a42468e410f061e142a583c70a82201a75bc4f30f0139062a08e410f961a543288d5b047208cc11d8eb70ece1f1c2798e6a9c830f1c0a88541122d19461488284891b38a41a086510522150424687b88ca338a41a08651052225f62a087c3091b16a42d282e30bce17141b08e41091919465e683c70ca21b044be86c68ca30f1c32887850efe25f623a82e309a625f2328c3c706823aec2a586509d77150475cc62f0f8925f62448d6312f93a9e2f583a69c8305dc02581f69c5338a42a28ea7117210147204ea79c52071475c8ea703b6125c16c8ea88ca30544328856a9d733adc0098ea89d6f11e424b849502fe3ace16580169d63398c1a84eaf885622e2756c39f01fe1032755c52d1c213aa61b983509d4f143c1b982468c5f0b8c3174ea38afa08cc4874e29868206ec7148541119e1ea274ec2d106f60d425e6c42f01ee2f326f5cdeb09c13a6e07083fc9d2f151445c4e8d88ea122e6c5848a935f11d44d74e8b9a9e0ee41dd82cb015e005a45cc57d11713a1e30d848c9c1b005c0598e0c9d070a543304e7d8a7a14fc3e14e7b8022004c0e7806b06ad397e03380691cbd186630c82b49cf3004c00780b88257246c084812a9ceb09cc4cb4e6b8aa60a842cf43ff935a0ffa731c2d905961252730c17302ca125a72fc1cf002a0d5a719ce330d5139760a2809d020537a62a58de90cdd393e23c8e4b8ab212e2724c39507f5389671287a69c8b155c34e4631872a1fa431883a49c8700cc0c34e4189c214b44e84e3d801e061a328c65108cd38de0b2849a9c6b25f43d74bcd881a148c2bd88b8979305fc24d4bc5978a2f342cd8bc89c671a1c72a46218c4219ba718c53d0a821e82716c5a70d0a3952715c5a70d0a25f2714c79d1c4f14fc4674e25878a1e2270fc2170a1d387619984bc9c37155c2704833906213cc41948cf88ea233a541c54b100d28f6732856c8ed3152c2a7876893d30f141e38792800308040004973885225ca483c553120d1b2609d86c8933b13144ce494d8b0e25320e0c9e9038125d617089748e8305043a047cd840a1f324e3ca3d150504f609e89c6922b020448a48c5882e231270cc2051d0d381e1038e3292b710c44ad4de3885e381a6e2c42d1bc505b60b68dc4939f02744e74e17854236e2497c081125d384614782869bfb15ec2be810700260414034835700111b6e0a386da8cd300a43344d67842a359a02bcdfd1c16015a707c35306a20e5c706c2cb077d382e006800f1c13)))) (q (q (q (ReplayFast.packedGroup 6 0x11d4271451b955230040688c4486c3015c21982930afa1fa2145c5ed051608cc1178553119211d429f842505c60d8438f8713072a153c28d436186c23d122f6c28b0466154c2f688c90f3117b620d853f0eb917662128a8285170a4c2ec8f47051618c438f428b8bb20a4c318855305163d1c6b187b68bb30a2c7a385530f3214fc3d185a988362a0a145c553051613144d682930c621c7c7a6876085170a2c262c55f1dd10a2e4d687990836154c4d682930f3214fc48f85a90b2e16942f686870bb20d2c26287f30fda06ec4c98d510515220e2b084ba8aa73d4c2a988c911063ce43d04db784d2136a3f4c6890579154e3f488c9046608bc29f84750f2e1e9421283950f5e154c171851a919308ec29c805708660a4c07b88c9082211146db47e980ae14e47aa87970f4a11d41498433047635940708db509e20d2c3f44f55888e23227a9c72301ee0a4c3d286310f2d3d462ad85e689d30a4c07784e893fb27f42cf4f4f8ab2179a441c41b084a220a7a5c29301de0a1a7a4c5030a3d3cd622585269e2f1fd427a4ef9872a21f21aec4350775015e1ae87a900ae1e9a4d6c29301ee3be21fdc08d1d29015e02b8f351e9208cc1fd87a51e2e3d2a02bcf490a7203dc217805687fb138c4d683fc8c7b106c31e4d5d88fe35727a6c54f0de53d267a487a69ac7152c0bc8d628de711d43794f499e920fec78b4f499e923cd47a68ed50a7e1ebc20b8a829e9b3d2479a8f4b8ebe105c29f891e8f1726043c5474b878e1d2a7a4cf470f491bce26986f29e8f03dc3914b4b85c617245a54f458a7e247c3b04d6389a6358a79cc72706c21ed279ac3fb0f59358e2b38d6312ad3c466d582bc9e030a4c7804f09845a143a702ce1b1c0a1152712c3e11331387e134896487f71e9c1ae87a91c4a387c14987a50a7e0fea712ce250f5d3bee2ef80c51ddb08ec143436186960d82326c64d08c91d3621d874c8aa7154c3af4eb989e61cfa757c47509c9387e7128e1f085e03dc14988c9082213a478841b7831e06da746c18f095138166da83851c351fa63f489ad09c5015e02b84108c630d2c1718d2d0c6218dc07085d91c0a0a2a712c2931dd937fe29f8e8c9b1715046c58b4a9acb049c6b0c1291abf00a405c4d138432000a683c49511d300cc0c0435d85260d74217857d1de623a2511cd5f0ad50d761ae82931df623a23d8c069072118fe05080c4891b14f4541435d8f4a1234683888106ba0a4c3cd8541072a3c22246c48d1a0e1e8c2a083951e1e35b22bfc1571bfe15fa246c63f0876341c14987b11e6a0d2c246845314451ec620b87b10a5a14dc6d88a2507863ce23d8c541082e3582391c293050d0d761ae863e8c833594391435d9a0e0a4c1ae878d0f361ec416f8e2506961904318435d91021e94757835d0696344c75c435d878a0d72757c79508760d2c7578d130f213d0e1f085769b6f0d4400780b9024d197616f83c51b6e34b2320c0e10cb918d632086351a59344e275855916aa344c4fb4e1f81ee0a4c70f4d138066232c68981809e8300cc6e5cdcb05e93cfe008801507413bb677c80f71df5387e29c82868cbb387c2758eed092e00cc32e4f3d80ca116a474c63f085e23a279dc37d06a13cde03189788c871084716463f8f4a1eb479b87a71a0e22043cb829306960f1c79d86410c8618fc31a85d90c9e34b416e8a2508e214a427184f109ea10e42314f3b89d61fa40708eed1e730b744b04f379a0e38c43d3888105263cd41e38f370a6e258416e8a249e6f0a4c6838e311e6a22046b0c5a90bda358279ac3fb0f453c262d485ed1e12038427582871dda08e411d89709e6711e424c4e9b89d627da6a8c4391d352206212888086bb0e541a5835c8ebb39946a8875c86bb0b7c1ae83a49d7713ac24e4da19b4215aa6b0c2931d760e546b04f31801a005417a487585be21d2440c42108362202797c5150bad24362a284791219217e210885e90c31334430463b878e18ea430c4d710c13cb62a7854d0fd9222623e818090c722241e888629e570f4c4444f29843e0ac2793c7930f7a0f143d04631883218c2792cefd050927a679289e907a621f2792c8790c762262791c30909793c8660d8aeb01a2316a78fc5df09d2032278ec54b0a9e15343ff4f1b8186097278cc34b0f693bee2ab84e11b6a0e1477d84548c370df41bf861a9e2f3c2c3d64f158a9e1d7a789c3e707713c461be845a9e1f1ebc786c43b0f493c2e1e987a69e1335843d84f078a7a28f2782cefd050d3c0e77e80171e0303cc1434ed5852628dc0798ed49dff0f544334ed5852628dc76a80ef01853bf611c823b002d015e149828900ae04a277cc2870a5a3be2755ceab09c13bee0a384e89df336bc14482170a3d3b56119855f1daa099277bc06b08a918f634a863d1ac13bd6165835087f70d2c1fd4d138a8a15f411c847d0a75341e21a88e9852615142be88e896e3344c683835916e13bce27586609de314ac1d58db093ff27fc2cf4eef846626a2776ce1f092935962658e551c5a1a0c6ad83ed1ac9231625f84bb07060c22274c0671b5d0fee20b86950c7a16942ec88c507f6038428b84e903760a22775cd8903013ba61498ee8856b169c30a82b49dd30a1c14280ef01e634fc4d44ee789da22e2772c4eb1dc70dcc7584ee18422143a454c41b084222a276fc5610902) (ReplayFast.packedGroup 6 0x379e1a8847b11bd22de26b87948f63083c0e5444381d6110a378c6f106a104ae035812a8d23083c0e3468189d62d547a089f68bff009c02242fb80c21ec2116c22d086610d427582fb1e822d542d8cd531c6a143a17dc2fb045a20ec27589f7086610d47b48e351aa506e610f81b8869f019c6f3422d869e1f7c21a82fb01d610bc41d822d00c222da116c435085e1f7c1168067116d110e0438680869f10d417d80eb086620ec27589f71ed238d434842fb8866015a0c5c4eb092d04ae032822c81d720ec275829701d610cc75a8e7a81d70a5c156883b09d615140958435132a164c2bd8f5903a2089c7b181f502fe05f400481cf0bfe01141a08e5f06e607ec1a782fb0316110c22c836f1c5e03ac2d84f5989d610d473dc545052e164c297899510363d6424d412b852e20ec27585451eca3dbc4ca85930af63d6411381f50012397c73d812a9ee305940e64f59852e04a40968f590c51341e29b81671a0d3dbe14b8eb513d23dba33fc0630cfd3dbe7b287df12363d943ef8f6f085e20ec048810900c2051405e83e917ed1f7e00887de9edf0a5c75a80569edb00cc24a4f65852e20ec27585451eca26542c9852f0936206e094812d1eb2025c0188eb3001118ee31d88609027204c40a83cb1035204e1e388129ed714f4715482989e620a27b3c35508f60b2c24d4f6590763d947b484eb13ee38d42178497093a354c23d8d9d044a0bd47b385049ed310bc2758497093a143c23d8d9d010e0e4417a8f6780d200c43be4f6589d620ec14b8f6300ad2fde5fb8ba314c603445c24f63844e07e25fbca9d14f6035c5fb4a9d8196033454e4f6184de28827afc2f508f6125a73bce770e6610ec26248b393da1c9a3dbc63311661eda7aec57b09ba00227acc015002215ec08480691d4b3a940044f139a9e3c4a7a6c5310b253b761cb8f1291273b744494f1f9bee00ac24e475389e61d4a1fdc20507f5241e14f8f5890773c7c48384eb1e9a00ac0c0847d09290fee13d83fa8f7f10843df480190760a744004f5b853e0aca7accf290e4d3ce629e8e2c9e3f13ac2a282991e723c7c2a9857b1eaf0d540044f1f80a2241c2758f1f09393d5618b8b069ea709cc68c4f4d920e3aea07ac42f01e93d1667e8d170b36346a07ac39f01ea3d147a3cf3b08213d16217840d01ea005a77ccef911253ce6275847b120e125279bc0f10819233e4678c448e8b13343a24f1f83ca354a780c8ab0b4d3bfe2b08cf10a751f9e3ec87e6902f135c266881693b3023436447b78f4634b43db484f909e2aa44ec8c749df70f4c77f4ee9872e1d82409c3d110253b56050853a93db06fc3b9475989ae1d622dac29f0b69241e4f68e8a8e9b1d344834759899e1d625fdcbfb18893ae629e8f1d100d33c611a8cf09d1700b46fb4bfb9d722fec73bc4f30e71375661d886919b6375467e4e6b9156383271ac06300ca141256ac74d0e41213e56a884e93db27b4719c3731de933ae229839719d533c611b801699470ddc1c849ed93da0794028829909d615146b18d5295bf33c457b81a919792b0656f8ca3036a2b0256fc1ab035a2b7a6ddc2190335358e00485529aa70e441bc850e9447152c511478d9e1e1e326a8cce51a4e09ec61f4ceb88a610bc20880f10961334e22d80670a0931162a58cd2901f09cc07147e7901e0a8c3f349ed805a27b2600c0f508210a0614f85a11cee0a0256ac1af03462ada4f6c29909d6151424b852f08f627b24d6c337130336c448fc5770ab609a2464caef19de06a465948b78212246c04848ad98be2bbc0688c1e90ef10d46a78017015e0eea437c86f10ee133c45b486f90c221bc69684cd115921be2f5868d10c71efc6a98794878b0f14437886291671e8c16f8794911b14e412f47cf878e1f3a1e2c877111a0f14459486f87960f1c43747999cd61e642cf486999fa33b41578c5a909f326c4ec8ad4900708f416747e9806202e23eec80305461f723ecc2a10f330a7c3ec409b8132026c29d478b846e097a318c631193606b456a477d821202423b0c42f08151d0e2b1853a8cbb1df43ba877b0eee10ec32e471384e63c6a318c1ab036a2ada2a9c4330b2513167198a2a823b0a64077811d00da084c0fa4361873a0d4216dc87d079a21a2145c3d50e8503de145854706c213141458057086614e407b83bb01620b6c11983b90c620bdc16587130aa518c61c5805681ef131411982db0516151c02b8433052615f41eb85930aa60a4c07b8f371b5d131614582db098a18c402b83d70f12134471a86850cb21d72262cf470aca13143b0826d09a634623b0c05707ae154e26985528ebb11d44c045539e2a159c34286590a7e11d4403841b0f15121e20d87b685b70a2c02b84330aa60b6c29c852d047208cc1dd80b1090e09b47458d111e321c4e07b841085b70b6c2a986319e8e015c219846f09d20e2422e45ed8aa2228a2a9c28b00ae0f643d6451b84e6097216dc28b0a8e015c21982930afa164c16d85530a5a146a2a9c57d00ae10cc2a382930b26266478084c51e3e146c29583b904da3724790451b8a0e147a16dc57d00ae10cc14585470526164c1eb83d91daa3bec13685530a7214b411c8f550ae6138428f8675089614241a982db025a00846dd851b1e322ba40d78cea85b714dc29c80b1076a0b6c77e455380ae3d2c235884e89c7)) (q (ReplayFast.packedGroup 6 0x106c2cb47538062367405a473d9b3a1fa239dc46f086210cc05b473987ae11ba399c03105e9185e30b85688e63140441a472d805a00c404846ab938e2bf47aa8b148d4714ac29680a68cbb108476c464388f60ba424a46419d661042000c075000118ee7af849c8c6b035c0658a708bdb14dc2948260896712cc29d45b5852e1cb2221c42510bd054e2b084be823b0e5c1cd810881d716d40a9829901d620ec27585450bda110c0bf8273023a154c02280e2823b054c41d82990b6a17b4221817d023a05fc21a8f128bdb054c14c811d09d620ec21a82e90bb20bc400b80af0259176623e817d092d16d608e84350bd916c673681f70975144673081ce83ef13fc0e7411d82a613ac0fb89f702fa05fc23c8b55053203ac41d8545119609cc02280e30b260a64022827301c6154c6ce87e905ea0b2421786410532038c2a983e91d4604746a98061019227a4790411d853208a40ed8e57097e12f429684fd023a0a1a0fbc0eb04e6054c14c883b09d615140fb85110bb205fc0228c308a2307dc2f643c5825a04a404b891a83ef03ac1398153053220ec2758415085e10cc1f481f70c6a05f43218511043a16c43518f27078a152c32e863b0b6a204a351cd1116de0d6468245b186aa0d4c009891b0b61190e31a817d053213ac6ce87e90c8316c42888229072118d614c85d88b6301a43be41f782a616c40bf817d03ee0a64275849508f63c0a2d8cebb03ef054c21983e901d609cc41d84eb03ee05fc02285b1128227a46578aeb035a34620fbcd9d0fd209cc14c81f703f208a402389431b3a02440778f1b0bbe121a317c23702111856400885a8c270d4c00445d989d617622f6c15309d63a5a2ecc2810b6f11f40c543c5878a1edc342856b0ada1534437887510c114460fa867f039d110e27581f703f2126c111847d039d0fb664a8b15034a3332140c1f703f2088c0e7422d8c6a39220a9c15316aa110c17484eb13ee00cc23c8281078608b407585450fbe06040b18e330a220fb4462852b0ac2361c135811b13160314208846f071211741a785b68a23185402b8efb0f0622a43e587bd0f6a14443b944438d02054e2a284eb01d608b414083c3088617b41f681530eee37143e585d90c5d17b60a982db050117661cb88d7023610420a9c7af08860a041e1822d01d613ac2a285d907da054c1cb88d711de046c1748f471afd054e2a284eb01d608b414083c308861ddc2f68613102e0e24237829f0872370435585f30562087428781530a09184e29e846f08721a8c262829f1c5a106c41443ed8aa60fb429888f88bdb14f43c0877b0c821dd22ecc54509d6110c3bb8281078608b407585d90b522be429e8e2d0d46131414f84f3084a20722ecc843079620f22d4c3cf10c1110e3d68efb05010fb62ff880e850313ac14089f716aa00cc23c8545088608b4075883b1b8a3d040c082e902c616a4462852b0ac209ac1f684110236177c0228487940a2a545038a5887db03ac140847916aa13ac4fb8f4105d200cc0c081630a8a1f7c683883b045a110c2d48585118a15842a487771b8a3dc41c48f2309e2142c1f687cb0a7a121c40343ed9b9209ac2ec87270f062d9c3da87990fb211ac3538cfb13de33fc1f685a68bb3311421c846f07560ed46b582730122177c2dbc631115916a63bb881b0aa50a0614087cb0a7a16a42db84250c2516a622182810f9616a46e285d9045a190a2dbc8610ea516a629e8795090e135c51e428181d6110c6e285a90a8a13ac3bb822d0b6e1c9c31783971dd2104421c85ed01c21e0c3b989ed050118be3c18773053e1ed43e3834b1bc116de07584431b8a17642d4854509d61ddc11685b70c5e190e1cb8ee90822046c23588d68c5f230434785f30c5e2dac29e8a8308361dc2317c53d1506106c3bd45b78eb22fec21c8ee90b6e18bc29e87330e72190439845b78a7a1cec39f86410e7916a622180eb09d615143bb85a91c621e0c3b9829f0f421f1c21285b68c5f0a7c3178a228bb3205422145a9888603ac2d488610a7a17622d4c54b0ad61a3c2f9853d0a8a13ac3bb8a830c861c745b585a8902b13ac2a28d628eef15f414985528ea738c451e84250f451cd60a380908c8710943b645a99c5610943bb44438886190c5aa85a91c6618543e5853d1e021a1443146438b52110c11684eb0e6a1f2c3218397077e125424e80b111111cd62d484430f96190c71986148c8714f44558613914a201a2d4c44301d616a45aa8e330c2618566758ee88c27015c32187830f6a22a43b987bd0a230a7c483843b0c2a184c2d38d5b0a221682321c0571182152c34785f31096190c5b5853d100e108420d88268c8723043418d5b0e2a0a7c56a8dc08b53015c07585a90f061dcc14f89070c26356c3e3896d125516a63218057088603ac1168edd11821a3c2f985a88c871eb4221805701d614f446086831ab638cc3218ee9087231146e088cf053e20cc2108a828c87230434785f300ae16a642585a90c862dac40b464391821a3c2f98b6b0a7a190c41388310c8220522d4c53d0eb21cd414f8a230b521d4a425c53d10962a0a321c53d0c852dae14f8f2896cf336c67681d516dd110e340844309d616c23acc7590e892d765ae8cd716d6075c6414b5d96ba074c0ec8b6696bb2d740ea8c7e8e6b39dc39a4e35883e119a717c0250089) (ReplayFast.packedGroup 6 0x3baa03cc1a916c900766e4801d076a02b421880791296151c14b80e70b020af203ccdc9003a0ed4056894b08620454156845f0a8e01e40e88d8f09de048c3158200824701cc00f804f0b7e16ac0ac8135026629d406e8c2081cf282c06e80d1183501e603c811507161ada03ccdc9003a0ed4056843108de045422f85470626039c738807881cf252c0188073055a1a242c0828f016635cc00880890e9204c40ac85e31be6039c01e8691159209ec5724079831a0c4c237845f00f2048c10081d90d5d080610080dd106101e60188073055a26546b980b30e9204c40ac85e30b7601e412a418d831a03440698adc84ab00f43ef8201955e034c53641bd833e066c12a816e831b305c538831d1829048e01884930ce103a604d80b2815b10c400e83b51d4211ba046c297025100766e4843101d2036400e846f087e2fda00ec46b07ae03a40398dc9022a117c15680cb031a10c42a38e71003a29f413b8a77090e04dc1b681590bc217d453a82010b0218d200ec3d71ce20eac07480731b92045400e845f055a032c0c683050a8e273c3bd80ad026205642f185e11be616ec0468123009e095c2fa81bd15d20fdc576425786862c3c1b68b04837b074413a862703f606f412b8ad107ee2b3a12bc1c7002224fc12b80c4815b01cc6e489cf01d2063400e804b0b6a0454156845f07462a2c543813702b217942f085cf125a02b44e78089018a26144c78a850d6a0a94363430588620f646df846f1076036453d418d81ae03a66e48115009616d4074830508620634068846b087e03745c24305860a11ac21f8a16860b10c40c6c46f07ae1b92074c0731b92012c2da8115055a0b7422f80e9139e06341e183d908d60d6c503815906d217942f08a651c26191c1b684410dfa10f42a583eb0ad635e43458a610b8e0c14265832a86d30d6c18f89cf14b50d6e4e783131ce218e2074c3131ce201cc6e4804b0b6a0454156843108be281409881590bc2191c0748a5f147a11bc6bf8bd907860f646bc8bd506d20d6a51ec46b01ba2f5a074c2ad00e6045422f8dc9140a04c40ac85e31be628f40744a1794c6280e0698a4a81d3280c04780e907d635e450b846b153e2b82501ca03149528f608a8dc9140a012c2da843f1afe35e437b8a17942e0c7c53283f714c1285e5f383f717c110fe218846b02920eec1cd80c286b70fdc1ad8705091a10fa502c3131ce22812503c13702662e1a501c31f171116b61f58102831b10c45014115822a3724218818d05760a3c2d683b508de042c6b983b50626043c7388a07187128165268b91063e2e52501c46f0db60eea2d6c18d1b92043c0898a02831b3724085810f031a10c42a3858108622814237845f1b9204541da83131ce2285c4e7810b02260ab415e8295051e28f42d6863994be17ee0688b828b5b04d40398a691496299452b836d040217d42d685fb1ace18e452a4a69863e296e0688b88947b296c5e7831f17a516b609a83470b5a03445328a53048a10f42e883eb1d1d285e0878113007a2932502c1150626044c087810b1b9210c42358a05077639c436d8b91149a0c745c94a058a8e10c46e4810b021e06342c082bd051e35cc0858547086204546e4810f031a160415e8031052a163c2358a1701661f7c24b8a0508f235da502c0951409285e018831305ee004c0594a07940e0c7418d8a8c940f2a2418f8c3e940b281406880d3151128165348bed063a2faa2c0c2b70d1106366fe818c822b04542c78581057927be6f484108b0304542c785810862151c344496d841217d23f5c32d1ce104562188115076a11bc018810b1b92151c4ca8d73021e042c05980950e931fac3a442c7858e0d9c18147eb81ba034c5344749951203445f64115822637242188547049228146c383d713de28146c3846b07ae0f0c4b6811509da12343a489851c1a153c3f54a059b92044c087810b08620eac23786db149a03745c9496d8226043c0858dc9086228141ec8dbf08de0eec41d86db12d92816276804d0e8d1d260268748924f002c493427f846209fa501c487139e2e3a4f7cd8f009a1c6241dc149018d18d641d863514ad25b65bd80d114990626019801705d20622493c01305ed200e00a801310051b4e04286d28e1700940c38ed703011b7638581570db905ae0b582150331214e6e8802500c600fa011c02301710dee1bd82d106211c3e0ab86d9829e1b62370c70f10a6053c370470f82ae0534387411989da0462483c42b088e1032477c219033d233e2228373081506260198188915700cc4628833832a060239cc4310e710e9e21380ab074d193e29a840d08220b6479d46338af620ca233c6330c9e119a06fc0df074d22a66a783b891130a5475a48758a7a10a451e486f89da2652431cf05013a005a42fc4a70946343242dc35f042e0dfc6f881ce86030d9c16383008ce70cb4339408d811a04c4074484b828202fa41ec33d010a11ac651483b81ae03445bf4835885a35ea419c42f0cc120c60688c049053346468584a5195d209e60e8a0315d920767738056902f03446344815886a369a409c2eb1449203e0668a16849708c414e824a900f13b4113850e90032f0c24d47d989d61f3617589768f6f12d46dd479982761f323c0c5791461176627785d88efb10b4477477b866e249a153c135054d1dd63bb80568eb3))) (q (q (ReplayFast.packedGroup 6 0x16be2d78b1d00c2019c4ae8a39007e0034404819892bb16bc58e8067165625741298dd08b5f16bc49ec93d1471257659181b31671253621883be927b03445904929841a2cb2489c23f033124461c38e888b5f2c8436989108743096429d82cf0142353c1d04257866a095c6ba44f9893e085459382111652086459d81fb127a16bc27c806b00ce16542cd8b3708b611ac590891181a62cd2485c1fb04222c945968161048a06442e989c2826b04d45964903813e3b5247fcb3306f62cc247dc08506662c8451c80dd1669020e041806c91c3081470a41ff83fe080c5948ed3164d236e3668d70910b0b3c48848399656094c58e480b964606c45944405842e0dfc1a88353002a10140e78ee7039120261298b2a8fff06ac59c407b80f62c823fecb390fcf069c1f88b228fc70ddc34e47e1879e0f4c4424131826225721b4c36910720a743ff47dd8ffa215c14e88368fab1f543f182a310151f56150829f0fa91f5e1b482a1053e1f5a3e9cc5b152a03545f946158fce18523e7c7dd053e1f4c15087ce8fbb1f741e387e105462022439c0d501b603745be48718236164a0eac1d503ae074c5a041d5967a07545ff480d8d5a02ac38d47b7885e3cda312cb5d1ba912d6162890a87070e0c3db84b5002a0c42029c053044e236c11482270da6150c139804713ea0be61c5880c80a724a402941e58a8639d2029c223044e014c0f2896f12f639bc0ed88fb129a3aa41ac897e83cb014c28585210a3a089c0f284bb09720be4199862502c61cbc01780d711c1189606e89a285f30dd42a2830907ea005400781871336267c17c81dd06b223fa17cc9ab13223a7417c41e5844607944a0819b128600544c8850b13563aa417cc4df133d079602981e50a16088c113898d1cde076c4a68903061a0be45088acf146a27144ed8a19047e0b141b78e07094e189217cc5450a860be443984d310e1240e029898d03b6089c1118e6f129a0e1c1a889031422244c1ac8a26920706b44dc890306b226fa029c50b0a8a148428e854704460bcc19684b900a6066c721898d934e06b44c640538a8a151c00680529253089c2a18273036627e2470c54304e624a218dc38306210be617c84a3094a287217cc9c9094226ea0f2cad103ca0be45088a0906360c7c50686d311c10be61898a4483cb2b545548ad106262b740f282f9133606cc4704add95522b441898add1ce2238256ec37506260c244a681db15aa2b4418985450a8e0bcc0d9899a95ab2b4418985450a8e0bcc5084ad18a86089c1398ad1064a27e2568c2271552236e2a1827311b52b3e2a1826b13f1253600a800f12992aa61898a8a85f300b417c4a458a8a151c17949eb8846313a464c8c9191a32cc0d28aee919323240d681a71551232663a81b3156d01e603c88c9148a06ac52048c9835a06d45b0407996da01e452446318c6223220e0c1c113d62a8255ac0ab0d8d2a9e683818295471b4c2604a8f8102328a53ec1a7035a2aca536ca6d188206b454749f397f227cc6284a6d8366069c54847d3853e0a843e949dd93ba29b453381a9176d29b653e81ab14a513062608ab514da2a8c2608ab514da2a9a564c2690aed2ad626081b10366069c55a4aa383562a8a30cc37705f6116a232c1570c321192563c297016d2a7e04180489517020c0234a8991be0bca543cef107c12a160188095017119ce23c84fb1326157433984b895070cb424a49478a7a35ba12ac94704a923c617588f112b519ce3398b5494fb06b40da8bae935f14fc4d74a7b8a5a14dc25c4a75809a0d8a4acc959171529c65a68c2b02222e5a536c1ad036a06cc6394a69894a2c32532c111169d28ce2858d82840328cc1004a0b9416299451f81d3148929960ea81d7154d295e14c81f494ab13ac2874a4d89da0a440fa4a4b8a5a367a521c42b082128f62ac846b1b61285e14782889417290c55281d9158d281e00a801304792816276866093fb10a42d3497d9c1226224a5c29112960714792494b802e03fc782492d89de0bc45e448a9853e27f47ad488d8846169a42cc2e3131120c61fb87b4901b151c3f2c79707921e9a3bdc7b902f21c82367c5470d9e1d261e787968e7f11cc4a446cf8a861eb230bc54f0c2d0be62a2854705f11abe1e9888689cf13fc28743ff8ac209921fec3fd0696139c28b83fe87fb0d2c20d83fc8d231554746467191de375c287461b8c363ac2158c29d1a9a0ac40dd897c80a301440fc46638a8e0a64367464782f2255a31cc00d0cc5189e27784968bcb051c14345e38e7e06fc40644c18bc6130455845e38bc606a40d28c848bc731ec0d78ca48bc316342c781288b9f151c2bd842d0b2516fe2c6859103e916ee21a88a88b573a9416580088b03152c491444180620ee20acc2a3046209f2098c44102620562265c435077d11060898158887f044c0868b44887b33e42528ca6874714ac446436990b2203415187e486b7085c0e7424b8aaa063c125430f86ea0c3a1a1c31d191a33bc0d18cb2863b0c740d881a719350c7664081ab18e90c161ec8db0854b0a946648d37094e3512152c2a51982128466542a5894a128c69c420184022cc20c6c18d1649095e007804284ab2cd45c9810f174508065cf810f172106365c6810f173105665a8810d168d04c60888c2e8247044c0888c34822b05e43e140ad804a) (ReplayFast.packedGroup 6 0x96c1e783d310f1098e71486ae84b722641e4887c84af08cc31742459b2a09145c080db14e5091606a80cf14b1090e295853904c1085e6148b19019a2fa210ac2970575083e14b828f0201081e4e7826081cf039c3e941ff872e152c46b83bf07860b744be419185d60ef40b0c53514490576294852b118d056e0df8158827f10d41dd8337099504f626987f6827313b42e7413589a622ba099c5370a52097a076c0b7090d02fe03f8262814b0cec43b407b9bee003c754406f82c6221202ec3c71085001e59c805d000e06d451c405d96522ce40038a39035a06cc5928b231cae0174590405f82de066a003c5af000e2cec02f808500de2ca410984fd00d901be042800716762ce42d7837900dd017e03d805e8107009c01f407b800e2cec6dd800d1c7501be03682191321001e59c8007093e1284598808504ad001e003805f964a1ffc3fe8b28800f001c4cd8e3916620dbc59c8dc9165e0c5c16283030c22021459085af12862c9c10381350b9a01ec4888b28800f38e4598836f167237245978317058a0c0c70984f11642001c2d784bd00be00940b1801708fe12e412d8561163a395c0b5813316522c9c596807b11c1017e2788e39097a2ce44cd80850b5e2444405405d81a220e2003c01309562cc40038b1f00ba0d941b6836701da2cda02ec05f166e01740038b1f027201bc3ff8b2480bb0294035806f164a12ac5988083163a022402e807b165215d4109820f017e2cec59385d5094e25fa052c06f164a020c58e80a501122cb409f82428273056c59440ed81da2cca037c06f02720844594807b01062c74596813f09f104e603780a504222ca403d8083163a2cb409f8089002207fa076c40906ad01be02f8b3701062c742d7837704e9017e02f8b2500222cb4076813900f62ca4108893900dd04e6596808901062c740768141014a1742076c05f164a0dac594807b047e020c58e81410022067427c819880bf020c58e897b00be2ca42558b3101da2cec253813901062c740a080a5011201bc2e8413981062c74044820f164e2cb4122837f109503b602f8b29042620240418b1d02820294044897b0ba1017e0418b1d028212ac59880a5001601ec0d48a39164217340698611166a194c0224007965a001c594805f164a020c58e824501d9001e0038b3b0b5e084c1f7800706f22cea076c0ed00f6004409c830b054e24f4593413981062c742d782aa81db01ec0038b3b00be2c940418b1d027212ac5988089002601ac10b8b2d164e091413d813d01da0c2a003c05f164a020c58e815d165201ec003415d82ba12ac598805f164a129c0418b1d041e242c593415d89562cc402f8b25094e020c58e815d12f601ba0aec083163a017c592800792f612ac598836f01062c7409c80a50b9a18447288de500be2c9425381910ffe001c0ae8b2906062c8c189803d07e628e2037c4ab1662020c58e80890b5e01bc036837706e62cdc3a08b3280bf004402f816100f634bc594416180be0d1c0088301042a08445938b2d16520584185430180be0c022cac37708d611521a3c4ab1662020c58e85af06ca0dbc59d821904e90c2e13d82a7854e2c8202fcb2d01c212ac0418b1d0b5e174c10c805f05570d9413ac62300d9017e04184ab01c2174c10c8809095a2c7409c80a50112004c00580110b5e23d44798e51068e017c6c6830b10962cdc1c282750b2a11741cf8eff033109d63cc82ab164e09d473645d38d4629ec25c8535014d15d60418b1d0b5e021c5968e89048a2c92255c3750106004c1848333066a247451c437f8ba626da1b5c2110617004448941ff8ba2058611f819c827b177402f85f902c2091470c821f0ae9020e041813d1652084459287fd0fce28e209ec7ff164a2cac129892881072cb404e8b1f013e0224008836b0616176c041838506fe04f459b408383fe2c940418b3881db03b41b383eb06ae2cca041c5af035606b45948083147104f6599813d04f617da185c013013e02841b5809d163e04ec05281ff164a20241a385af06ca01b41858b370b32021459481a914710c2e47a88f306da2cc425588fb061520262d7806f1c7d0dae04e809f002216bc59d836b00de01b41b98b3309be17de4048b2686d72cec2fb809d163e029409d81ff164a0dac7288de5106e128c59c483783fe2c9404f809d002216bc4048b271ba626da1b5c36f06d623fa2fbc5af0bee158406345f79676027458f813b03fe2c94050809f014a0224009800b002223d4479853b08f22024593828d02c209ec2fb8e1903a2137c59989a7068e176c076818507d62c8c6c28179166e13d42cd8836934f004c1b283508bef029404485f71c42176c74880ed06de0dac1f58b311b2e2cca404c1cf13a207220ffc80903fd12de25784b70a7524f613a81ce925316bc0634623810a24f2180c011033507fe0088198814b02944948b3a83f702fc3118300814b07ec00880a5039e2c9c1028b2c814b07ec0ff80130016004447a88f31dfa02940cd84b3895a12ca052c01300163bf40ff80a5133f274469f828c83ff2c941058b3b0b5e0de40ff499b810a011a4bfcde5136d1f9e0d68b388ca70c4c19d8b390ca62cba2d7c5af164a25fc51c8b3913361f9c594499b967216bc4c8c1ab164925fe4bf8b38931b24fc0e7497f8b5e06b4592497b848a2cb24aec333061d)) (q (ReplayFast.packedGroup 6 0x2cf62b08b3c969b152c5a342078466081a423c4d3108d215e269885696970e2c3c74b4789a622825a2c5a71687135c3734b4188b6051c2084b3f886214d423f844105ee23e2432c4d109ae219259ec2331bbe081e103899e943b07c450e81f4967710d405883bf005a04b42c7829919892ce6029834e966f27f43ac86ee8f1f134c26b878e888311041dd48678a96105c433479591e60efa268c79509a21f1244dc3d311351d061cb8740966b0dd42d74385930a0e140024b33815e23ca598c233130a099422689cf01860a3400889d28b8310ac2e04b2f816221da596ca37139e09924e0c19502a51d062a3857b0e811fce05788528dcf10a420d86e68cdb09bc68c43418d06356c342866d1c2e10e44e08de303760d043f949ef872e27ba595c58d0a1d219e21d8da0842b09bc10a486590ca10ec4334b298c9211ba302ce33117909fe1518d5b0c0a36e421c827f01c220d249fc93f03992c9e13281bd04c12c961198149028e267c1324b239cba0992590c53f1291282e49388528c9b0014281864d130920562a3881481ab21e402b404b8096035450545c38cae170c7574b1f82122c7622684e096330b74475490790060bda304ce870c11130e4e7812683f7177c09341418a6a14e4261408b8282022c0fd4405889a101415e44e9851e3c4444484e8889f113c29344058456241a180c4050abe263c4c28301089a040a587c50b0a4d241e6d587311e6910162238404881f01fc02c4361888e241c1b0840e873b103c1ce8ea895fb0d6c28f4af98a9a176a570c8cb08152b7611d80b291ab03fc46a4ad5888e13d2202c4e10a3a14ac293828f1bd63aac215840508151706223846e83af007c0eb815f009e170470c4883832a220a481c90301852b4614b82c091a710b44694acf860a0f642958d8694db29b46248aa1034a314255ac1c1022601e251dc29314752aa62778662925f049c4978090953b0a640f84a95876a1fa2547c1af157d0276381809d0bbe05147774a7d8a6e14b42998539097e344c53d4a718a6a0ee2475c4350781231e294852b07b6231a3a7c47d02c6125a3a5c74b0e9d138e47584e292b329c44ac45758aea0b7c3ce4a7194e2044c0868b428003043c0004a739e1e1e9a522cdb30a1d28e60488057021126461eb84310781214e6a783be8e1739b40fa46c98af614ec1cfc39f073a005a257c5351321018e012803f00c624dc6e48163095e12b438544af895e214c012803f00c628e449b44af804a00fc03189371b92058c257870a822304443644a3982c6360c0c34a3598e231ac2538c50944f0ebc6c04a1d8056061a50cc3b5016d2856147828494133a7c132435f86be22f2503cd3519c2137c69849eb82f21ca2371c429084a1b8a42fcd1f10be32ca494c09100fa24a24d3c07700e22d4a2e4c4ef134e17644b842c5884a0b8c2e482c493b714b429b84ba939322f41a882751c1d27162af89c3888e1382261c5af098526fe29f8ea6937b133426b87909377133437549b988ee1a424dbc91d0ca526c60cd8943042207ba4d3c9a7092926ae55a87a2934f22fc0bf849c8437369410d47a18d8a02ac3d04991814e35724c6c1511eb525fe6ad892a92fb2e9452781b5173525ee5d2880f17f125e629b82609153054445446c18f721b040a8877e8dd308241028c988daf1b5c0ab86e88fbb26c420547d58faa1f7249ec52d0a4a14cc29c898c8b6314dc29685330a7224fc2d8481b83b21042290c0a3020d0c0611b830081eb004407a413b8afa206a07bc48501ed000609d8000879314841e4493988d22a3a08cc227023123fe27688fe917b10b445e4929828a376a48ec0810fa1244e73f857b0c2503d600580f49037161440d4911884a2d2a485c0cf153922962a588a491ff0a547b142db83aa0b6a47ec4511d0123ee11a8ede85a70b2416983be91eb0a3c78248f3805e36f246ac0b3016e00c43be459b8286166c6ec43c98a5214dc29783c8915f02c40578d5c91330b246fa441f8b9a07e21a3c41f1e5e0d1a43ec15113d52076217881c90f313b4331485d8336250423e84969097143c72b88438fd612f241cc4fb00091a76227869c906f13b411385cd1ec5202e2ac8e4f13ae27dc10c8dd09013109446a47ff8a8a28523fece590a4d1fde2768d8e8fcf0f6423747d38a8e23f23ccc27506a11d0676186548c8314e4119823502021902357c55f04bd1a8e04f823c8ca707e40f7829106b5193622688048c930f8c1c583e483ab0f541e7885c8097012c0ea8b3e8c5f281c366462380620ed46ce80b88c23313460580d1156d182e1ec85768bf311cc16245f782de36ea2eec54f0bb714f473345d5826612ea2e9c435025a0244149811c8ba336ac4f045cd8306061c2768e988b6714dc11b823512e22892241c275090636a44de41d98202041c0a3840a8097012c0ea8bfd03b2304a2d7c6cd061115d63c784f985c61e1a272c6c301561e7a25ac4eb1cc112ae0948029024d09f6272860b04f904e614a81388813025c08143f396b20d6463243ef805219221e4c6cd06190dfe3708c5a86df10ec326436b88921eda1a3c3c710490cee25a836f0b650c2e276897885b30b641aa43038606335464b81a516350c0e53e8ac5036631f2180c98f134a02744a18264858b0b8c24442ab939e0a9e69f83fe84eb004c00780b284b7) (ReplayFast.packedGroup 6 0x17561d5853a8117022c4de45bb812a02cc01785aa8b5f196c0fa44d189ce039a256c4ad144a00cc67884d104c912b62758537095916ae24e84970a430bc445f43498a6e0d22283caeb178e035c62d44e79c5e17fc24e44d189d61d3c6dd8807030112b623e82651b762504287437f816e2f1c26684e48693341c24b40b5842206f2045c565008213ac2b08b551d3611e401983e71df6022c32188c5032a018c1a488188117159402084eb01d62d5474d8efb07ce12b401984790ac208fc54482f51196367402282c9016a0d244eb8d83121a13c4127825906fe342c6888aeb178e306c622831f011512b65aa8e9b006611e42b084eb095a190c4628195103239fc2d544ad96aa3a6c019856109d60bd446583df13d20b244eb8063069224341278a211a0d120e2af89091a7e2cc223fc55f16390f3e1e7887a88b70d2c70544598856164a221c53d040e134c2668d6f10a9061600a800f0309090e2698242808301041e0c4d3099a22721bec83506fa0aaa121c4cd116903a624180e8840f134c384413f852e10bc078808c826b1334131412787760cdc1df404196960102046c6930119010609f8127027e010441c8207048602dc14b83c1110215945a6825b02690f0673c80b7085e03d40788d60848704fc1218547052e10d44f089130d11090e020883904ea3aa41558f0b169a090c73542ab872e10b4107c81b012e1042103c13f078220e426880411316159429e8b4d07ce3bec4608687040e39e417982ab0cd61aaa103c13f078215840208207115e02c410784b9110622642dd42ab8886165a107c4fd0ba1081e10380bb085a27ba0f6cdab09ce01b2093c889055501065a5804080fb135c3714041841e010409f88390aca096c09382fb111212c45a684d108b201f40c18b4d110221946498da10ef501f6179807d004202040f6848d0d56110a22cc66f1c19049e02081271102159412d8839169a04d624681351e1e3682093c13f0782116414b842f01e2049a22cc839008219bc1c143c1870e2d4c6d584ff14890aae119898f055626921c1c56504b6054a03ec29700f90cfe20d86ee865b018479e420f8aca01041f1417595ca06cc6444041841e234c09f8839008213442a585470ac205d41c48431077e0f0429885350a720f0c2d784b90a0e20541034175841e234c41c804109a2152c0ba88eb1df6081a153c295106d083e09f8041107213442a385610a7a18e4493832d0872083c234846b054e235c59f87eb1d1612e42da84f114562d14353420f86ee0bec22c8dab072e10b47198411041e0af2196c0410c7204fc41c84d10a96151c19684311c6622f41538e8b0b6a081c1e1846e854f089c403829509da0a9c50e432d808204fc41c860502ea22240c185ff10ca3bec64981b3162505d60208174854f22e40fb4207968638320bac56507cd010641c804102ea2644469845282eb010441c838b066e235c2294153891a2d1a020c13f0082235c26e800902a60ef447585391112366c0ba898f134a39741534175827e060c1e08591077a14e429a89cb0a8e15840ba8819006a236c72c84b882eb06544418d6902e9054e02088d709ba002417282ed065a081c0a981951031081e02088d707162bb47858206808304fc2a3856106660cf419b88d309ba002419f84b902a6141c2858195102a01041d48d4f0b260a5442b40418a8e0efc29d824f00810cfe19b8993078614d41df8415060f12343d742438cba1232103c993169a17520a5c5470af60e5c29d413f827e10e43c784ad060e13ec5a684ff09e20e2c5a98453028e0e5c21684111c661df41e18e0d188a1efa09fc30709fe13f4256878f16a604fc1cb842d0f6e272209fc78f060e13fc5a985070ac21594256827308b6081c26e8009067e0984121814b0a8e148421a8871027d0cfe183878f09ba00241c5850b0a0e116c0ca85610aca12b4139820703ee0e0c27d84f10a8e273c12c84b31a9e0cfc1e18822867f0bb42b28273067e00e401286531e16189222dc5650f1e0c1c139856104be2d4452543078aca09cc3c784ad08fe15841c583870ae6211c229845b032a0e5c21681490bda098425c8237060e0ccc220801688ff1e3c1c3847e95db14d4457813e9033151c6a78efe8bab3ab4706447f8aca09cc2ea8195032e1e3c25689930ac20e2c5a98b2f14f612e4130853508fe273c0608351106a005c1768b3b1e16206419e8aed005215941398a7316e12bb62b282730f5e2f145398aed01ae3172597c9930aca1e3c1c582730baa0654256830706660cb45978f0b10312cbe59788ea8bab15842ea4b61969a0e2c4348c45026a1efc6d04b53870e22561c6806c90d321a4269887a90d3134c44a48579b36060c01a44ad8f1e0e1c256843916961e3c2b0856516a6096c1f18b610a6e0964127857316ce12e4278850b188a21a442b4b67866a039a5b0c56516a6065c256878f0ac20e3403681491d092d4e2568b4b0aca211e2b9845b0a37052428d4823968e211c511829f09a6208a59ec58f0a1d20667a2837e895b264c5a68b4b0aca096c2b5868d0bde0f8c139878f0ac22cf42568b531cda336c5b0850b19da33f45a38847053e0abc4108e3510312d8668d84b91d3a137c6884b538ac212ec0a98b518a160cd431844ad8a6e11fc7548d11169e39b42568cdb09be346a5a7c56104bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204c175852908fa3aec28f874b0b2239621d2c5090a4d0e56411838b027a0e5402083a4887f0804252818d831a10fc5328c2c874b1c2413fc54d0fdd081e411838b1046081c121848d074a1efc09e804104fe3ae2246c4eb077b10d440982eb04a214d41de88be874b208c1c5813d026a04f41ca848c860f224421d8896848704f41e04207840e0e2c4114207860e208c12181910786081c09e8ecb0749090e103813d0485081e183813d1046081c1e183c10323204c175819108fa18a475d4207840e208c18382eb1d76204c23e874b082a12323a5c4eb0e6f09440c04207840e12322dfc88b078e22c2183c3070b7d1a563fc83c70fd916fe09e866f0749167607f8eec874b010475c4307827a04d213fc6a7078e0e920acc52f01c6372451241539b923aea09ec57310460e2c785885700ae208c18387d902a6167409e84d31d9104f609e854f0ad61a14303868304fe05640df87368b3b134c2df413d8082108409e430790460e2c1c18306873b13ac2a28da687071084212879a81e32d4c078839d0f6d0ae613782b8860f208c1c585730706215c02b8307008201743a5821f128e1f3c3d743838082208c2b9838316aa13ac1778e9b10ae21841c381ed03021d3c42184f1027e1ebc29e86951ab61da4539859c8e6f1d5c3a6873690c3018403285d08b3713ac23c8a8309790dc61b8859a8fab010426987d48eaf134c3ab473789a61cda42bc823108e1f642b988570d73109421486b88d97109421486ca90af01043b488231c1a21563cb83c707161e9a423c4d30f511fbe2a787ee8e2310ac38845af8b5e07c2388c5290e2121163c080ea906f15947b0482f8556235a411c4d70f111f763ef81028b7f108441745a993862c7a28dc42b103501f66ae84ba8083146c03e80410b7e16a23cac0671ded16fe17585b30b7e3aea3a2c4790c861254462819503ed17562a284910ba9095e4e7825704c91c4629a84470fba2b5233bc2990ffd13d62a687aa87030c6c1c084f48cb7157c50489848c8300ac017812c8c4b11e44eb82c9118916fe2b9855f0a0e13842df814916a5146e03e80410cee196c28d85450af2157c24885b30a76141c2b984e10b7e028474f45bf926e099228dc07d0abe138403e85070a3611fc402451b80fa157c32d80410a8a15e433b80330ae618943528f31030213ac3498d9d0a3608cc283893d000a140439888bb08aa02042df8a570c81146e2b2851a8cb701f402084eb000a14042b98a250a6e11f4349865b0b5118962b984eb0abe15e42a289851196362434987110c4a22246e647118a6e2824340c8890fbd19de03e80410ae613ac0c5853708fa1a4c2d483870cb7141c2af838d130a01b42d5c14904c916a603e85731379141e281800483ef0ba40fb43a18866369a0fbc47905e22062045c4cd0e2101f6045838b0082022c03e81f709d610c41288565071e141c2a2864307120e842ec8693008609cc07187d30c6213ac0f18133092d141e1c484eb086209442ec8d4f0c8633c4752890c87433a946c7425180160bc412885aa83ef022c2b2804101d613ac03e843103ee0e8416e83ff9d761f7c12843a18a7a135c4dd89730e8909463218545092a14d429785290f2907de27586430ac22d5474d8479115502fe12886a480fb022c1ff8565008203ac0fb888909d6176434988cb071e0e241d0850f08c205fc32d850705ba367475988b70a9601f4430824703ea16fc148881b0b5202fa283c4eb092a14a445f82730f1511862ec89b709390e860458389071e0ffc2b2804101d607dc44484eb0bb21a4c2a288bb074205fc05e81e31bce118466885a90cee1d4c13985068cef010424a85370a5222fc2ddc0c104c90e861ff8565008203ac0fb888909d6176434985bb092d07de02084eb119617642a285650ac22d5474d84791b3a1d4c019862511be0b2475189d71b0607dc0318677123a16fc0fa881b0b0a0e84486824f07ca091233bc04116aa0b2451943ff80821594075868100fa16a41ff43bd815e132a04ec971117e1252045c08b008213ac2a283bd0cee027417588130c8614d429785291666132a3c7c22713c1027604e88a5072a1c2609a8e0c872b108421283948d4f13344584677877a02742b28041011613ac24e82eb05ce19dc07a813508a61a9c13983e314e6345a353c4eb0cee125c23e85290b661a4c1c38265018217422ddc273026512b6595822316a50ef6353808b00820bac409853509d6159404e86431d7614a425685bb077a0efc3d7841507861232256c5b3095a3a12377c29505791a9e04e81350cde0ffa349c19b1b763b8233bc4eb093a16dc4b846538ad61a3c2f987a70d761ebc3bc898d0edd0ffe4528e0c872b133444340bf817e0e543d243a5899a222a05fc8c307490276020808b09d625dc2b08e9b066211e43ec85b30a8a159404e80bf04e6038c486825f07c601bc12ac09b0142091205fc4eb12ee0bbc74d87d90b660a5c4f08889017e06043ef8e9312361d3c4d2892907fd0276020808b09d625dc2b08e9b06621f642b280b7013a09cc1f1825b0a0d0276020808b0fb215942d9888904b613ac4bb838d0fa21f6405b82ef1d3615840c0874f13ae0ffc197809d04aa1b1c3ec866f0919065e2b084ff032e12ea198c33100c6275a31cc3c70f4d017602e88448c4b13ac5128677092d) (ReplayFast.packedGroup 6 0x137c18b868289bf2b2c58184df15f51a0e5828b0d09be2b3233dcb1115a6137c58d4315938e0c52320c1c1003a01e230bcd4919ce137c6a146079a8234dc26f8ce28c03007462f45f38af610bc3ff429d88520a722eec42908361ac22e6c41b0f4916fe1cb8175059610422d8c90f1aba3bfa2d4c54d0a9616fa2d0c54b0f5d0d8637883610ec214ac2d4459b8432147a1bfc5690d0e0dfa28cc47709e61a421e9c4210bb5014645d805100d90f062e48844872b14b457e43938b22163c40042b188421c0214ec41b0d7909361e0853a838b14f42d34175872e3d1c41a41618ebe05843a4817482c305d41ea878902ea07141e9829d0ef2017412682b107860bac0b088f88563153c1e1805d1df6208417580570bb61df4767429d82ea0f543c4805d02ea0f0c1c987790a9e15a43418d5b0d0a14f439c84391c2e0a7445085a70836111c447429d8a9e14f449182b105ba14643be8d6d0f4907160ba8749072605d41ea829d078607143c484ef11e1071602e854f0f52248c16e877d0d7607143d243939e1605d214ec17507261d22126c54f0ad21a0c3008231053a09340698616872705d41ea8f0b0f12151c17e87390af60d067238008856315a4342853d08ea248c33d82dd056105d60ba875e85630e4c4ad42718042262c096417582ea01741a041758aca0ac402e827102ea15142758777072a15144fd82fc82eb0ac40ba84eb0a8a1dd41cac05d0a9e159c34286070729160e05880af117d05d62b282b10b0601742b2827102e9160e14c8435108a07b42e482eb0bb205fc3f944cd866e3aea158c7a900ba0ac41a044438d723c1a1a0c54f0ace1a1429e89fd0d750ac602e854f0ace1a1415884cd0f2d0ac602e854f0ace1a1432c898905ba181c2b282710562110c21a829909da160a158c05d0ef2153c2b386850c0e110c2a785670d0a19644ab81770d1e17cc303829909da0ac420e86831ab61e9c3b787af1c2e0d04786459782f21c5a2c1c7d30a62038c1df895b1315149676385a68a130c6457744cd80ba2022259cbe5162a035c636448d809a06fc5b44335829a0cd2221c0f7072910762bc887881ab15f406a43fd8a4a16c21e0c52d13850b361668a2681eb004c07a413b8b0604ea1a3c3c7068d0dfe29f859686df105c1b740a5804e02921bec21110b90da620d83fc867f10946c541fb9cb607ea19ac1570d7d0aae6928af70632348a05dc2ab06a201a405d837c863b01744408f0686230d6c25e430780ba176a159c0cd184d090e43583cb10fd071620e85dc82eb0f8c68c413f80c204fa09ec4250f3d03c62148425067d01760ba882300ba090c09e80410aca3d84411838d02ea017409e84ed0082159413580f10ce20f042e48813001614a401f8631026b142c28f40f190460e1c1c58175056603c409a821d06220fc4411805d05d604f4276864302ea07cc1e183070f5d04d607880410aca09ac15981751b4a04d2078c2b3104605d409e81c501e217241e041c5827a0a44411838d00821594135817507160e1c02e84ed0b5e091c0e281c316562d4c42385c910260bac12880f90c9e00fc42984531cb629cc41343118faa110a159c82300ba211c0f6c2eb1d7505d609e805d10ae0a6421a8f5d09da370a0acc4df19f504d602084cd06d2329c045c1ab19d1017609e80410aca3d8409e805d0bb2010441185c907161594135808b033a002c1c68135007e0f8c57581ad195d03c611d856a811705642ec854509da010423c8b551d362a0c6e48a7d1aae022c28584b30c61022e27680411095017609e80410aca3d841e08565008209ac411838b027a15cc02e850b10d2022c72b8e1d13b615ac246408b827a15cc2b2804104d6208c04587d5091a0cf40ba408b8a120ccc19a8aeb0366322a02ec13d0ae6208c02e808b09e213fc0f6842f01e210e45b041ed827a0174411808b104613c42b9838b14e62d82045c4ed053201042b2826b03da022c2b982b30faa33a40da8ae485672cac14c82b30b9a061c0f082390ca10ace14c864083db01040f8816b063905462a7854d0ff5022e19a806309790176411838d00ba0e1c411405d827a208c02e8889071615cc0208565026a09ac1f1837e80bb04f441182b30b92054409e82b30082208c0f685c90016022c02a838b00b90ace41182b3071601042b2827110d20f8c26983108ad7076c3284311816e26845e342b3808220dc09e41518522004c0058f251e0a070c07c806c8117208c1c5813500821da42b5868f0be60c1c04586a70f0a05442cd82b2860f01043b48823027a0e2c2b586831ab6159413585c900260c442ec819d00161c2c51185a1087a13c421c8307073e1cd45958ea908151cd62e4800b0bb20e7c00988bb01f60d44209470b8082166e266836880bb166c10e805d0f5d18e631c8f2a8b3713b439a84ff0b362cf438547358aca09ac5aa85d90332194e6e4863080bb19bc29e865300ba1f3c6b746538ed2194a0f6c5c90026002c2ec84ed052a089c403805503ea091c1ad81ed01f223d21b4c7d706d11c262928a7c8a1329ec25e816b0ca112363ea8cfc874b1cd422a43958ef21dbc38e8b490ebd090e24683c08323018418589e1028e0e9209ec823072a01042b2813d048613ac40982eb032211f475d82710e6e0ecc19e87df040f0314243413d904604f410383950782)) (q (ReplayFast.packedGroup 6 0x1740ea866f039a3ce431c41d5839a0e2c0ea41cd914a017435c882482f713d42ed41338b52176a01ac6e30bb5007e74d801f03da00d205dc5350b06132a01ac889006a007c1c982970a8a13ac0c5838d1d7616dc3ba86930a6e14a436a8265150a24a201ac01f03da02ec01a866f0a4902ee42a801e806b0e2c00fc0351df6007a01ac3930c9a00d203ac507100900d600f80351df5012e41788d70efa0b2c05d4035806a012c1c984eb1d3601d4110404b8aca03ac444801f1df6007c01a83c313c60a2c2188d9b0266019c03081cb008e11bc0a4804a8267007c01a83c313c610c46e2882f1c9a11ba01ac56505b6007e2b28035052e110c00f8227072600d4099801f000a084c0bd855f052e13ac74d85b704561a4c75d818b0daa1cf429b892904c905ee14b848300ad04ce01a856501d502362198297011900d674d801f07261514275822b006a15e42af8985070a062c1be85370266099434b8149100100d602e801f039a00d40bd856503fb0f9c68c417b89d6151415b85cf09ba00242c984151e0d00d61c9801f039a01d402e81fd02f601d4218854509d626542df8703006908860c5837d026501d615b8074839b007c11381cc83fb0aec2c7849c839b3aec0e6805d0cde098a0e6c1cd1e62007c1c98225033604cc0c541cd9b3a3cc43a981cd003e0adc2ff840f072601742a284eb08b20894083819b0d7e1b2c32d85370315073600f8393134a24947988700803f3a6c00f415f8f22234a0a0c5611a7e072c6b4893f00d6050200fc565003e0f2c444815f057d06f62a288e3092d057e1c9801f0aca37140af89e3037a26141c281cd05f611520dec15f13c607f46e2801f00ba15946cd81cd037907f633f81ca839b0f9c41741bd87ce22945ae81cc82bf0e4c326801f02be01740de817a839b17742ed41bd9b8a11ac45e417b914a0a742ed415f89d60e3c023801f00ea16142a28431132a11bc1c486f1105e1174033814917ee057c538849882bf1a0c1d781bc80eb13ac3e985cf1ece002200fc9e11112007a02dc78b1d3e097200fc9e3003d00d62f68496803f13ac2b2803507d20ab42db81cd003e25ac24e401f816e12145ae880d000e2eac5de8bc1003e057c0fe8075044217f42f4817a806b0f1c27586ef0dca126c23e89e3039a02dc01a800b00b6011434a40358dca02dc24d847b08fa366c1c78047006a005a372c6e5078f0a5c1e346e58dde25ac3a98f31071e012434a89e303991a562b283e50d291b2e35e86c68d7f152c3f7469596ba20345e08a63035e2eaa300c42907aa1b921e5c29708850e762bd839c87270e4c0b082970aca0f2c221c43503da2112123c379048d0f2e02e8e9b0726058414b83c707061a521e3c4eb0a8a154c297818a87270e4c1e386b91d363cb418343c7888618041e583c70eb60e2c3b1460188860e4c365852580ba3c1a221c05d02c20e4c74d85b7033a14942218e9b00ba15941e389e90d7e1eec1c68ebb031e1f4447f8b65009a1c82292c6bb00ba05841c986b91d7a153c2b386850d16172c1c5860f1d3613ac2a285250f56180414a88ff1b2224e43fe46018e3a13ac4dc84f114ea0b7424d85a78a52147a292c05d07261ae475e8f6b0f5d0e4e0f683930a4a3a6c02e85a70a9a3b1c2ed45258a7a0e4c02e856d0a4a1a121c9c1ed086205841c9829509de1ffc297849687270e4c5458e9b072615946eb826f11910e4e74d839281cb1e9407286ba8727058402e856504de0e4c4b5860116e50e4e0b0856504de0e4c380819d109d0e4e2ff898b07260b023c8c2750175169e3c883d10f750ac634387590d0a27f415885a690af16440fc4853828e01b23a1c3ab0e85214659189d0909b250c142484b835a3282423c55f0b75098e1318f06906f3cfc0b7482b917e1b22131caf904c5209e1a5882a904700e41f881f490430de41bb8526889f15e46d586d1089d170e2e189568c070d2c426405189da0142125c5a70c06092a34ac6951e0d0da607283688d2b1a542ed472b8a2615340a8848b02f21caa257c537095d15563f885551145203e02687509013312460380d11561021e043839090031cc46d58b2a8b37166c0d047fb84020c7c51447f9828e13823f9c63517362a4c0668bf08fdf14f44128567084a1a143438b368e9b11fc398470d8a26122a254c47309511a562a6854f0d291b7e10e8e5288131d3436f81570e1905ce142817308111cfe29f873e88130a1c3f684088dbf1d3436f47ed80ce072414247d5869621b2188ce6d06211c2e1f2866b06290c86190870b14cd0aae3ea82aa8f631ec459e47d7871e02f23eac7d515e20c7c69047d5864a0c5c57947cf873e10323dfcd1918be034c60f479b8946128465b47858af6277a3abcea908251d360a7814d10a111662bd8458891714fc245474b81ba317a39cc893114d0ace5f282b316291cde1da87528423084400146bd8d7a28a2355c10f03ad0c864bd80d714b50c5635589c706420c5239acab513b91c5e6328b0101a2308a385c80f14fd1c06275847d09351af64ac81a503191ac62188d8e8d4f1a9c25184a51a1d1a9e65584a11969082e1058abd09422b12348ce6905791a0e3418a13155e06a4641468399422a3c63c420b894629a2104c3250d05080e101820b0412337a347c67b140e1a0e18c860689c7138c4ab44df8cf6) (ReplayFast.packedGroup 6 0x1cc0ab877b071605042db4045815e02c431e8547090a159402883af03a601f41398045122623ec759863d18660ff422740458aca121431e8051075e01f41398547016210d44fd88fb0da2061c32780b1014a011203ec0af0a8e098427e842880a318f421a84850aca01441dc853100fa023c43c818280fb10d41dc8399016209cc1d1819510ed014605780b10c7a151c1d68051122623ec45780171bf212141d6863d00a2159413082730162244c05785470b62262c03e8259115909861b8808e80a3151c31e80b1015e0eb40e984850aca13f4214805083a715f4230405184e613f427f84350a8e12143238015084e073c32e806100a218b427d82610a661b4466e8c8d19de34042cb89eb03a60a7c38a465d816210d42a3803f01c61b44327caef191a06bc6774647875a02c42a388af1d4a3bfa214c08f0852109c75241cb80ae072a31ec2cb02c10e4e02083928c730c3418a42d785ae0c5c1928a9888b7106c22d46018292240a2fecf3f1b11024e06280c70016024a2f9cbf710e617cc48580d914d517ce4398a03149d17a6366838085af318c18f8a9685670b5c75440db9b26328a067c2b3019e036c53f45dd99762bd40d68d2882030bec08084b10825175e3f68103050d174e4778db48ba31fcc19089dd038206d40d580cb14dd16fe36b814f029a20fa2dbcc8d16e6337461e81d71a01097611b8dac826309744e781308b5301dc35543fb847e340466e8bcb07f630f22c1ccab06da32c22b4c0bb0929153e6dd8db48a9710ec37b45418a6a24b46a74525869e04ac22e43698f6a1b14393877313da0da2290c56116aa3a6c3128033106514761cb857b0a8e3b0c77545178792373c24a45158a4202ea289c5d3099514360cd8f3f00bd13a62a0879c89c7175c28b8b2089bb05e438f448384ea0b4a23fc2d706a911c60a384b088c308cc2d8444f9cda097a221c06700d21412214c8f3084f005471e42cb8aca109c11382cb0499109e24284258306023a207c6b5084e1db2202cb65094e2dd21e9cd25094e32f21c2c90112fe195a1b8c8070305093602e86bb085203940bb839281cb03c43d483d301ca0e141b8857d080a3b1c20d855f049a1e92202c371070a01042ed857309e90f4e35c838506e201041bf85db0a9a15cc1e94371870a039411984050d7210a402086c71d8e0a7472a83970d0a1964207899d09120dc423885610295103e16e82e112b61ada202c385072b01041e340e5870a01041ca840501ca3b1c4e2829c81cb010429e89bf0bb63c1c16e851507861df43b787a501ca18f2202c6b9137e0b8c3cb4395872a0f1c214829d0d8e1e4409f424d8a8e0e5c388824c878f3ce43d743958d723ce41e3837e870b023c0b0437f8a7a0dfc289894886e310a4361433b885e1f3a0b8c17107290c0621685be82eb10b40ba42e58af2205215cc237108d08564638570840b1f343a241ff89de11820c8c20d06e1054618b833a827f10b40ff40a585ca029205ac0b504c9023e444821500ba0c0409f8385000a2614274823f080a042c2b28579055a35a42e88191028e052440a825b07c6309c6a88c3f1a4e339404782051d2904fe02e83010aca04fc11382ca827f1014078821500ba0c040a884fb027e1974207413f8a020a5c2b2813f0571054610a80f100ba0c042028150881f0174221415180ba159416585730a3e14742a4840f08fe3b440a8440f852e04fc217844e880b085402e8301052e101414b87fc8603222410a840f084a0c0441c8ec709062be43924301842a10944e2800509e2103c2b283010e3a05e42e184e3037e0d2c3b8448382f20e4a23fc6f30e39110e2ed854f0e55109678a8425081d0ae66d582b8884b14f42b486f30d0a27f4356415182a2176a207c0f10f510c0614785730602103a1f4c3c316310f1e17187a2842b222410a43938e1a176a10ac7af072608541f48041078d0fa60208e550d0e14f41f489510e410fa60208e550d0a19641c5875d0e310f4e171879e878f395434286590c8d0e4e07887c5042a03c41c983d300820f1c21a83e908361ecc1cb813f119e17421f4c0411e710f4e02083e8872701041c9421580ba08521e3c54b07a61ee210ac2150aca0f1c4f5826f19190f1e10a80f10f8908562b28215078e152c07886f307250f1e2b28215078d103e13782ba87d33ce4212879c8797013436343c79e7210a435643939d8a3ce218ec50d05790b2e14b82b8857f0a5c3c24221853217ca099c57b072e3bfa078ce9b003f007c0f68ebb072603c400f85b7031613ac1778693070e14dc28388bf108e2252078c221003e0bbc078805d031616dc29b8529057e2204099831c857f151407a882a856322fc0a541fd9b2637b200fc2211df6159400f8273044201740fe428b88fe0a2a110c3930c9a0882145c8051e2d098e2238f16845708cc596422181e207562b2838b01d505ee0668bf481e303c40ea817b03da3bea0eac0f100ba15940f6817b03aa0f9c1cb842d11ae012c3be8441039a02ca0bdc3930c9a05ea0eac53d056215b20bdc7af00ba03c40f6817b0c023ce20bdc17b00ba21d437f41cd885a07320bdc393003e0174078818b03aa14a42b284310426193c4e7817a84270a7479c41d59d8e3ce20e6c0ff0b7d05ee139897881e30e4c0e6817b01e219ba0bdc05d02f503c64e280f0839b))) (q (q (ReplayFast.packedGroup 6 0x86e27580f108620b0c10d849485270e2c07580f105260d06017869a85270e2c075816109d603c41bd81ff00ba049403a82c5052628c414d83211cba3ada149c59105263d4a162c05d07860f1c237429389d6151466842419eda125a0ffc38b0fae054a0e3c1a7148106965af8b65034a29220b3c80f0df90236119885080eb01d4275808d1c9a112c45d87f50a1d02360b38e47001201d4444808d071611840e341678a8a01d4723800905fa2224226814700c2176404684eb0716143c221846b03fe35f4325847902fe02f40ef827305260b6c22d86431031023603a8241111201d472384eb1c9a01a4004808d088617b4287408d89d6151474d8b5507f215647a78963058a05fc31283d9049e1a9203ac075147a0234275807502ce0906226843c82cf149472684430a1d01d603a87ac811b02341c581671c8e13ac2a284690a1e39340a4846b00121342046c16712aa051c12084eb08863a6c1bd8a17011a01d41a0843908d60fe41b44167889a160c5228503100901d623480f109d601d40b382411c9a019c0348147011a388c1c580bd08ba110c230850e88bb0e2c0788dcd16aa14840198dd105ea3c8c10dc50b0c81059e275837b0ae6112c2268583071e086a03ac16100ea13ac078837b0aca15141c580eb071239340a3816709d1086e398806d000a086a21ec59513310d0627884bb08c20d042f485ed07160e241c781c71d120e241c5845d0ae601d43e3867504d60e8a0e3c4690a8a1a242758149089a0d3c0f1829103ce189c2ec8e9b087a14d405a89b1038d17b627585451b6a11a423586891c9a23740f1834e8bd312ec2a284eb068208941c5859908d611a40a484d18d2e1342230c38b1c8e002407884eb0a8a11840f18d7c88c317a40b0834f01e21594275854508d21a2403a80eb08c117a6112805d09d61514234859908d61a5c0a487be8b07112c2268daa897713c452a44ab89e61f2a03ac44d00e90f1e20a83c688c30dec3ee816688b716dc318443d861a35dc16a849a87ef3b8c57043d78f96116c3da4045808a0392000cd01187a317c66e8cef00022dca1d1c6a710bd0dee0b286f48423000c1088982832704544cb412383261a4a087c5df1cb6048c5ca810f17490d5e09484ab12290d56010802286770174491430b831e00a2162c479092a1f6c40540df81be0b140d9891085a304ac1a78ec0858714d424883be84fb25dc4fb880b0066199213dc5291b6d06fe23b84f3037d08d60bc871c8463067c2ae8002837f06fc118827c83c313042fb81dd83ba078458d81af192d07860da81b11565077667b8ae30366321a0e3c26b026f1f1c30a843d1a0102e60a38461002d027e5a0845280ef0c2c3304029989a00a455b807717620364657833d0c26011a03bc029156e184c7014029806e035c06e8611176232bc04a8077005203140618b4f00d21a82014c077006e037465785ed01ae2ec43088095013e02e409b80b7076a20d465480b304ea00a45b1835906aa32b209bc069012a00dc54a8ca912ce031435783a30f6e04dc73c8d5f16c60d641ab8cac826f32c43c483d714e502e601b85e8813f00dc4e7861080ef00dc06e8caf0bda035c5d88611012a01dc29c852d0a6e027c5b181c7046608d46538a95195207740f08cab0b0632c409b80770171078604a89b3136a273c61b810f06b232b4168837b11e612ec63a835b03ae32620eec095152a32a401b831312ce0fd41ac8cac838f00dc06b8bb11cb6184205cc647194e0d6433c8cad1c26238470a8c99041a216c65a409f806e037465785ed01ae2ec43088077013e396c0a28c37194e019c0148cb1026e0254119823519e202cc05c82c306760ed40e38c990dd209ec40f83f7195a0b44655858312ce25120e3c1c703ba0784427409f8c22027c06145ed989a17b455b4647952a32a2309c085156e313403085e88bdb184406b8ea1176117a630880d70c5a2ec22dbc74f1aa9165e49a89330b2516066b487b08aa7157c5048e1a8a630e7c600801682232b4c5468111149113fe5d68a67034a2eda274c6130b25137635b80ab0f0d118629a8537014d113e2768a9c885314fc27443fd8af217a21f4c43913090f2e006869884db159402082cb04d90ebe1f58452822b0454393437f87ce204c1f1437188f215644628dd100d608641848e4e84fb0a8c13e422b89d60a442ec855b0d2608aa0fbc5610a8a15f40fb82330d490d760bf894a852733b467e8cdb16de316c0008c3a82fb05fc0be801684c709a42ad8272816b14a429b80b50bd909865728ca7035a340212cc00707961ca20e9cefd051906562a280111b121c4c2b1416785362a9c146414182ce1a8a09fc13f02822c2c0d58abc828306d40d48cc6827f33cc56d81ad193d04b656f812d036a06b464e412d95ae06ac55c410b944a11ec75440a586ce3852011c12d0252025c011407d8ef6055c2cb877e808b017431e856100890146019802d05010116022805100fa029416e856d0d0a19644c440a580a20a642768045086a151c7a683be80fb0a6420e84ed0a8e0f0c1ae88eb0a620b742a98581113501460228051090a01f4210841b0ef613741cb813f06d6098c4f5407d86fe0fa47834051890a060c047856504e63232022c63d02161594022858505320a4c14b811b023e09cc24281830a8e32345b98c5f0b2e) (ReplayFast.packedGroup 6 0x258c1fc855907b21894465827d1b3a093c00485b0809b00041c5807500f22b3c026808908de10cc02c4089871613ac18781ff05fe1514668803b0a8a0e2c275800103fe0c3c17f8079159e232c026801d011215bc29d8f310482062c04a824f0302078c09f409589d600ec1208545071600040ff830f05fe01e4567804d003a02242b782f510060a3c6db408983fe315c06b8ae680f300741c580750c461cea026c1ff00020e2c187801d159e297c79884eb0d2606b45d9403b803a35e400081ff071601d42a2852f0a6e14a423d847d08f212446d183c90d4a136c3998d9d005a00ec06189cf018a019c39689d31c36094c221804d0402181c02c800714be2ea45c88bcf1776269c0eb405989ba133c272404d809a01642728a3501ae19ea02cc00714ce2e945d68b9517a616a45df404d89d6013425284e500f20254528404d831a013427286eb063e294a026c4a104162ee418f84dc807700ec00e80011b460e2c23d873308f20f24248847d03fe13ac190804d00b201e404b84a50111025e1a58890812b069c044c69314a501e627581b3035a1a4c5d3405994be17ec5cf404d83fe11e41c583c9009a016454c80cb14ed016606b817a809b0e2c0ff8001003a12446d1847b0e660c8402680d7019a06cc5f7404d89d60e2c0ff800108fa11e400e8da308f61ccc190804d094a128402a80cb0d262a4202aca811b7629ba026c001071614a400e8da30a8a14bc29b86a5005a367423d873308f213ac27284330eee16d4472872d02122c7c1c7806708863c2201dc001071614a426d801d1b46151429785370d4a367423d873308f20f24248847d1af207fc03a84eb009a00ec190404d805a1c1c06189cf018a1cb470d825308860a942728bdf17a206445f1403b807606b40d9869318ed00ee54d8a61019629e200ec00100ea386c01d84eb0a8a000424e8b55092a14a426d838b1b6214bc668801d0a1e11b41c48da305b214dc0ff84430a0a0864026826504ae030c04a800b125e015426e89dc80ab277401e84e5099e2c42026c00109d612542948db108da14bc2a2804d0fee36da026c4eb093a15140008b55092a14a426d8db10a5e334400e850f0886031c1c48505043211f40ff86290ba100ee2758545000212745aa84950a52136c6d8852f19a200742368da30a6a07fc01d8e8314362b1c10887df018a174201dc4eb0a8a000424e8b55092a14a426d838b1b6214bc668801d0a1e11b46d1847d061e07fc03a803b05fa07ac0ef817f0d2636dc70d8443117e095c04480b700f204fc0e089dd025a0d9c03980d709ca13742678110807713ac24e87df09d61514000849d16aa125429484db071e36c42978cd1003a143c23e853709d61a4c6db874d088626a200ec5290a5e14d40f182b70fbe0d3c6db80c30169000600081ff071601d42758ee3003a10cc0758845052e0a644c2846f04e601345748c59007603443118c19093a125404a802f117d0136422829909d61f5401d8623092a11ec05d870a8077121c2ef892f01221cb478f401d80023c642758ee300020e2c00e87a105b6016200ec1ff09d63b8c04b8a9b15d20d1401d838f00020e2c2a284310c8609443358055160a291c026831715f60074139404d8dda053402688410d621d1a04bc03b09d63b8c000838b012e0374321866b18ce043e18f878881bb02dc3d08ba0812f01d41c58001007613ac77180d701ba1e4c192831f00b210c4321846f0cd634ac39b8bd480b302dc1f28bdc8077084c01d84eb1dc6025c087838f0002222402c816716ed084e139803a812f00ec0ff812509d6151404b81ff04262a84000812509d615140a0814d0c06086c53380b707de1ac40b38a4884372a84054810d064239745464213800200ec0ff8075042602a406b832118de043c72e88311869084e01d810f04262e9403a80b707de10c42378a1907e5084e000803b03fe04941c780dd021e084c218846d016e2f92109c141029a180c27585451462265414a814100b21604413834b091a1d520a0c34b0e09043e0ff812509d6151404bc3a104e500ee0ff84eb1dc60e2c03a8aef18be3454456874b01ae34645e586230076025424e84950176246a01dc0b707de10c45b9846f0c460d64684400183fe13ac2a280f100ba049401d82fd02fe22241398aef0c96041c5e580b701661f4c04b81e303be0002083c0d718bd00ee03a8107007626140b0403b83fe03c42a284eb00ba04941d08e23020e01d44c2837b071613842948549092a0b743fe859108de28641e183e50ace084c342868b0c1e171c0a08e5d021e0ca401d832a821f01743738363021e1ada0a0c141020d084e5d2801d000d050603a898503fe017413788ac820f03c41c580eb0682041c1098f1d05260e2c0ff805d024a03c403a83210282086c23784b3082a3ce4121421b81d601741e187ee828313ac2a28431058611bc4ca849502821d0a109c10701e20e2c0758e2300ba01d45aa821b086211bc31182130fbe09bc0628c5f0196307a109c05d0426096201dc03b01ae2d646378c5318c230d4087836d13b1086e275847904822d5407881318716372a083c38b01d603c40ff8075058a0d04083805d07ca12ca083c38b01e207fc02e812501d60a4c1a084eb06f626941568e230a8a10c4161824103021f7c0b181070436143c34b813107f5)) (q (ReplayFast.packedGroup 6 0x343213ec00105221e040ea817a84f70a3c553828484eb0b8427c42598722328c722425787c20c52128c3d9006d09362ec84eb0a220d6c111850e848f176427586930129090e2c882bc846b023c444818284370c14131860a8427359405b41a9842606a40da8ccc8427212c67a4211835a06d42858c08841f3624474420595862c2c2538b1a83ff1f1c18587f083fb156c4c28b251c0907ce1bb885283d709cc0d2c0b7081206920efc791016d04c60988dcc83bb03ac36341d78082075a0edc001086d075e022856c83ab28dc2018984838f00043d340f581ea0f020dfc05d0f4e10847858f06836f1eac3d7871d037e1dba0d9cebf030d069e3d383350db106963d08b9c832319143de415d934205e440640d99a76330c0d68b06818b1a0406240d38ef6053c69e40cf834a033c51f81ad16b5033e0d981c681270c0c6eb81dc811302dc03cc039004500de1fc80791b7e033c01b862b1b8e03142f98191030500de3d58dbf00f200dc1e5819d0112033c049875f031e23fc3d4823501a6283c63c40379b7e01e404480cf012617cc01b88ff01a5024e2ef8e5b018a024c008819d0d7a1aea067cdb10a52062c6df88890fbe03140678db10a5201e410a80b7144a37242f940d38ebe1eac38e81b70f51022603c891d0072033c03c8dbf07de07cc0098088819f1e243d584cf1b7e00f4069875f031e266c0548dbf01b2067400880c5019d036655f80d91521034e3c4803d0f56133c03c8dbf1336034c1e5819d1586063c3af40d3807a133c533407980f20fe43d540bb846a1ea203cc49f1b7e1d7c4cc87af01a619c405d84eb0e3a01e43d440d393321ebc6d88dbf0ebe063c069876f054632f465c84cf09921e243d4800102ba1f92069cdb10a5214b46df875f031e285439185df01e6034c26784c90f121ea451284b512e1034e6668c0f01a627ca0cacdc71235003e005800f06a2206a0c8c039004a0a9a0c6c483061101167858045031905ee2af8291146e24244c2814703fa147a022c63d0e9205ec02e85db072615340bb80450f5505ee3a48f0b02f6063600087a882f70f0c2e6877d05ba3c2c02185a1067505ce0b9817b189606c4628417b834e068c62a4173988631040d58c4882cf088c281850e82bf03d414d4153950e36c2083c1071e6500ce16b8032826709ec24a4131955213bc48d87e9093504b624089c0824709fc2aa41198a6e05ca08bc561040904462a38132820f0dc46e684ef0c8609f2070c4eb16aa3a6c40582c906e1037632880bf83b6091c28740bb9b4a352c08c409787620bca04ac5070b920ae45a94079899237742de851880eb13ac1de80ea80b3156c2b8405587f213ac5aa880b065e0b241b889f68087111c70d80430b82111c1c583e5117a38cc469404d880a2de2021c0431386111c215852b081609d475440439386010c295836b0fe9010e2238526806b1e8412689a0806731ac6328319154100061c5800109d600ec772842b006a15140198013001e190c40d863b1dce3732019c0011dca10ac275803b081600cc235838f009a11141848a430bbe010c3c483150e6617ca026c0bd02a5010e01a8001085613ac01d8ee5081611ac521804b11aa0eea019c4eb000200ec019842b0a8a26542bd87f7006a102c28d800b0fbe015431d4033800210ac275803b006a15140198ee7071e3b8c2058a430a36083c23587030016010c2f9403389d6000401d857b00663a6c553890c806713ac000803b006a00cc2158ee30816290c23580e1009a14a42ad84970482125416e80590152235c6e540598ea2045c37e404d89d60004215803b1dc6102c2248805024611ac01a804d00b2012c119827304bd016602684eb006a0004215803b0a8a116477183f7148611244028123053603fc389404d800210ac2758058806b13ac000842b006a01341c580eb0ab601666d8830508d60fda026c54509d600d40008459052e08841c5838901d61bc401d876108d62b2201dc397119500d6275800101ea151411087770856111c1c4836080671514275800108b200cc14b8161138a0754019c0f1000210ac2758033092a1c4423d853516aa00ec02e8ea9081622941c5838f08d602f431c8034806700ec02e8565016e00cc4448dc904e62f2c0838aee806703c40198131007703c40008ec3072e00ec4a682750f2202cc07f81748077159401d800101e23b0c1cb854509d611642bd830105d201342248059051e0a0c07f8161002e16c40b1819480b30004026805588d6012a026c605000100ee000844706be22f4719815e803b1f1c71883d680030e2c03a84eb000200746bc803b0482015402684310fcd01560048058809b13ac00e838b1e621a4c02a8d79017601340ff80790f120c7c5308a53094a025a02ac38b000200746bc84eb00760904798800900b21a4c1c58001003a13ac01d824103fe35e42a280950012016405d804d0f120c7c79880bf094a128450f8054812b002404a40bf8716000400e84eb0076090402c8f310316139421988e5030102ee275803b0482007400081ff071615140928079159e0c8404acd9d018a23dc2ad80be811303142f9404d89d600ec120801d000207fc1c5804d024a0164187807918d62c2c06b8bda80b313ac2a2896307f215641ec86250d4a093c13e404d89d600ec1208001003a35e41c58545009a) (ReplayFast.packedGroup 6 0x430c401d911213bc00e84971dae023404980ad0c4a14b42ac856104d615ac32940ad803a023404984ef092e07fc14888890002145c0568161019e190c06e80bf050a14b46db40dd84d60f7c4f488290f8d033e14884ef0482125c05f8f24815b08cc277801d092e07fc06e409385221764049819d04662132049c4ef04823b5c148809302d60a1479282c90e11024e27782411dae17640fb408d803a3b5c17384ef04820a447828f250b92070c07c8b52803b07fc277853708f2194405f852908f603cc2be854508f214d429b86510386024c02f808d13a2172407f81ff03da064400e40938a6e11e407981c7111214a423d857d0a8a14d432881c300be0234056822b1b6d00663d5878914da0de404980cf099e068427f8113003102364448161011a0d7407840ad91120a442ec800109de02b40bf849d05e200b442489e903f2087443e86fc815b0a444318265015903ce29b89d10a5207fc00080f30b92145446c80ea807f11e4294800109de36c41048dfb07623aec0bf80bf007d08260008215086d00fe032803f0a5236c42a284790a6a01ac02f8001111211ec6fd830d076208341bc84df0d1e08240d6831f197d08363c685bf13c907fe12181ff0a6e14a43f184e105220004106424383fe151477385370a52274420184e083ff09f427781670bb2066476b81ff09f6210a0ffc4ef04fa059c2ec81991112387c0ff42119b4a07fe135816103fd083e3e387cb0aa21e9c36287830ee612ac45441d98abe0762106c5e508a9076e2288984835315940d481c580ba011478341a980021e9c1c184230d86012c03a40f5885e0a6407a4143883a012a038c4e5016e254a027c6d30381013620e82471bf500662858bcd010e2414026820503a20d940a1801900e2013c2dc85f512da083466a41a18f360f4a0c8c2910afa076c502411b80020f8206cc9650056222413440ad84d607fa015c02b0096000405685571b620cdc71240ad8322046c1c3802b0ae6115c05e80ad0342000402581c500ba1f1c12d80d9094212946678abf0a1606a20fecc0d14de12841088c10838b096c336411b8096046c00089e907be071402e8792838b00ac05681a10096071208dc573017a012c00083131c4a27a41ef826f023634620e2cf4107d9046e02e84cf0f8d02ce398851e805715cc275849d1b9a12542948381015a012c00080b3005501be1d284e0805701bc275849d092a1f7c45f802b0a8a14d429482830002046c51c87f90121046e08d84eb093a000424a85290fbe22fc01585450a6a0a0c3f180ad034207f208dc00100de0714275849d092a14a42a28535050602b40d08b5309c2052428f850b0ba101be2b984eb093a373424a852907021f7c45f802b0a8a14d414187e3015a0684025800100de0afc059811b03fb021c39a86b681670c4c12b406f89d6125429487e30de215cc05e806f1c3e02ca056c4eb1b92125429485790a8a127424a8535015907363698db0817b012c27580010a0e07346fd81a106922d4c15c8552809302f4024849883b316ac4c241cd8002012c12d81cd00021ef40258e310706057a0e6c00100960e0c022811109ea38320d0c4eb0e9e15cc34941918002012c1f1415f87d21912037ce1f04d6058402584eb000219c43e3811b0a5614a451284570746168c037411b8a3e1384281845116a502ce025800107be27a4059805d1ea502ce000804b09c210e44f48e3107060642037c76103d5012e275815f039a01bc0f6850f0a06204c29b85350f9a068402585790a8a1f7c49b8283015a09cc12f820680df068402584eb0002190c75481d9085a0e5c2e7841107ce0e5c216877d08820eec037811b016507660af800101b613820e6c15f026901fe33e807f0daa12720d0c9d502be068400084eb03b212740c5847d0c86186c17884350a6215c40e641d982be15140ec82f11de20a4a0ecc4eb0ad106860af84eb0ae200040d085cf13aa07366a980611c0906860af804b0af20a6c0d08ef103b2062c1788001117e07340fe8e1e83b3151410741a182be16442758545092a127429a8283058505d618f831715fd057e025855f02c214a42758497019315742ab855f04d636940ff406f839a057a025c24305d6012c29480c900dd052e0ba8ea90fbe0762064c4eb04a901be275804b0a52125c2af800104860bac2ab82f103021f7c17282fb01920f2c1f3826f0489012e121806f09d60b9417485790a8a15cc152842d02ea1a744ca8ea90e06076407d8dab0296012c00880a30a1e12442818b2703422a8a152c24305d60004275806f05d20bc42bc85450a3e13842808d9308aa354c0a48a9f0526062c23e80b9076e0ed434b80e680df0bac27585790a8a14d429c8ef100760e6c166849700de196c6e4863f04de121a0a5c2e902ea10b40a5869d01463bd40ec4283805e0a4a121c4eb0506142c12183fe852715e477542838b4e28920e2c06700d6140c4af411188f20714409867308f207140788561008200042758b550f4e3bec32182410c4a04440318f0f08a604946a38d1d049e175212ace2f0bfe126a0e2c67300020e0c1ca40a183ae0714342409d88f2289417382ef19e215842a2847904aa04b474d833101c62434249809d0142026c24342558ac2151423c832f1d360cc407182e705de33c4486825500de097a13fcd090a12)))) (q (q (q (ReplayFast.packedGroup 6 0x286c2738037002e136c294818b092a1f7c02640998132024c00080371dca22f400b84eb0032286c2738f5d102a01fc02a830f0692089401585450d2e0ecc1d8849d1c6e031450a82fb064204143fd803f02ea016a04cc093023600da04ac20b0409024e041808b8032005c275808b06fa1d3c29089771d360bbc0c0408b8106156c00b84eb069200641a7808b0fbe26a2045c0830ab636c400c8017025600042668086810713ac0998019002e04ac00082690aee0cdc043405b9612205c612404d952a081a01fc6f90a961bfa00cc019007700dc4c04019802e00ac275850f0a8a1b4c00c8337093a2d5424a8dcd0fbe14d4297852902d2110c47980c30d26174200cc03b002e148400c403b80aa006600b802b09d6143c1bc80010131005e01d852909b6222400c84790002071c0418269009a3c3c01d852f003219dc00e84eb049a0a6400b850b03ea19a402d85291b621b4c2ec84790d262b044f289dd01ae2c5a00bc03b08f214a46d884ef003214bc44484db04d2007414c8001002e00fc1f088e50bb21a4c29b85bb095900660008889007614bc2948db1007e020c21b84ef0cc2016c36985d908f21a4c04582290446078c0f3849d0fd60cdc50c8dfb00320e42045c03b0a5236c427786d30bb211e434981c1038e2224387403f807614bc2948db10da6176427784790d2622240008aa9007e08a40d381c0807f022c041803b0a6e1514294852f00b611fc44484db04d22aa410a800109de354c1c8825903c600fc518408b807614bc5548083003a085400082fb020a22242948db10da609342ec84ef08f21a4c24e891d076a07bc114850b04b21af453683030dc213cc36e408389de0884041803b0a5e151400e824d1c8214a423c85351112016c04a8703016a36da041c03b0a5e14a429b85350a8a164404182b3081500ee04584ef092e00ec0f18ed70b0a2224049809b048200042a2855b1bf614ec3218cf08137143c1bc800101c2387c04cc67f0a09024e000852b02a5022e76b8889135900ee76b80010132022c27788891dae00740498099013600ec6db8337123d00ee2bd82410002151401d88df1b3a0bd440185570201026e04c8093000210dc2778f5d0cc1026627786430b9e02647ab866081333b5c1d88db11112247a049c4ef04823b5c2ec8dc90126190c10a8877155210d43118249098609dc0658278812700044448ed7012609a42bb83371e85024e0008ed70117156c6fd83371b61005e23d85d909de05f400b80510939018e031804900df016c4c24063803a2224000820f0092016c44484ef04e6158408889931d362d54000809d0c4a03ac03180e3022e0692024c05b003a176444484ef02c209ac0248e6d033a16dc5aa89930c2a38cc66c81591a050126049817f11120074135816100b6176400084ef0a8a026430a8cff0e7203d41cf806f013605f402483871dca104c20580fb0b2222ec126838d0b5d012623c888904d6022c0248260811709ac68080290452022a04dc643034901be30a89f1026e158c317806e8133222402d89930422024a04ac7571cc6104a049c889003a09ac0b0805b0bb23a6c313819d0a5211ec270806f80521f1c30a81371a020c6c2518d0280b7007404a8149028e01bc041805b000213bc229857b01263bcc3198401011a17240ef80a68127000403784530af600742ec809500ce073c0a4808300b610e444484ef01ea02640b080450222066c13285291dae24740fa816100021514344841501250266000806f08a6025407a8889003a176403381cf0106016c10785d909de151423c8b5504821b2448e87eb0ac207d40cc8b56812b01bc00084b08127075c34685ef08c61e9a037c673003a093404184ef00de024c31381f10a521f8c45d409380de020c3c084ef02ce024c5a98938812701bc0008093012a0ddc22a409581061e042bc805b11121514200853b0abe155c108409389de00741268083013207d2037c01d0bb213bc349824d01061e0402d888900d211440a481d902c2024c04a81f500de0266294813480df17642bc88890002151476b80c9110a14ec04d854100de10da04ac781111213bc3348e1f04d6208c2434093829201842ec84ef0c4e1274140847b00a21f4409080b88107007400084ef0b220a6412680830c4e127429a85290126247409a81ee81270ddc719809e8107000427781e30a1e0ddc049847919a63b94277809308f2020c2ec869300b614a4444853500020a642c8801d01b61044381826501b20842049c4ef03c60ddc28785910b0a016c00085451dae38cc049853b0b46027a049c4ef03c61fac44483770a1e05fc2c2805b0bb200042a2852b0a820e7c44284530f2a115427d819b01060ae40b080d901b9016e02d84ef0a6e125c1bb85390002164476b8e33013e15cc14c801d0106024c29c82371036036a049c5d90a72000411e80a30822036a041c5d909de059c0cd8889012a387c108405b810615cc277852d0bb214dc0b3819b003a05c41208497111200042a28093104602b404c8cf100b6190c6fd8272813314dc0008269047a036404c837f048902b62ec84ef02ce15cc0cd8889012a387c2e4826b0132121a041c4ef0a6e090476b8889000215141968083012602b413482730b6633c43218dfa815b14dc29684db00020dfc07340938a6e14b42998600811b) (ReplayFast.packedGroup 6 0x3d200fc0fb00f203e400f80f105d602840208565051e03cc2ce88d31d86158c56e82b081e70284147807901f2007c07882eb09d628941a4811901e503ee03c80f90fb2007a07cc0e10706071207acf1d060d03ce3ef852908fa0b0c28e85910bad02860b0856501c201e407980a100ea0e0a079c16101db038476380a081c3000403cc0e10f5101ce0eb868700f10106039855f0a0e0a2c02087a681d7076c0364041808201ca074c8d30f49039e20587a481cb20d43d240e1837e18f40eb86850cb20e2c3ae878881bb0c5c18f8abb03562b6206dc3dd006d00460088a0a81b3155c4cc846b09c1035e00382f2819f001c0c140cd8b1a215a03ac14300e9016e51d87a48033006402d40cb803203a2064c019120d031600c8230818700640f040c180320ff205fc019166902e600c85fc816b006412e405f8032017a056c0190fed029e00c850c814b006432a409f8032207204ec01905f9026e00c84b681330064437409580323a8a049c01902dd000e00c8002811f0064344408d80320b3a044c0191b11017600c859280ab006429d40538a7e15fa025c24f1495011631680c307360efa012c78904fe008e1ba818c803f0584012801f004600942b2804900ba007c02a878900020f5429e8f1d0ace1a1434585cb0f4e06a444680eb03ba1464359401f804a1594029804b01d6000400f8e9b16aa1f7c0c481630ed2011442184fd1dea0e4419688bd053a383200fc02509d6014c0258565003e05841bd8f1d01d600043c4827b002e3ab470683d10f4d014e01285650091009631e8024809b006475f8654804b1d9401287890596014c26b84250032013416587c51caa1a1c14a84ed08b21e9403cc53d0eb1014e02687c509ae1e9c1e8842510ce1e9409c879d05be0d1a020c421014100fe00c8ee68073018c025403582f206e2012c23f02c1008e5aa8e9b11123d0200cc09f007e15142c58587003200940c1872f02ca208a00cc041007e0cf401a80190152008c04c85430a8e1e8412d803f0a8600e42da82728033008c01f80190a8a162c2a185871346045401c81f8806b00fc2c4858b0a8e02242c380190b1600d40fc80230a8a150c0464041804600fc00c85890a8a162c2a185470b0e38bc010835503f21e8404d808c8047151c02a84f1004610e40298041098a01e44d540418132150c020826e80a7014c01f85890b16151c717835501c9014e047809900f2026c49885450a8e014c03c809b0b12162c2c38596811f0cf401f4023804601e62a3803f0b12162c03c4035807200fa011c08f007e024c04d833d0046151c2a285430069008e2c485450b16150c2a385871262165c26980228127023c01f808506f20e42047c03f0b121b4c237403f812a027404785450a8e0bcc3c48093007d02762a185470c920be404780190139027e00c85870a1d02764f381b51459026e2a380b681331b3c2a185470c9227d204ac5430a8e1922047c5430a8e1b3c32488e680a709b41e74019811e00642a28543151623b402e805303060454468408f8a8e00642a282f3011d024e19383231421023e00c87890a86151c16d83e5007f28341928a2c80471f8444f40198046006402e89f880330064011854304de01044c380930b12162c2c380c30c5a002c2cb8d9901ae23b200cc547004601542a185890b16161c2918b39011e09bc0208987003202dc2cb8093028a05244b4840d145e0434594803e8033150c1378041130e16242c58547003235940a280938126253a00ccb390a8a0062047c58b0575008e04c85430b1215142c5854700a6060c0478115012a2344154808900461e84490409592de150c13785890b16151c06b80951242051406082128133150c2a2809900a6045204cc0530a8a060c0f2822516a502562a2854701ae034448c81951275024e2c4858b0b0e034406588ed1ce6165a047c5450a86060c0c9408d822a2482045c34b0459020e495838513fe1aa40d1861d095101fe6428a8b15610156039853d00fe0e0c02a407f8c9a01ca038c0710abe01ce026816080e3155c3d6405b8af220dc2cd404d9112013202ace6503ad013601582348033371c0474017885a0e5c6e6814a800f001c50d808a800f13ac0268083006e0cdc02a80170056000400c84b10886114c41e810b099a0dec09783330a8a0afc6cd8215016e20ec33883130aca1214190805b00e2139426c80070cce1834039861f00fe06b41018a5f014a298203fcbb5058e2eca02dc321012a06b40fe80d1019a2e62026c0170056023400cc09314360064062809a803300642758093009a085400b807f00b6026404d83f1016e00ac0008545013a03b4539857b0d2d02761a686971401026e0268093099a00da04cc297078a06f202dc01709d60d24049804d0032164404c8dab00b6082404d80fd050d026e0498a1b00aa005c01581b70ebd016e04c80930032005c02680371436015401584cd1b5604bc6e68333042a1f7c48d83f109d619c40008383078608942a282bf03960d4428287a714e61ebc4f2805b0c2e241410b87a502aa1e7c27b815112c102661c3804d8126006404c82b709d600040268a1b002e00ac3ad834909ce00dc112854500aa0f8433885cf1eba1e3434b85dd07621ebc71b82a3142a1daa04cc0190126286c026875b044a258c0cf830b0f55013604c84eb0126)) (q (ReplayFast.packedGroup 6 0x3a2c17b813b01190046472844f1cfe021a001c0e1005a005c2ac87eb002201ac1bc8e4b097a14bc0014011804e002c0168435002e00c46ae88af024e0042018c0e1005a005c2ac84b9097e08640cc80151d4a024a016cef101c1009e07080170ab215c407080170ab20c140028db11de20ec47198027007211c402f402781c2005c2ac8305004e0bec49385ac804f038400b8559060a0bec07080170ab20c1400283af1b9238cc00d87eb12c6002c01382f70192012c046402781c2005c2ac8305000a0ebc6d88dc91c66006c3f583b51de224740058027018e12bc02a823b00e1009e04a82f68017038400b8559060a002c1768027006200b417d80050fd612c47788e3300be01d42d6806f00ae1bea03ac00b0e5a035402140718b5a1aec037ca29021e080202fc02f01cd005e03780fd00be01bc07e82eb0992005a037c06f00db017c036406f866e15c401b891e80db015c00387c080cf094410d406386321e2201ec03d0f11017e267878880af13543c44051862e1e22027c3250f1101361e6878880930fac1a9404387d6042201cc4110f4900ce21787a4805f10b43d2402b8af61e92006c00d00a100762c7858d06ad00662ad81cc801f0b843c44005803201242af801d1b62286c003800f0a0e15cc021802b000a37bc0c18937005e1b0402740058056013401c80190092157c00e84db1b62286c003800f000a141c2b980430af2130402f894304a605b401780c1014e01641d583ad0f1200cc15583210c6a015c26782af0bc5015e01e807d1549013601c80190092157c00e84db1b62286c003800f0a0e15cc02185790d8205cc02f854f02da0f2c060897d134201641d5804180661e2201cc0190092157c0e6801c805700ac02187a6805f0064024801d0abe003c2768007000a15e414c841d089e02e450e402b8a7e0064024855f003a36c41e180050f4a105c0af401d800a1e9402187a7082e00ac00c80f9003a005c1a58e268057007400b800f000a1e9402184ed0a1e13c43d38417069626ba00ec019009201bc05e400f803201242af8134800b006400e80050056142c007402b8092001c05e82210071003e00c8049003a157c2bc8573016a10b41cb869d005621e440d800f0196383a015c0190092157c00e87410056001427883970ae615e404280c2800b006400280488057157c34e850701d5007600c8049003a001c05e822100c5007600c80490abe141c2b98043130a11445a980b3010a1e2418782f304ad00662b980430af2007400c802b0abe141c05e8233130a267c02b8b250142101c02f402b803a15cc0158f49033d00ae00e85731a9614b4015858f050900ae00e85730ce1006600e857909da059c00c852b0abe031200cc01909da059c148801d0ae6147c020850b1a9634cc0f84019807e00742b98043085e0354038817b003100762b9804300da00ac148801d005e3d2c04f80d501de1e3c117852d046610a4144851f037613c470f80fd002e11dc09180f50c423aba017c02b052201b4021802f05f6013428581350a4e14b42f2404d807e0a442768415003a01842b9850f0b5e13c40dd80671c360132033c4f10ae6168c2b8804d81fa39f423b882c805f010c036802b007e01c42708451086d00ae036802b1c36025c2ab8b2509b6278c134402b805615cc0368097014601d404485910086015c47e80f1019a168c592812300c2019c0f984390f4a03f423b8579002e39f407d84c11022388c0c2828d0702074c29c822f005e013407a8dff0d3e10fc07f40cd80e21382044c0670112204426040a380c2019c2938b3d03e636ba04bc06d0a16149c28f852d00c2019c04b407580da018403380750a16147c293852d012f07cc1468e1105a101d603a85571b6220f470d408980ce36bc0a38dea80eb01b40218067011216446d7814700ea37aa044c2fb067a0ce402b89e300c2019c03a807109c207cc14685390772040203ac9e300ce20440e4823903b209ac1a1406d80da01c47a4406d8ae6010c5a98789011201b427681ff007e028c6a9850f010202142788a4d019a06ec0bb807501fa005c26385c280eb05dc3c485730086155c6d88e1b0cea036404b807481b3010c04f8e0480eb00cc36080750b85028e2cc8b0e8113278c4108daa80db01b404489d5000e060c26040a18206356405180a08113010c02b8b530f1215cc07e802b01da005c26380fb1bfd01b6042882100d90126024855709b6022413440a19b520152044c049111236d42858007030600dc2b985d3154501e604481b280eb037409f404980ea012401540758ae603f473e810b01f6222406c807500f2092c050410b802e15cc07e847300861e9c21084c9091503660218579070621e4076404380861e9406c834b08360e2c2b980fd0002005c4ba8788816b0e6c05a410589da107a00bc0170f85040600b81ea80c7005c03140ff802e050207ec0170f8d03ee00b811481f3005c45940f5802e3be2079c0170f4103c600b8eda81db005c76640e1802e1eb2050c0170f0501e600b877280eb005c3b34073898e1e22020c55f130a2c942b982330af20a444e881ff007e1b6c0ea80b5020500e600b8038803f0e5c3d2401781f2028403c8017086a0e7400f401781da005a00fc7a500e6005e050888900f203e42b2807500f203e407880fb0082038400f80171d5a) (ReplayFast.packedGroup 5 0x38203bc0010e1d01d62f380e080e703840008db680e33d3c070406f9b620382036c55b01c101ae2ac80e080d30f6407040679ea20382032c0010ef1018e47b80e0804b01a4032806b06ee009202cc57701c101462ff898b01d100de00287ae800f0384013803700a23b1c00387ab0f521324007405180ce038201bc00101c2009c4b183f907860f641348ec70f4e069c00c8917007a2332013c0e100b203841ed8577001b0004134400b8aa21eaa000c0e10002036c3d3800d070600dc1e18797000a001c50d87af0f523d743af82e300161aec0458033015a1c7407b80bb004e1dba005c0ab029e002a027c0730bf10006070800d01ae038401b800d009e02dc1f08001007a01443698a5c80a3038401e803700c6099c006804f016e0f8400086d314ce014452f895d020e01b2031c0e1001a013c05b803707c2000401e86d314b1013e070800d006e0f8414b8433009e2b44031808e809f0384006803707c210cc14b827104ce07ec027806f0e2e09d4003857480df0384003806d80ae1ea2027c0e1001a035a025c057091d008e07085e1010201da006c0e1001a00dc1ed804b00450036070800d04ce031c070803707b6094417d404b8bfe0ed4008c003064100360118011001a25ac070800d006e008c1d88295009e19840f482c0801b0034025404f81c2008c01b83db0bfe038a006c0e1006e008c1d88295000e13b4113810501320032025c0e10046000c00380e1030600441288c8d01a6317a012ce010059008e07080370da6038401b83db0022008c2ac856f004a164415d402580da0092011c0e1006e0f6c02580110b22286c027802300820a5412880070306034c004c0091011012e070803700ea0ea412883db14363d740378031009619ac1ba8427010e2a8a025c0e1143600dc03a83db07523d74037804100e2038401b83db04a200c42c6801100ca0de46a984bd100e0874067806d01a6012c03f404986e6012203ac0e11eba0c74330404f9cb618fc1df40098012013c0288aac80e3038401b83db04a2021c15e406f81261a42008cf5d086a0a5c008406d80da0382031c27101c5017e4b180e080ab2b9464481af19d1012e6488063191d00ee01d80e0807310ec3d74031800e0382007c00f0e7d00b600f805e802f21640d8833e801711d417180de8013311c55580d118050006004800b002e0002013c60902b500064448009001600044d0805702ba060c4d082f304ea323a00bc0db01e5002621980a9052e1e3c2da807b13c200240474011811e2782005c25101c1000e070800701c2005c2ac83050016009c21a800312c615c406a87eb025a012c0c383110022))) (q (q (ReplayFast.packedGroup 4 0x1c41c180530f4d000e01580328003001c000803b00d20352000c005004e0004006806d00f61e9a000c00d0002000c22f806d133601dc13c804106ea02fc02c80870381000e000845f0bfe000c045803d1541000600480490076008422f80090002273c009801109960bec08e4013815e007a000c45f05f6117c21a8009007600841d7801b003a0a642c78013002a02447458041008a132c29a84950306000200ac45f086a002401d8021075e006c00e83b5075a02c4316811f00290076011805c802b003401d802100260104004845f075e006c21a806d02520a6401880a50001004e006803b004210d422f8009075e2574335801500260e6416a82d3003e007400d8663011200a40cb80851545007e17d80428013117c30c802d004a007c0048798803f03944e78051002203a2004c02d07ea003407289cf00a2007c017802b0076117c03683b5008200c403c887900030004004402980fa00a202cc24f00510156036800d801a00a2023c0750051008601089cd008e262c03085128053018c014403380660202014c05f00b200dc03287ab0ebe063c150805500510166369805880ab375c6d28054811304c40d9407d849e026a03ac08900e9006600c80e08003000403e408b8002069a044c00104c502160008bcc81032394070407b860a) (ReplayFast.packedGroup 3 0x4602b804b001f17c401a40038002002c02b8007000604f4000879f05c6013427140038016015c00784f30aa20194005805700060a7c04140038002105401f876d081e1064001400b801a0004005806500ce0e0c3d380530e39002e023800700aa01bc01b800b0786000403287a702ae0e0c276800508ce0044001803906de1b7c232401180021e5c17183a70d75002600186c6800f0004003853f00e201943d3815707061e5c2d282b50b8a005a003c00700ae002401e871d00d601cc0328019024a2a8404e814d0d750026000838300ae09d44df4007890a01940e8821f02f2060c0038057007a01fa003c00100ca)) (q (ReplayFast.packedGroup 2 0x13400486370b8a013a004c001000a1e8c69683a700110036000800b000a000c3d182e300ca1ca401e8010800700040058057000e019401e8003001a1c6c3cf800f1bb90036001800b001a00f402b800700ca0b8c02680110e4a11cc2a884f30912019432b865f1ab617ac2cf8d2d074e0a7c356805b0e29) (ReplayFast.packedGroup 0 0x200c43d4400180020014003800b00061e8c3e482e3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27436 : (runProg 6 (evenMask 217) (s27436,get4 s27436 0) p27436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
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
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h64 h76 h80 h84 h90 h95 h102 h104 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4277 u26 26) u43 43) u90 90) u107 107)
  have u67 := (R (R (R (R Z4278 u26 26) u43 43) u90 90) u107 107)
  have u5 := (R (R (R (R Z4279 u26 26) u43 43) u90 90) u107 107)
  have u69 := (R (R (R (R Z4280 u26 26) u43 43) u90 90) u107 107)
  have u12 := (R (R (R (R (R Z4790 u26 26) u43 43) u76 76) u90 90) u107 107)
  have u20 := (R (R (R (R (R Z5079 u26 26) u43 43) u84 84) u90 90) u107 107)
  have u38 := (R (R (R (R (R Z5364 u26 26) u43 43) u90 90) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5386 u26 26) u43 43) u90 90) u107 107) u117 117)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s27436 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5508,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1137 7),(R Z6580 u95 95),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2322,(R Z7205 u28 28),Z2322,Z2322⟩,Z3572⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5761,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6763,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z7512 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R Z646 u69 69),Z6048,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6861 u116 116),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u120 Z2859 120),(R (R (R Z7739 u28 28) u95 95) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z5029⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6328 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z7043 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3197 126),(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5552 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1206 u56 56),Z6660,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7261 u95 95),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3645⟩,⟨⟨(R u65 Z428 65),(R (R Z5806 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R (R Z6791 u80 80) u116 116),Z1560,Z1560⟩,⟨Z2619,Z7584,Z2619,Z2619⟩,Z3879⟩,⟨⟨Z696,Z6114,Z696,Z696⟩,⟨Z1832,(R Z6886 u80 80),Z1832,Z1832⟩,⟨(R u121 Z2951 121),(R Z7769 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z969 u67 67),Z6380,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2131 u107 107),(R Z7076 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5596,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1352,Z6718,Z1352,Z1352⟩,⟨(R Z2426 u43 43),(R Z7398 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3737⟩,⟨⟨Z531,Z5942,Z531,Z531⟩,⟨(R (R Z1658 u80 80) u128 128),Z6815,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2664 u116 116),Z7612,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u7 Z723 7),Z6188,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z6906,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7832 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z5246⟩,⟨⟨(R Z1044 u5 5),Z6428,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2188,Z7124,Z2188,Z2188⟩,Z3378,(R (R Z5403 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5667,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1390 u95 95),Z6742,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2461,(R (R (R Z7459 u80 80) u95 95) u116 116),Z2461,Z2461⟩,Z3784⟩,⟨⟨Z599,Z5998,Z599,Z599⟩,⟨(R u38 Z1724 38),(R Z6837 u116 116),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u53 Z2738 53),(R Z7665 u116 116),(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z4990⟩,⟨⟨(R u1 Z823 1),Z6264,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u38 Z1949 38) u54 54),Z6960,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,(R u121 Z3059 121),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨Z1108,(R Z6500 u95 95),Z1108,Z1108⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7161 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3469,Z5436⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5514,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1146 7),Z6602,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,Z7216,Z2336,Z2336⟩,Z3593⟩,⟨⟨Z387,Z5773,Z387,Z387⟩,⟨(R Z1497 u95 95),Z6775,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2581 u54 54),(R (R Z7522 u28 28) u95 95),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3861⟩,⟨⟨(R Z651 u69 69),Z6060,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6866,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u120 Z2908 120),(R (R Z7746 u28 28) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z5036⟩,⟨⟨(R Z915 u90 90),(R (R Z6344 u80 80) u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7051 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R u126 Z3205 126),(R (R (R (R Z5354 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5561,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1224 120),(R Z6668 u116 116),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7291,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3656⟩,⟨⟨Z440,Z5821,Z440,Z440⟩,⟨Z1577,(R Z6796 u28 28),Z1577,Z1577⟩,⟨Z2635,(R Z7589 u28 28),Z2635,Z2635⟩,Z3883⟩,⟨⟨(R Z702 u80 80),(R Z6130 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1839 u40 40),Z6890,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2955 121),(R (R Z7794 u95 95) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u20 Z976 20),(R Z6396 u116 116),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2163,Z7088,Z2163,Z2163⟩,(R (R Z3260 u95 95) u128 128),(R (R (R (R Z5384 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5623 u43 43) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1360,(R Z6729 u116 116),Z1360,Z1360⟩,⟨Z2431,(R (R Z7409 u80 80) u116 116),Z2431,Z2431⟩,Z3754⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5964,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1689 65),(R Z6819 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2670 20),(R Z7621 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z4952⟩,⟨⟨(R u71 Z749 71),Z6212,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u53 (R u38 Z1877 38) 53),Z6925,(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨Z3018,(R Z7852 u116 116),Z3018,Z3018⟩,Z5257⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6446,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u12 Z2255 12),(R Z7134 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3386,(R (R Z5411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5678 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6748,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2482 104),(R Z7471 u80 80),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3795⟩,⟨⟨(R Z621 u5 5),Z6016,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1746,(R Z6842 u28 28),Z1746,Z1746⟩,⟨(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z7688 u28 28) u95 95),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R (R u53 Z2744 53) u54 54) u61 61)⟩,Z4995⟩,⟨⟨(R u65 Z847 65),(R Z6286 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),(R Z6980 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨Z1118,Z6524,Z1118,Z1118⟩,⟨(R Z2294 u76 76),Z7171,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3491,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5520,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),(R Z6622 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2346,Z7226,Z2346,Z2346⟩,Z3613⟩,⟨⟨(R u1 Z404 1),(R (R Z5791 u43 43) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1535 126),(R Z6780 u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2596,(R Z7550 u116 116),Z2596,Z2596⟩,Z3866⟩,⟨⟨Z657,Z6092,Z657,Z657⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6872 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u57 Z2933 57),(R Z7755 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z5050⟩,⟨⟨(R Z943 u3 3),Z6354,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z7061,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u126 Z3209 126),(R (R Z5358 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5567,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z6704 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R Z7300 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3707⟩,⟨⟨Z484,Z5846,Z484,Z484⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6804 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z7594 u28 28),Z2656,Z2656⟩,Z4929⟩,⟨⟨(R u7 Z707 7),Z6154,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1848,Z6894,Z1848,Z1848⟩,⟨(R u121 Z2959 121),(R Z7806 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z5223⟩,⟨⟨(R u20 Z983 20),Z6408,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2173,(R Z7097 u28 28),Z2173,Z2173⟩,Z3326,(R (R Z5390 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,Z5636,Z287,Z287⟩,⟨Z1370,Z6734,Z1370,Z1370⟩,⟨Z2443,(R (R Z7421 u80 80) u116 116),Z2443,Z2443⟩,Z3760⟩,⟨⟨(R u12 Z551 12),Z5974,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1698 65),Z6826,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z7630 u116 116),Z2680,Z2680⟩,Z4965⟩,⟨⟨Z774,(R Z6228 u116 116),Z774,Z774⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R Z6936 u28 28) u80 80),(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,(R u57 Z3029 57),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨Z1076,Z6464,Z1076,Z1076⟩,⟨Z2259,(R Z7139 u95 95),Z2259,Z2259⟩,Z3425,Z5423⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5693,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6753,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2507,(R (R Z7488 u80 80) u116 116),Z2507,Z2507⟩,Z3806⟩,⟨⟨Z629,Z6028,Z629,Z629⟩,⟨Z1758,(R Z6848 u95 95),Z1758,Z1758⟩,⟨Z2825,(R (R Z7703 u95 95) u116 116),Z2825,Z2825⟩,Z5014⟩,⟨⟨(R u65 Z854 65),(R Z6296 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R Z6998 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3118 u116 116) u128 128),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨Z1124,(R (R Z6536 u28 28) u95 95),Z1124,Z1124⟩,⟨Z2304,(R Z7191 u80 80),Z2304,Z2304⟩,Z3509,(R (R Z5479 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5542 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1174 71),(R Z6646 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2354 62),(R Z7251 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3618⟩,⟨⟨(R u65 Z421 65),(R (R Z5800 u43 43) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R Z6786 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2610 u116 116),(R Z7568 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3875⟩,⟨⟨Z683,Z6102,Z683,Z683⟩,⟨Z1822,Z6882,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R (R Z7764 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6368 u95 95),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),(R Z7069 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3230,(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5580,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u121 Z1279 121),Z6713,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z7355 u28 28),Z2401,Z2401⟩,Z3713⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5874,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z6809 u95 95),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R Z2660 u116 116),(R Z7601 u95 95),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z6176 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1857 104),(R Z6899 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2963 121),Z7822,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z5230⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6418,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2183,Z7106,Z2183,Z2183⟩,Z3372,(R (R Z5397 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z5646,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1381,(R Z6738 u28 28),Z1381,Z1381⟩,⟨Z2451,(R (R Z7447 u28 28) u80 80),Z2451,Z2451⟩,Z3776⟩,⟨⟨(R u12 Z559 12),Z5988,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1704 65),Z6831,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2687 u56 56),(R (R Z7643 u28 28) u95 95),(R Z2687 u56 56),(R Z2687 u56 56)⟩,(R (R Z4982 u43 43) u107 107)⟩,⟨⟨Z782,Z6244,Z782,Z782⟩,⟨(R u38 Z1931 38),(R (R Z6944 u80 80) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u121 Z3046 121),Z5305⟩,⟨⟨Z1088,Z6484,Z1088,Z1088⟩,⟨Z2280,Z7155,Z2280,Z2280⟩,Z3443,Z5429⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5754 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1459,Z6758,Z1459,Z1459⟩,⟨(R u121 Z2535 121),Z7497,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨Z637,Z6040,Z637,Z637⟩,⟨Z1762,Z6856,Z1762,Z1762⟩,⟨(R Z2850 u56 56),(R (R Z7734 u28 28) u95 95),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u20 Z877 20),(R (R Z6316 u80 80) u95 95),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7036 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R (R Z5343 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z1128,(R (R Z6562 u28 28) u116 116),Z1128,Z1128⟩,⟨Z2313,(R (R Z7200 u80 80) u116 116),Z2313,Z2313⟩,Z3524,Z5489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5511,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1141 7),(R Z6592 u95 95),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2325,Z7207,Z2325,Z2325⟩,Z3574⟩,⟨⟨(R u71 Z366 71),Z5766,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1479,(R Z6764 u80 80),Z1479,Z1479⟩,⟨(R Z2556 u117 117),Z7518,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3858⟩,⟨⟨(R Z647 u69 69),Z6050,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1788 u3 3),Z6862,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u120 Z2860 120),(R (R Z7740 u28 28) u95 95),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z5031⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6336 u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z7046,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3198 126),(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5553 u43 43) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1212 120),Z6661,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2364 62),(R Z7270 u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3647⟩,⟨⟨(R u65 Z430 65),(R (R Z5809 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,Z6793,Z1566,Z1566⟩,⟨Z2620,Z7585,Z2620,Z2620⟩,Z3880⟩,⟨⟨(R Z699 u80 80),Z6120,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1833,Z6887,Z1833,Z1833⟩,⟨(R u121 Z2952 121),(R (R Z7774 u95 95) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),Z6386,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2136,(R Z7078 u80 80),Z2136,Z2136⟩,Z3254,(R (R Z5381 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5608 u43 43) u107 107),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1353,Z6719,Z1353,Z1353⟩,⟨(R Z2427 u43 43),(R Z7400 u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3738⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5950,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1659,(R Z6816 u116 116),Z1659,Z1659⟩,⟨Z2665,Z7614,Z2665,Z2665⟩,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),Z6192,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1873 38),Z6918,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7840 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z5249 u43 43) u107 107)⟩,⟨⟨Z1051,Z6440,Z1051,Z1051⟩,⟨Z2242,(R Z7126 u116 116),Z2242,Z2242⟩,Z3382,(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5671,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1392 u95 95),Z6744,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7461 u80 80),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3787⟩,⟨⟨Z606,Z6004,Z606,Z606⟩,⟨(R u38 Z1729 38),Z6838,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R (R u53 Z2740 53) u54 54) u61 61),(R Z7671 u116 116),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R (R u53 Z2740 53) u54 54) u61 61)⟩,Z4992⟩,⟨⟨(R u65 Z840 65),Z6268,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R Z6961 u28 28),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,(R Z3069 u107 107),(R (R Z5320 u26 26) u90 90)⟩,⟨⟨Z1113,Z6508,Z1113,Z1113⟩,⟨(R (R Z2291 u76 76) u107 107),Z7162,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3470,Z5437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5515,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),Z6608,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2342,(R Z7217 u28 28),Z2342,Z2342⟩,Z3594⟩,⟨⟨(R u1 Z389 1),Z5782,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,Z6776,Z1498,Z1498⟩,⟨(R Z2582 u54 54),(R Z7527 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3862⟩,⟨⟨Z652,(R Z6068 u95 95),Z652,Z652⟩,⟨(R Z1814 u67 67),(R Z6867 u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7750 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z5037⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6348 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z7054,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u126 Z3206 126),(R (R Z5355 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1228 120),Z6672,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2377 126),(R Z7293 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3672⟩,⟨⟨(R u12 Z453 12),Z5822,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1579,Z6798,Z1579,Z1579⟩,⟨Z2651,(R Z7590 u28 28),Z2651,Z2651⟩,Z3886⟩,⟨⟨Z703,(R Z6136 u95 95),Z703,Z703⟩,⟨(R Z1844 u40 40),(R Z6891 u28 28),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2956 121),Z7797,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z5217⟩,⟨⟨(R u20 Z977 20),Z6398,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2164,Z7091,Z2164,Z2164⟩,(R (R Z3261 u95 95) u128 128),(R (R (R (R Z5385 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨Z247,Z5625,Z247,Z247⟩,⟨(R Z1363 u28 28),Z6731,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2435,(R Z7412 u80 80),Z2435,Z2435⟩,Z3756⟩,⟨⟨(R u12 Z547 12),Z5968,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1692 65),Z6821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z7622,Z2674,Z2674⟩,Z4956⟩,⟨⟨(R (R Z754 u80 80) u95 95),Z6220,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6928,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,(R u57 Z3019 57),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6448,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2256,(R (R Z7135 u28 28) u116 116),Z2256,Z2256⟩,Z3388,(R (R Z5417 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5679 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6749 u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2485 104),(R (R Z7472 u80 80) u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3801⟩,⟨⟨(R Z623 u5 5),Z6020,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1752,(R Z6844 u28 28),Z1752,Z1752⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7691 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4997⟩,⟨⟨(R u65 Z849 65),(R Z6288 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z6988,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨Z1119,(R Z6528 u116 116),Z1119,Z1119⟩,⟨Z2295,Z7181,Z2295,Z2295⟩,Z3501,(R (R Z5445 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z6628,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2347,Z7227,Z2347,Z2347⟩,Z3614⟩,⟨⟨(R u1 Z405 1),(R (R Z5794 u43 43) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1536 126),(R Z6782 u80 80),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2605,Z7561,Z2605,Z2605⟩,Z3868⟩,⟨⟨Z663,(R Z6094 u116 116),Z663,Z663⟩,⟨Z1818,Z6878,Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R Z7756 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z954,Z6356,Z954,Z954⟩,⟨Z2083,Z7064,Z2083,Z2083⟩,(R (R u126 Z3210 126) u128 128),(R (R Z5361 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5571,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),Z6708,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2390 126),(R Z7303 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5852,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6805,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2657,(R (R Z7595 u28 28) u116 116),Z2657,Z2657⟩,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z6162 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1849 104),Z6895,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2960 121),(R Z7813 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z5227⟩,⟨⟨(R u20 Z986 20),(R Z6410 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2175,Z7100,Z2175,Z2175⟩,Z3328,(R (R Z5391 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5637,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1375,Z6735,Z1375,Z1375⟩,⟨(R Z2448 u107 107),(R (R Z7432 u80 80) u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3762⟩,⟨⟨(R u12 Z553 12),Z5976,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1700 65),(R Z6827 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2681 20),Z7631,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4966⟩,⟨⟨(R u12 Z775 12),Z6232,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z6939 u80 80),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,(R u57 Z3031 57),Z5287⟩,⟨⟨Z1077,Z6468,Z1077,Z1077⟩,⟨(R u12 Z2261 12),(R (R Z7143 u95 95) u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3427,Z5424⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5700,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6754 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z7490,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z631,Z6030,Z631,Z631⟩,⟨(R Z1759 u102 102),(R Z6849 u95 95),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u53 Z2836 53),(R Z7716 u116 116),(R u53 Z2836 53),(R u53 Z2836 53)⟩,Z5015⟩,⟨⟨(R u65 Z856 65),(R Z6300 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6999 u28 28) u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z5338 u26 26) u90 90)⟩,⟨⟨Z1125,(R Z6548 u28 28),Z1125,Z1125⟩,⟨Z2306,(R (R Z7192 u28 28) u80 80),Z2306,Z2306⟩,Z3519,Z5483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5544,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1177 u95 95),(R Z6648 u116 116),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7253 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3619⟩,⟨⟨(R u65 Z422 65),(R (R Z5801 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1547 u90 90),(R Z6787 u80 80),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2611,(R Z7578 u28 28),Z2611,Z2611⟩,Z3876⟩,⟨⟨Z684,Z6104,Z684,Z684⟩,⟨Z1826,(R Z6883 u116 116),Z1826,Z1826⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7765 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6370,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2119 121),(R Z7071 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3231,(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5586,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u121 Z1280 121),Z6715,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,(R Z7358 u28 28),Z2404,Z2404⟩,Z3715⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5906,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z6810,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R Z2661 u116 116),(R Z7602 u95 95),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R (R (R Z4943 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u7 Z719 7),Z6178,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1859,Z6900,Z1859,Z1859⟩,⟨(R u121 Z2964 121),(R Z7828 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z5235⟩,⟨⟨Z1023,Z6422,Z1023,Z1023⟩,⟨Z2185,Z7111,Z2185,Z2185⟩,Z3373,(R (R Z5398 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5652,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1387,(R Z6739 u95 95),Z1387,Z1387⟩,⟨(R Z2452 u107 107),(R (R Z7449 u28 28) u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3778⟩,⟨⟨(R u12 Z561 12),(R Z5990 u28 28),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1706,Z6832,Z1706,Z1706⟩,⟨(R u53 Z2731 53),(R Z7648 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4983⟩,⟨⟨Z811,Z6248,Z811,Z811⟩,⟨(R u38 Z1933 38),Z6946,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u121 Z3048 121),(R (R Z5315 u26 26) u90 90)⟩,⟨⟨Z1103,(R Z6486 u116 116),Z1103,Z1103⟩,⟨Z2282,(R Z7156 u116 116),Z2282,Z2282⟩,Z3446,Z5430⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5755 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z6760,Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z7499 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3835⟩,⟨⟨Z638,(R Z6042 u80 80),Z638,Z638⟩,⟨(R Z1763 u102 102),Z6857,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2856 120),(R (R Z7735 u28 28) u95 95),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R Z889 u26 26),(R Z6318 u80 80),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u71 Z2016 71),Z7037,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨Z1129,(R (R Z6564 u28 28) u116 116),Z1129,Z1129⟩,⟨(R Z2316 u61 61),Z7202,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3545,Z5494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5512 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1143 7),(R (R Z6596 u95 95) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2330,Z7211,Z2330,Z2330⟩,Z3589⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5768,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1495 u95 95),(R Z6770 u95 95),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2560,(R Z7520 u116 116),Z2560,Z2560⟩,Z3859⟩,⟨⟨(R Z649 u69 69),Z6052,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6863,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R Z2877 u117 117),(R Z7744 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z5034⟩,⟨⟨(R Z913 u84 84),(R Z6340 u80 80),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),Z7049,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3199 126),(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5558 u43 43) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1217 120),Z6664,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7275,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3649⟩,⟨⟨(R u65 Z431 65),(R (R Z5810 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1568,Z6794,Z1568,Z1568⟩,⟨Z2623,(R Z7586 u116 116),Z2623,Z2623⟩,Z3881⟩,⟨⟨(R Z700 u80 80),Z6124,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1834,Z6888,Z1834,Z1834⟩,⟨(R u121 Z2953 121),(R (R Z7780 u95 95) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),Z6392,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2157,(R (R Z7080 u80 80) u116 116),Z2157,Z2157⟩,(R Z3258 u128 128),(R (R (R (R Z5382 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5618 u43 43) u107 107),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1358,Z6720,Z1358,Z1358⟩,⟨Z2429,(R (R Z7401 u28 28) u80 80),Z2429,Z2429⟩,Z3739⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5956,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1663 1),Z6817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z7615,Z2668,Z2668⟩,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z6200 u95 95),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6919,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7842 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z5253⟩,⟨⟨Z1054,(R Z6442 u116 116),Z1054,Z1054⟩,⟨Z2253,(R (R Z7128 u28 28) u95 95),Z2253,Z2253⟩,Z3384,(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5672 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1393 u95 95),Z6745,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2477 u64 64),(R (R Z7466 u80 80) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3789⟩,⟨⟨Z609,Z6008,Z609,Z609⟩,⟨Z1740,(R (R Z6839 u28 28) u95 95),Z1740,Z1740⟩,⟨(R (R (R u53 Z2741 53) u54 54) u61 61),(R Z7683 u116 116),(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R (R u53 Z2741 53) u54 54) u61 61)⟩,(R (R Z4993 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R Z6969 u116 116),Z1977,Z1977⟩,Z3071,(R (R Z5321 u26 26) u90 90)⟩,⟨⟨Z1114,Z6512,Z1114,Z1114⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7168 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3471,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5516,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),Z6614,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2344,Z7220,Z2344,Z2344⟩,Z3610⟩,⟨⟨(R u1 Z392 1),Z5788,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u95 95),(R Z6777 u116 116),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2585 u54 54),(R (R Z7529 u28 28) u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3863⟩,⟨⟨Z653,Z6076,Z653,Z653⟩,⟨(R (R Z1815 u67 67) u107 107),Z6868,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R (R Z7752 u28 28) u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z5040⟩,⟨⟨Z917,Z6350,Z917,Z917⟩,⟨(R u120 (R u104 Z2075 104) 120),Z7055,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u126 Z3207 126),(R (R Z5356 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5565,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1229 u84 84),(R Z6694 u116 116),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2380 126),(R Z7294 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3675⟩,⟨⟨(R Z465 u26 26),Z5831,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1606,Z6799,Z1606,Z1606⟩,⟨Z2652,(R Z7591 u28 28),Z2652,Z2652⟩,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R Z704 u80 80),Z6144,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u104 Z1845 104),(R Z6892 u95 95),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2957 121),Z7799,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z5221⟩,⟨⟨(R u20 Z980 20),Z6400,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2166,(R Z7093 u116 116),Z2166,Z2166⟩,Z3319,(R (R (R (R Z5388 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5630,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1364 u28 28),Z6732,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2437,(R (R Z7413 u28 28) u80 80),Z2437,Z2437⟩,Z3758⟩,⟨⟨(R u12 Z548 12),(R Z5969 u80 80),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1694 65),Z6822,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2675 20),(R Z7628 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4958⟩,⟨⟨(R u12 Z770 12),Z6224,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u53 Z1885 53),(R Z6932 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3020 57),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6452,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u12 Z2257 12),(R Z7136 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3390,Z5418⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5685,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6750,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u104 Z2491 104),(R (R Z7484 u80 80) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3803⟩,⟨⟨(R Z625 u5 5),(R Z6022 u116 116),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1753,(R Z6845 u28 28),Z1753,Z1753⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7693 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z5000⟩,⟨⟨(R u65 Z851 65),Z6292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),(R Z6990 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨Z1121,Z6532,Z1121,Z1121⟩,⟨Z2297,Z7184,Z2297,Z2297⟩,Z3503,Z5468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5525,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z6632,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2348,Z7241,Z2348,Z2348⟩,Z3615⟩,⟨⟨(R u65 Z415 65),(R (R Z5796 u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),(R (R Z6783 u28 28) u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2607 u116 116),(R Z7562 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3873⟩,⟨⟨Z667,(R Z6096 u116 116),Z667,Z667⟩,⟨Z1820,(R Z6879 u116 116),Z1820,Z1820⟩,⟨(R u57 Z2940 57),(R (R Z7757 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z958,Z6360,Z958,Z958⟩,⟨(R u57 Z2089 57),(R Z7066 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211,(R (R Z5362 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,Z5572,Z87,Z87⟩,⟨(R u121 Z1276 121),(R Z6710 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),(R (R Z7305 u80 80) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨(R Z488 u76 76),Z5856,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6807,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z7596 u28 28),Z2658,Z2658⟩,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z6164 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1851 104),Z6897,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2961 121),(R Z7817 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5228⟩,⟨⟨(R u20 Z989 20),(R Z6412 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2177,Z7101,Z2177,Z2177⟩,Z3333,(R (R Z5395 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5638,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1376,Z6736,Z1376,Z1376⟩,⟨(R Z2449 u107 107),(R (R Z7442 u80 80) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3763⟩,⟨⟨(R u12 Z555 12),Z5980,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1701 65),(R Z6829 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2682 20),(R Z7632 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z4971⟩,⟨⟨(R u12 Z776 12),(R Z6236 u80 80),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6940 u80 80),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u57 Z3033 57),Z5290⟩,⟨⟨Z1079,Z6472,Z1079,Z1079⟩,⟨(R u12 Z2262 12),Z7152,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3428,Z5425⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5701,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,(R Z6755 u95 95),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7491 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3824⟩,⟨⟨Z632,Z6032,Z632,Z632⟩,⟨(R Z1760 u102 102),(R Z6853 u95 95),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2839 53),(R Z7728 u116 116),(R u53 Z2839 53),(R u53 Z2839 53)⟩,Z5019⟩,⟨⟨Z859,(R Z6304 u80 80),Z859,Z859⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7020 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R Z3120 u128 128),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨Z1126,(R Z6554 u28 28),Z1126,Z1126⟩,⟨Z2308,(R Z7195 u80 80),Z2308,Z2308⟩,Z3521,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,Z6650,Z1182,Z1182⟩,⟨(R u62 Z2358 62),(R Z7254 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3620⟩,⟨⟨(R u65 Z424 65),(R (R Z5802 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R Z6789 u80 80),Z1554,Z1554⟩,⟨(R Z2612 u116 116),(R Z7579 u95 95),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3877⟩,⟨⟨Z687,Z6108,Z687,Z687⟩,⟨Z1827,Z6884,Z1827,Z1827⟩,⟨(R u121 Z2949 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R (R Z5199 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6376,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2126 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5589 u43 43) u107 107),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1282 u90 90),(R Z6716 u80 80),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2423 u43 43),(R (R Z7360 u28 28) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3733⟩,⟨⟨Z493,Z5910,Z493,Z493⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z6811,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨(R Z2662 u116 116),(R (R Z7603 u95 95) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R u7 Z720 7),Z6180,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1862 104),Z6903,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7830 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z5239⟩,⟨⟨Z1025,Z6424,Z1025,Z1025⟩,⟨Z2186,Z7114,Z2186,Z2186⟩,Z3375,(R (R Z5401 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5663 u43 43) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1388 u95 95),Z6740,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2453 u107 107),(R (R Z7450 u28 28) u80 80),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3780⟩,⟨⟨(R u12 Z564 12),(R Z5992 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1712,Z6835,Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R (R Z7650 u28 28) u116 116),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4986⟩,⟨⟨(R u1 Z814 1),Z6252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),Z6955,(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,(R u121 Z3055 121),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨Z1105,(R Z6488 u116 116),Z1105,Z1105⟩,⟨Z2285,Z7159,Z2285,Z2285⟩,Z3447,Z5433⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z5759 u43 43) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6761,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z7500,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3837⟩,⟨⟨Z641,(R Z6044 u80 80),Z641,Z641⟩,⟨(R Z1764 u102 102),Z6859,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2857 120),(R (R Z7737 u28 28) u95 95),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z5027 u43 43) u107 107)⟩,⟨⟨Z897,(R Z6324 u80 80),Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z7038 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5345 u26 26) u90 90)⟩,⟨⟨(R u7 Z1132 7),(R Z6572 u95 95),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2319 u61 61),Z7203,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3547,Z5498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5513,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),(R Z6600 u95 95),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2334,(R Z7213 u116 116),Z2334,Z2334⟩,Z3591⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5769,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1496 u95 95),Z6773,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2576,Z7521,Z2576,Z2576⟩,Z3860⟩,⟨⟨(R Z650 u69 69),Z6056,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1794,Z6865,Z1794,Z1794⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z7745 u28 28),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z5035⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6342 u80 80) u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z7050,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u126 Z3204 126),(R (R Z5353 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1223 120),(R Z6666 u116 116),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2367 62),(R Z7288 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3651⟩,⟨⟨Z436,(R (R Z5816 u43 43) u107 107),Z436,Z436⟩,⟨Z1574,Z6795,Z1574,Z1574⟩,⟨Z2632,(R (R Z7588 u28 28) u95 95),Z2632,Z2632⟩,Z3882⟩,⟨⟨(R Z701 u80 80),Z6128,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1838,Z6889,Z1838,Z1838⟩,⟨(R u121 Z2954 121),(R (R Z7792 u95 95) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R u20 Z974 20),(R Z6394 u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2162,Z7082,Z2162,Z2162⟩,(R (R Z3259 u95 95) u128 128),(R (R (R (R Z5383 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z5619 u43 43) u107 107),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1359,Z6725,Z1359,Z1359⟩,⟨Z2430,(R Z7403 u80 80),Z2430,Z2430⟩,Z3750⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5960,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1672 1),Z6818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,(R Z7616 u116 116),Z2669,Z2669⟩,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),Z6208,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1876 38),(R Z6922 u28 28),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7849 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z5256⟩,⟨⟨(R Z1070 u69 69),(R Z6444 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2254,(R Z7133 u28 28),Z2254,Z2254⟩,Z3385,(R (R Z5410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5673 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,(R Z6746 u116 116),Z1427,Z1427⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7468 u80 80),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3793⟩,⟨⟨(R Z620 u5 5),Z6014,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1741,(R Z6841 u28 28),Z1741,Z1741⟩,⟨(R (R (R u53 Z2743 53) u54 54) u61 61),(R Z7685 u116 116),(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R (R u53 Z2743 53) u54 54) u61 61)⟩,Z4994⟩,⟨⟨(R u65 Z845 65),Z6284,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z6978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3092 u64 64),(R (R Z5325 u26 26) u90 90)⟩,⟨⟨Z1116,Z6518,Z1116,Z1116⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7170 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3472,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),Z6620,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2345,(R Z7225 u116 116),Z2345,Z2345⟩,Z3611⟩,⟨⟨(R u1 Z398 1),(R (R Z5790 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),(R Z6779 u80 80),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2586 u54 54),(R Z7544 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3864⟩,⟨⟨Z654,Z6080,Z654,Z654⟩,⟨(R (R Z1816 u67 67) u107 107),Z6871,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7753 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z5041⟩,⟨⟨(R u20 Z926 20),Z6352,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z7058 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u126 Z3208 126),(R (R Z5357 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R Z6702 u116 116),Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3677⟩,⟨⟨Z473,Z5842,Z473,Z473⟩,⟨Z1614,Z6802,Z1614,Z1614⟩,⟨Z2655,(R Z7593 u28 28),Z2655,Z2655⟩,(R (R Z4928 u43 43) u107 107)⟩,⟨⟨Z705,Z6148,Z705,Z705⟩,⟨Z1846,Z6893,Z1846,Z1846⟩,⟨(R u121 Z2958 121),(R Z7801 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z5222⟩,⟨⟨(R u20 Z982 20),Z6404,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2171,Z7096,Z2171,Z2171⟩,Z3321,(R (R (R (R Z5389 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5631,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1369,(R Z6733 u80 80),Z1369,Z1369⟩,⟨Z2441,(R Z7420 u80 80),Z2441,Z2441⟩,Z3759⟩,⟨⟨(R u12 Z550 12),(R Z5972 u80 80),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1695 65),Z6823,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2676 20),Z7629,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4961⟩,⟨⟨(R u12 Z771 12),(R Z6226 u116 116),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z6933 u80 80),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u57 Z3022 57),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z6460 u95 95),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u12 Z2258 12),(R Z7138 u95 95),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3415,Z5421⟩⟩,⟨⟨⟨Z334,Z5692,Z334,Z334⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6751,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z7486 u80 80) u116 116),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3805⟩,⟨⟨Z628,(R Z6024 u116 116),Z628,Z628⟩,⟨Z1754,(R (R Z6846 u28 28) u116 116),Z1754,Z1754⟩,⟨(R u126 Z2816 126),(R (R Z7695 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z5013⟩,⟨⟨(R u65 Z853 65),(R Z6294 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),(R Z6997 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3107,(R (R (R (R Z5331 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z1123,(R (R Z6533 u28 28) u95 95),Z1123,Z1123⟩,⟨Z2299,(R Z7188 u80 80),Z2299,Z2299⟩,Z3505,(R (R Z5476 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5527,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1171 71),Z6644,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2351 62),Z7244,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3616⟩,⟨⟨(R u65 Z418 65),(R (R Z5797 u43 43) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R Z6785 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2608 u116 116),(R Z7566 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3874⟩,⟨⟨(R Z677 u30 30),Z6100,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1821,(R Z6881 u116 116),Z1821,Z1821⟩,⟨(R u57 Z2945 57),(R Z7763 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z961,(R Z6362 u28 28),Z961,Z961⟩,⟨(R u121 Z2115 121),(R Z7068 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3229,(R (R (R (R Z5373 u26 26) u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨Z141,Z5576,Z141,Z141⟩,⟨(R u121 Z1277 121),(R Z6712 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2396 u102 102),(R Z7322 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3712⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5868,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1643,(R Z6808 u28 28),Z1643,Z1643⟩,⟨Z2659,(R Z7598 u95 95),Z2659,Z2659⟩,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),Z6168,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1855 104),Z6898,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2962 121),(R Z7821 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5229⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z6416 u95 95),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2180,(R Z7105 u116 116),Z2180,Z2180⟩,Z3341,(R (R Z5396 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5642,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1377,Z6737,Z1377,Z1377⟩,⟨(R Z2450 u107 107),(R (R Z7446 u28 28) u80 80),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3775⟩,⟨⟨(R u12 Z557 12),Z5984,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1703 65),(R Z6830 u95 95),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2686 20),Z7639,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4979⟩,⟨⟨(R u12 Z777 12),Z6240,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6942 u80 80),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z3045 121),Z5292⟩,⟨⟨Z1082,Z6480,Z1082,Z1082⟩,⟨Z2279,Z7154,Z2279,Z2279⟩,Z3439,Z5426⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5707,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1458,Z6757,Z1458,Z1458⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7495,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3830⟩,⟨⟨Z635,Z6036,Z635,Z635⟩,⟨(R Z1761 u102 102),(R (R Z6854 u95 95) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2840 53),(R Z7732 u116 116),(R u53 Z2840 53),(R u53 Z2840 53)⟩,(R (R Z5021 u43 43) u107 107)⟩,⟨⟨Z864,(R Z6308 u80 80),Z864,Z864⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7025 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R Z3123 u116 116) u128 128),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨Z1127,(R Z6560 u28 28),Z1127,Z1127⟩,⟨Z2310,(R Z7198 u80 80),Z2310,Z2310⟩,Z3522,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5551 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1193 20),Z6652,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2360 62),(R (R Z7255 u28 28) u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3642⟩,⟨⟨(R u65 Z427 65),(R (R Z5805 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,(R Z6790 u80 80),Z1557,Z1557⟩,⟨Z2613,Z7581,Z2613,Z2613⟩,Z3878⟩,⟨⟨Z695,(R Z6112 u80 80),Z695,Z695⟩,⟨Z1828,Z6885,Z1828,Z1828⟩,⟨(R u121 Z2950 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6378,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2128 121),(R Z7075 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5591,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1341,Z6717,Z1341,Z1341⟩,⟨Z2425,(R Z7393 u116 116),Z2425,Z2425⟩,Z3735⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z5930,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z6814,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨(R Z2663 u116 116),Z7605,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u7 Z722 7),Z6184,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1868 u116 116),Z6905,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7831,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z5242⟩,⟨⟨(R u53 Z1032 53),Z6426,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2187,(R Z7116 u116 116),Z2187,Z2187⟩,Z3376,(R (R Z5402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5665,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1389 u95 95),Z6741,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2454,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2454,Z2454⟩,Z3782⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5996 u95 95),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u38 Z1723 38),Z6836,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u53 Z2735 53),(R Z7659 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4989⟩,⟨⟨(R u1 Z817 1),(R Z6260 u95 95),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z6957 u116 116),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,(R u121 Z3057 121),(R (R (R (R Z5318 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z1107,Z6492,Z1107,Z1107⟩,⟨(R Z2289 u107 107),Z7160,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3455,Z5435⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5760 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6762 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z7508,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩,⟨⟨Z644,Z6046,Z644,Z644⟩,⟨Z1765,Z6860,Z1765,Z1765⟩,⟨(R u120 Z2858 120),(R (R Z7738 u28 28) u95 95),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z5028 u43 43) u107 107)⟩,⟨⟨Z909,(R Z6326 u80 80),Z909,Z909⟩,⟨(R u71 Z2019 71),Z7042,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z6576 u95 95),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2320 u61 61),Z7204,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3550,Z5502⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27436 ok27436)
