import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s15354 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 954868679756480564) (lf 286725) (lf 286725)) (node (lf 11544125578) (lf 74773099577352) (lf 11544125578) (lf 11544125578)) (lf 15101272277) (lf 963856091224653852)) (node (node (lf 1155085) (lf 7822320307239519846454) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 118757322850326) (lf 16711622839) (lf 16711622839)) (lf 1630361895557480490) (lf 123159664746582)) (node (node (lf 10256777044238822162438) (lf 1026943873228505152) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670170696942895236) (lf 108863999836230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1121531563521802424) (lf 9150449837458353291292)) (node (node (lf 12819095703) (lf 2007224) (lf 12819095703) (lf 12819095703)) (lf 6375989323) (lf 3211591) (lf 15033122856))) (node (node (node (lf 1335443) (lf 109958276907060) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 6125039685380314759180) (lf 7449485359) (lf 7449485359)) (lf 15101304989) (lf 105557411659787)) (node (node (lf 1187975) (lf 105560230330426) (lf 1187975) (lf 1187975)) (node (lf 1564735) (lf 118757591285786) (lf 1564735) (lf 1564735)) (lf 1974448) (lf 6715389547731715719196)) (node (node (lf 14563844233) (lf 963880278534307912) (lf 14563844233) (lf 14563844233)) (node (lf 1646665) (lf 891820483728162884) (lf 1646665) (lf 1646665)) (lf 3547567) (lf 1080987066341130268)) (node (node (lf 123708011454621) (lf 666607517010395144) (lf 123708011454621) (lf 123708011454621)) (lf 14295916739) (lf 3178841) (lf 963864884029063212))) (node (node (node (lf 13221568645) (lf 1080980466318344244) (lf 13221568645) (lf 13221568645)) (node (lf 131953275011216) (lf 7453178241490100633620) (lf 131953275011216) (lf 131953275011216)) (lf 7181492323) (lf 100059450884107)) (node (node (lf 5435957257) (lf 1035944469373550650) (lf 5435957257) (lf 5435957257)) (node (lf 5033746499) (lf 7969786163542802956324) (lf 5033746499) (lf 5033746499)) (lf 1859763) (lf 1026906483658752028)) (node (node (lf 86871888846986) (lf 8855473093253559795784) (lf 86871888846986) (lf 86871888846986)) (node (lf 119310502125705) (lf 13288325190) (lf 119310502125705) (lf 119310502125705)) (lf 3227925) (lf 116553870164008)) (node (node (lf 1351717) (lf 90169080578056) (lf 1351717) (lf 1351717)) (lf 9003002018649834406036) (lf 3359083) (lf 1008911881190506540))) (node (node (node (lf 1122313) (lf 15033253940) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 972858889278717972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892455) (lf 15033524282)) (node (node (lf 10403111059) (lf 7896107289032050409536) (lf 10403111059) (lf 10403111059)) (node (lf 46734143692805) (lf 130853024677926) (lf 46734143692805) (lf 46734143692805)) (lf 16712130743) (lf 954848888547131420)) (node (node (lf 990879889489084564) (lf 15033253978) (lf 990879889489084564) (lf 990879889489084564)) (lf 44535388872717) (lf 3457321) (lf 1117002666804314152)) (node (node (lf 88859811120685952352403462) (lf 101164197216264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1108004270018969750) (lf 3424633) (lf 100062672109620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 130851011411976) (lf 26941055131661) (lf 26941055131661)) (lf 15101272265) (lf 15033491496)) (node (node (lf 81000834017453136398098442) (lf 9150485880549023481910) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959840795) (lf 7305631313796454940698) (lf 3959840795) (lf 3959840795)) (lf 132507192058063) (lf 126458870685798)) (node (node (lf 14429905047) (lf 918844281186779208) (lf 14429905047) (lf 14429905047)) (node (lf 47834058006599) (lf 13557497930) (lf 47834058006599) (lf 47834058006599)) (lf 16510730430) (lf 8412616103305648078876)) (node (node (lf 10625612834976808796176) (lf 2007120) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 16040714443) (lf 3457353) (lf 136354475212840))) (node (node (node (lf 872488965) (lf 963882476215304244) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 87970325725196) (lf 1450033) (lf 1450033)) (lf 1008927826794610844) (lf 116553870114827)) (node (node (lf 1695883) (lf 954873077803057210) (lf 1695883) (lf 1695883)) (node (lf 12819292319) (lf 107762877497376) (lf 12819292319) (lf 12819292319)) (lf 811091) (lf 7822194192156302082076)) (node (node (lf 14564139145) (lf 1035937872303833160) (lf 14564139145) (lf 14564139145)) (node (lf 48933703852103) (lf 909834882237677636) (lf 48933703852103) (lf 48933703852103)) (lf 3260681) (lf 94561490010152)) (node (node (lf 8265006124671624773776) (lf 7305586267904576503816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 963886882651390098) (lf 3162463) (lf 1116987273641361452))) (node (node (node (lf 11074183301) (lf 1026938369496236084) (lf 11074183301) (lf 11074183301)) (node (lf 3691405347) (lf 7305631310497920057364) (lf 3691405347) (lf 3691405347)) (lf 15369789603) (lf 100064887128118)) (node (node (lf 10805715085) (lf 1035945568885194810) (lf 10805715085) (lf 10805715085)) (node (lf 15235326147) (lf 107763145932836) (lf 15235326147) (lf 15235326147)) (lf 2007269) (lf 1116978477548339228)) (node (node (lf 18143888236565) (lf 9150539935839179931724) (lf 18143888236565) (lf 18143888236565)) (node (lf 118760746303624) (lf 13556760650) (lf 118760746303624) (lf 118760746303624)) (lf 3227927) (lf 126450682773544)) (node (node (lf 125905692565667) (lf 747672310303211528) (lf 125905692565667) (lf 125905692565667)) (lf 1761367) (lf 3506539) (lf 8412616112101741101100))) (node (node (node (lf 79791760605864921497911300) (lf 1080989262411497524) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669479) (lf 93468555034646) (lf 135802102669479) (lf 135802102669479)) (lf 13208400242012120989734) (lf 136348770959418)) (node (node (lf 7748434236364146507923) (lf 8486403099391829803072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907571876035) (lf 108863060230186) (lf 125907571876035) (lf 125907571876035)) (lf 16577781975) (lf 1035913683047759900)) (node (node (lf 2214846487) (lf 1117018059967381604) (lf 2214846487) (lf 2214846487)) (lf 121509793849541) (lf 3244337) (lf 1117004865827602472)) (node (node (lf 1035927981061849222) (lf 7305793433487435923464) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 66526426882133) (lf 3539321) (lf 109955995090996)))) (node (node (node (node (lf 1335429) (lf 1116998268757737524) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 7453151215494289850380) (lf 97318390292621) (lf 97318390292621)) (lf 52232909905995) (lf 136348770959400)) (node (node (lf 112711552966797) (lf 9150611981338590085174) (lf 112711552966797) (lf 112711552966797)) (node (lf 483373) (lf 891813891624452122) (lf 483373) (lf 483373)) (lf 1974385) (lf 136348770959466)) (node (node (lf 12416376981) (lf 1008922878185996360) (lf 12416376981) (lf 12416376981)) (node (lf 98531217821735768226848774) (lf 118759604600920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3195139) (lf 9150503880653881835548)) (node (node (lf 12953329823) (lf 5903588682303826657288) (lf 12953329823) (lf 12953329823)) (lf 101553901283135817486237712) (lf 3490125) (lf 1117019159478976552))) (node (node (node (lf 1409392645) (lf 1080976068271767604) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446953) (lf 108861046964236) (lf 62126769446953) (lf 62126769446953)) (lf 15101296856) (lf 15033491508)) (node (node (lf 927828394321723526) (lf 1026930672914726970) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 106115691389089) (lf 10738073632) (lf 106115691389089) (lf 106115691389089)) (lf 2023669) (lf 819740897712701468)) (node (node (lf 972878684649324680) (lf 1035951073020133448) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 44535120437257) (lf 118760409858116) (lf 44535120437257) (lf 44535120437257)) (lf 3244301) (lf 105557411659816)) (node (node (lf 11208532131) (lf 828747002958528520) (lf 11208532131) (lf 11208532131)) (lf 1531272257522516036) (lf 3391845) (lf 954857684640153644))) (node (node (node (lf 73735) (lf 1117010363385823284) (lf 73735) (lf 73735)) (node (lf 100067571941522) (lf 12349243412) (lf 100067571941522) (lf 100067571941522)) (lf 195719848542276) (lf 109960223064122)) (node (node (lf 11879587985) (lf 15033253946) (lf 11879587985) (lf 11879587985)) (node (lf 15235375299) (lf 7969786164642314584102) (lf 15235375299) (lf 15235375299)) (lf 8121147479) (lf 819740900128636956)) (node (node (lf 18143888187405) (lf 1117009263874228308) (lf 18143888187405) (lf 18143888187405)) (lf 927853687049044106) (lf 3244315) (lf 900825483422728232)) (node (node (lf 125355399856260) (lf 7231916385199915925512) (lf 125355399856260) (lf 125355399856260)) (lf 52232641372183) (lf 3359091) (lf 9150666019036560490540))) (node (node (node (lf 106507) (lf 1117019159478976564) (lf 106507) (lf 106507)) (node (lf 105015642742935) (lf 12349259798) (lf 105015642742935) (lf 105015642742935)) (lf 131407143297191) (lf 954873077803057163)) (node (node (lf 10537312403) (lf 7896125303430559924288) (lf 10537312403) (lf 10537312403)) (node (lf 125908377215173) (lf 891809488611885104) (lf 125908377215173) (lf 125908377215173)) (lf 206716307161176) (lf 7379562406379015110684)) (node (node (lf 4228112411) (lf 16442884116) (lf 4228112411) (lf 4228112411)) (lf 120960038027404) (lf 3359031) (lf 1026937269984591912)) (node (node (lf 26940786663433) (lf 107761266884616) (lf 26940786663433) (lf 26940786663433)) (lf 123709622509781) (lf 3383707) (lf 15032860724)))) (node (node (node (node (lf 1597575) (lf 109957203165236) (lf 1597575) (lf 1597575)) (node (lf 95119165653132) (lf 6125012663782550487052) (lf 95119165653132) (lf 95119165653132)) (lf 1558297154224209946) (lf 100059182432267)) (node (node (lf 385041) (lf 105559156588602) (lf 385041) (lf 385041)) (node (lf 532509) (lf 107762474844186) (lf 532509) (lf 532509)) (lf 1974510) (lf 954848888546983964)) (node (node (lf 14564139159) (lf 9150539933640156676168) (lf 14564139159) (lf 14564139159)) (node (lf 127008023044291) (lf 107764890763326) (lf 127008023044291) (lf 127008023044291)) (lf 3318163) (lf 9150548916650155622428)) (node (node (lf 12953329821) (lf 5682263782215928414216) (lf 12953329821) (lf 12953329821)) (lf 6107603027) (lf 3375445) (lf 94561892728876))) (node (node (node (lf 4630814725) (lf 123159530078260) (lf 4630814725) (lf 4630814725)) (node (lf 132503030833297) (lf 82473304375316) (lf 132503030833297) (lf 132503030833297)) (lf 123709823844512) (lf 9060565044)) (node (node (lf 3288473613) (lf 1117002666804314170) (lf 3288473613) (lf 3288473613)) (node (lf 106115624272032) (lf 7969741127546529169444) (lf 106115624272032) (lf 106115624272032)) (lf 2023651) (lf 918820090991247388)) (node (node (lf 85231410240267290920763402) (lf 1026930673317609544) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12101460469257547055112) (lf 972886377069412422) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3211535) (lf 7113965608)) (node (node (lf 12013854883) (lf 720650712538939400) (lf 12013854883) (lf 12013854883)) (lf 121510599237829) (lf 3359079) (lf 1035922479140782124))) (node (node (node (lf 1122439) (lf 131948912263220) (lf 1122439) (lf 1122439)) (node (lf 1387137825643986964) (lf 891794095449096212) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 134155788370116) (lf 117657073008698)) (node (node (lf 1812127763) (lf 1117019159478976570) (lf 1812127763) (lf 1812127763)) (node (lf 55531042021443) (lf 7305793449980110340134) (lf 55531042021443) (lf 55531042021443)) (lf 7986667575) (lf 9150404801462079504412)) (node (node (lf 88521223348365) (lf 1117010363385856086) (lf 88521223348365) (lf 88521223348365)) (lf 113263322349706) (lf 3277089) (lf 1116998268757737512)) (node (node (lf 30239724199971) (lf 96766150443016) (lf 30239724199971) (lf 30239724199971)) (lf 1108004270019068102) (lf 3506547) (lf 963870381587218484))) (node (node (node (lf 1155211) (lf 864791188308705334) (lf 1155211) (lf 1155211)) (node (lf 9076626847213796245654) (lf 891795194960723990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61030076604459) (lf 1117004867103031372)) (node (node (lf 954848892909928580) (lf 1008922877649125440) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182341) (lf 891820490707484740) (lf 125908377182341) (lf 125908377182341)) (lf 136905775325369) (lf 1008911880116764700)) (node (node (lf 10805829787) (lf 1103500666699710496) (lf 10805829787) (lf 10805829787)) (lf 5436465227) (lf 3195205) (lf 117653784674344)) (node (node (lf 1333091880732491784) (lf 108860778528776) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 15101272279) (lf 85765799510027) (lf 131948912001076))))) (node (node (node (node (node (lf 155659) (lf 963875879145439284) (lf 155659) (lf 155659)) (node (lf 94569476931722) (lf 9127460872) (lf 94569476931722) (lf 94569476931722)) (lf 136903762026697) (lf 123155772399644)) (node (node (lf 80999653353768227677749252) (lf 7896107283534492270646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711688377) (lf 10067099670) (lf 16711688377) (lf 16711688377)) (lf 1957999) (lf 1035945571099918422)) (node (node (lf 10256777044239291965446) (lf 1035951072483262528) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412670172896167501956) (lf 972886383511928902) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1999068) (lf 7822320292945868685340)) (node (node (lf 1318945) (lf 134703328395332) (lf 1318945) (lf 1318945)) (lf 6375989319) (lf 3227975) (lf 136347495645224))) (node (node (node (lf 1597587) (lf 1080973869248479284) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 7305631306099873546252) (lf 3154468903) (lf 3154468903)) (lf 14832804045) (lf 109960223064116)) (node (node (lf 1302673) (lf 1080969471201902650) (lf 1302673) (lf 1302673)) (node (lf 106115691372703) (lf 12349341728) (lf 106115691372703) (lf 106115691372703)) (lf 974947) (lf 774704901707366428)) (node (node (lf 14564139157) (lf 8855401035659521736776) (lf 14564139157) (lf 14564139157)) (node (lf 44535120453701) (lf 7969885260326791331908) (lf 44535120453701) (lf 44535120453701)) (lf 3178761) (lf 9150620974244193681436)) (node (node (lf 15100813457) (lf 7969660047360073564168) (lf 15100813457) (lf 15100813457)) (lf 14295916691) (lf 3359067) (lf 123156845461548))) (node (node (node (lf 10000375941) (lf 1117009263874179124) (lf 10000375941) (lf 10000375941)) (node (lf 131954281685136) (lf 84672327663636) (lf 131954281685136) (lf 131954281685136)) (lf 6913024035) (lf 100064886734902)) (node (node (lf 5436088337) (lf 116555346772026) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 96768029491236) (lf 13356277955) (lf 13356277955)) (lf 1728691) (lf 1035913683047710748)) (node (node (lf 85772310036618) (lf 1080973869248757832) (lf 85772310036618) (lf 85772310036618)) (node (lf 119310502109321) (lf 111056983294026) (lf 119310502109321) (lf 119310502109321)) (lf 3277077) (lf 117653516009512)) (node (node (lf 29140078370853) (lf 828753600028393480) (lf 29140078370853) (lf 29140078370853)) (lf 9002984002601856041108) (lf 3391851) (lf 9150449846254446313516))) (node (node (node (lf 40134926016521) (lf 131956428636212) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512784544503578646) (lf 9932767252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 13208400242012121219142) (lf 125351036928011)) (node (node (lf 12013723795) (lf 900825484630753344) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 828759099868315690) (lf 55531042086981) (lf 55531042086981)) (lf 2023655) (lf 963856087936090140)) (node (node (lf 990879889489084556) (lf 131956428636250) (lf 990879889489084556) (lf 990879889489084556)) (lf 1495239061920104516) (lf 3244331) (lf 954875276826345512)) (node (node (lf 127005875298467) (lf 972878683709308936) (lf 127005875298467) (lf 127005875298467)) (lf 1108003719927611542) (lf 3449251) (lf 1080963973643681844)))) (node (node (node (node (lf 1106053) (lf 1035933474257109044) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 6051198665889813790732) (lf 24741897609229) (lf 24741897609229)) (lf 16711950553) (lf 126453166161960)) (node (node (lf 95118293082253) (lf 9150539923744552026166) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638576050203) (lf 7453205266386399789082) (lf 34638576050203) (lf 34638576050203)) (lf 16175194319) (lf 136354475335800)) (node (node (lf 7896026205551422750854) (lf 9150503904843137646664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 56630687899719) (lf 118759604551760) (lf 56630687899719) (lf 56630687899719)) (lf 2015422) (lf 8486403079600620503068)) (node (node (lf 1297071879269629968) (lf 16443441240) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 16040714439) (lf 3490121) (lf 1035953265466703912))) (node (node (node (lf 1409359877) (lf 123158993141812) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605737) (lf 828755799320117260) (lf 35737416605737) (lf 35737416605737)) (lf 12913148743045081579550) (lf 117656804573236)) (node (node (lf 1302663) (lf 963880277192015930) (lf 1302663) (lf 1302663)) (node (lf 105565935550622) (lf 891800692518862880) (lf 105565935550622) (lf 105565935550622)) (lf 811059) (lf 774704903854850076)) (node (node (lf 828750302433935496) (lf 1080973869248626760) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 44535120453641) (lf 972885277557784644) (lf 44535120453641) (lf 44535120453641)) (lf 3326217) (lf 94561892663336)) (node (node (lf 2617548835) (lf 675614716265152520) (lf 2617548835) (lf 2617548835)) (lf 1744981) (lf 3342687) (lf 819749694074175532))) (node (node (node (lf 13221666949) (lf 1035945568885194804) (lf 13221666949) (lf 13221666949)) (node (lf 3691405331) (lf 7453205263087864905748) (lf 3691405331) (lf 3691405331)) (lf 15504007363) (lf 1080963975456096310)) (node (node (lf 11879456909) (lf 15033122874) (lf 11879456909) (lf 11879456909)) (node (lf 13624729795) (lf 891802891542118436) (lf 13624729795) (lf 13624729795)) (lf 2007253) (lf 819740897981153308)) (node (node (lf 18143888236557) (lf 9150611993433217990732) (lf 18143888236557) (lf 18143888236557)) (node (lf 118760746287240) (lf 14496235600) (lf 118760746287240) (lf 118760746287240)) (lf 3277079) (lf 7114014760)) (node (node (lf 125905692565637) (lf 7969741112153366380552) (lf 125905692565637) (lf 125905692565637)) (lf 52232775721031) (lf 3285391) (lf 1008922876306948140))) (node (node (node (lf 13490069641) (lf 1117018059967332404) (lf 13490069641) (lf 13490069641)) (node (lf 105015642841255) (lf 96767089967126) (lf 105015642841255) (lf 105015642841255)) (lf 131407143526567) (lf 963875882433953856)) (node (node (lf 1220629) (lf 900825485704495168) (lf 1220629) (lf 1220629)) (node (lf 125907840311491) (lf 12349472816) (lf 125907840311491) (lf 125907840311491)) (lf 16577781943) (lf 85769020981276)) (node (node (lf 4228128799) (lf 1103490769484300296) (lf 4228128799) (lf 4228128799)) (lf 121509793800333) (lf 3391797) (lf 963886874261880872)) (node (node (lf 126456052375686) (lf 882780299124572168) (lf 126456052375686) (lf 126456052375686)) (lf 66526426882121) (lf 3187075) (lf 112155286782004)))) (node (node (node (node (lf 1597573) (lf 918844280247222324) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 81373255860236) (lf 97318390243469) (lf 97318390243469)) (lf 52232909840411) (lf 94567328546860)) (node (node (lf 6346382602072256233604) (lf 900825483422728250) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 483357) (lf 12349292570) (lf 483357) (lf 483357)) (lf 202317723713616) (lf 85765396955164)) (node (node (lf 10805764233) (lf 8412670170690432434248) (lf 10805764233) (lf 10805764233)) (node (lf 127007083520195) (lf 14497022040) (lf 127007083520195) (lf 127007083520195)) (lf 3227907) (lf 8486457122796149047324)) (node (node (lf 15100813471) (lf 7305541231908302716936) (lf 15100813471) (lf 15100813471)) (lf 12396716465226540187664) (lf 3211601) (lf 136347495776296))) (node (node (node (lf 2483134469) (lf 1117004865827602484) (lf 2483134469) (lf 2483134469)) (node (lf 91880723694654925561987088) (lf 111060070252556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 123709823844512) (lf 15033524276)) (node (node (lf 1187857) (lf 1035937872303685690) (lf 1187857) (lf 1187857)) (node (lf 106115691323553) (lf 118757993938976) (lf 106115691323553) (lf 106115691323553)) (lf 2007267) (lf 85765799706652)) (node (node (lf 972878685320429704) (lf 123158724952136) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 48933166948361) (lf 909835981749305414) (lf 48933166948361) (lf 48933166948361)) (lf 3260685) (lf 112155286732840)) (node (node (lf 11476967587) (lf 7305604282303086018568) (lf 11476967587) (lf 11476967587)) (lf 1531272257522515988) (lf 3424613) (lf 94564040261676))) (node (node (node (lf 188423) (lf 15033122868) (lf 188423) (lf 188423)) (node (lf 3557187605) (lf 7305793440084505690132) (lf 3557187605) (lf 3557187605)) (lf 195719848542244) (lf 109960491499578)) (node (node (lf 1204243) (lf 131956428636218) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 96768163708966) (lf 1613893) (lf 1613893)) (lf 8121147447) (lf 1008906382558543900)) (node (node (lf 2214830101) (lf 123159530258516) (lf 2214830101) (lf 2214830101)) (lf 927853687049044106) (lf 3178785) (lf 918839882200645672)) (node (node (lf 125355869642884) (lf 7305703361494888349704) (lf 125355869642884) (lf 125355869642884)) (lf 65427317907479) (lf 3391859) (lf 100059450884148))) (node (node (node (lf 221195) (lf 131948912394292) (lf 221195) (lf 221195)) (node (lf 7010591510958326464662) (lf 7305793441184017317910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1108016365720846534) (lf 954873081494143048)) (node (node (lf 14295408787) (lf 1008918479602548800) (lf 14295408787) (lf 14295408787)) (node (lf 125907571875973) (lf 108863462883376) (lf 125907571875973) (lf 125907571875973)) (lf 25233924214) (lf 7527136358968959959068)) (node (node (lf 6375596059) (lf 1103500666028621846) (lf 6375596059) (lf 6375596059)) (lf 990904631520952460) (lf 3522871) (lf 1035944469373550632)) (node (node (lf 26940786647049) (lf 891787498379329544) (lf 26940786647049) (lf 26940786647049)) (lf 119311441764553) (lf 85765396856839) (lf 125351036928052)))) (node (node (node (node (lf 1204363) (lf 123158724673588) (lf 1204363) (lf 1204363)) (node (lf 96768634421388) (lf 7305604284502109274124) (lf 96768634421388) (lf 96768634421388)) (lf 1558295504352788506) (lf 3892740107)) (node (node (lf 647215) (lf 123158187737146) (lf 647215) (lf 647215)) (node (lf 434221) (lf 891797393983979546) (lf 434221) (lf 434221)) (lf 16175186096) (lf 123155771621404)) (node (node (lf 10805747849) (lf 963880277460566088) (lf 10805747849) (lf 10805747849)) (node (lf 7896134315035445444742) (lf 891817185193279550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3326211) (lf 85769021243420)) (node (node (lf 15100813469) (lf 5903624711100845686792) (lf 15100813469) (lf 15100813469)) (lf 6107619411) (lf 3391829) (lf 864785690750517292))) (node (node (node (lf 9463472261) (lf 1026937269984591924) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607889) (lf 6051225691885624573972) (lf 132504104607889) (lf 132504104607889)) (lf 1859683) (lf 9329000500)) (node (node (lf 5435957261) (lf 123158993141818) (lf 5435957261) (lf 5435957261)) (node (lf 106115624206496) (lf 91270471270436) (lf 106115624206496) (lf 106115624206496)) (lf 2023635) (lf 954848888547082268)) (node (node (lf 85232590831888008332066826) (lf 8855464086054305038408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12101460473106039095304) (lf 108857960038470) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3244303) (lf 131948911951912)) (node (node (lf 15235080355) (lf 87970057289736) (lf 15235080355) (lf 15235080355)) (lf 119311307415701) (lf 3408231) (lf 94565114003500))) (node (node (node (lf 1237127) (lf 136347495645236) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 7969885233938512265236) (lf 1499191) (lf 1499191)) (lf 134155788370084) (lf 15032860679)) (node (node (lf 10403094675) (lf 131948912394298) (lf 10403094675) (lf 10403094675)) (node (lf 46734412161093) (lf 882796791798988838) (lf 46734412161093) (lf 46734412161093)) (lf 2040055) (lf 864776894657544220)) (node (node (lf 121506840682637) (lf 1117015867252473942) (lf 121506840682637) (lf 121506840682637)) (lf 1679437) (lf 3162407) (lf 918844280247222312)) (node (node (lf 88858040197222780681601030) (lf 882806691161735176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 972895731106496662) (lf 3252619) (lf 100061598367796))) (node (node (node (lf 1269899) (lf 954863182198292534) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 108861718052886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1630363545429098570) (lf 123159530496084)) (node (node (lf 1237015) (lf 8412670166292385923136) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167502018) (lf 107764488208452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905708437720) (lf 8412580074508629049372)) (node (node (lf 12819112095) (lf 16442982432) (lf 12819112095) (lf 12819112095)) (lf 5436465223) (lf 3293509) (lf 123159664312360)) (node (node (lf 1400875) (lf 909801896888844296) (lf 1400875) (lf 1400875)) (lf 136903762043081) (lf 85771235573788) (lf 136347495383092))))) (node (node (node (node (node (lf 548875) (lf 105559156588596) (lf 548875) (lf 548875)) (node (lf 11476942986) (lf 118756383326216) (lf 11476942986) (lf 11476942986)) (lf 14564368585) (lf 1116978478555529244)) (node (node (lf 81000833945388945089052676) (lf 8412616117599299239990) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136352328261814) (lf 6051252716781923729434) (lf 136352328261814) (lf 136352328261814)) (lf 62129856929895) (lf 15033491546)) (node (node (lf 84023517546408279781031942) (lf 1117015865776078912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1630279) (lf 108863999950918) (lf 1630279) (lf 1630279)) (lf 16577847487) (lf 7896107269240841109532)) (node (node (lf 10625612834976808796176) (lf 16443277380) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7449862223) (lf 3260743) (lf 15033253928))) (node (node (node (lf 1597603) (lf 1117002666804314164) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 7453205258689818394636) (lf 4228243499) (lf 4228243499)) (lf 14832803997) (lf 109960491499572)) (node (node (lf 1695889) (lf 1116998268757737530) (lf 1695889) (lf 1695889)) (node (lf 12953575607) (lf 7305793446681575456800) (lf 12953575607) (lf 12953575607)) (lf 974931) (lf 7084324429206577840156)) (node (node (lf 12416458889) (lf 123158724821064) (lf 12416458889) (lf 12416458889)) (node (lf 48933166964805) (lf 891820484667686980) (lf 48933166964805) (lf 48933166964805)) (lf 3211529) (lf 1116978477548781596)) (node (node (lf 15101075617) (lf 81372987424776) (lf 15101075617) (lf 15101075617)) (lf 14430134467) (lf 3391835) (lf 1026915279751774252))) (node (node (node (lf 11074117765) (lf 117653784674356) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 6051252713483388846100) (lf 3691421747) (lf 3691421747)) (lf 15504023779) (lf 963870384875814966)) (node (node (lf 5436219409) (lf 1080980466318344250) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 12349374500) (lf 13624713411) (lf 13624713411)) (lf 1108019663920054450) (lf 85769020932124)) (node (node (lf 86871821664394) (lf 1117002666804592712) (lf 86871821664394) (lf 86871821664394)) (node (lf 118760746303684) (lf 13556645962) (lf 118760746303684) (lf 118760746303684)) (lf 3162391) (lf 6040272936)) (node (node (lf 55528357437477) (lf 7231871349203642138632) (lf 55528357437477) (lf 55528357437477)) (lf 9003002017000365523092) (lf 3441003) (lf 7822320301741961707564))) (node (node (node (lf 9740061023700435124228) (lf 136354475212852) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015777091763) (lf 118757188632596) (lf 105015777091763) (lf 105015777091763)) (lf 13208400242012121219110) (lf 7114014731)) (node (node (lf 14161207443) (lf 1008916280579260480) (lf 14161207443) (lf 14161207443)) (node (lf 55530505150469) (lf 12349423658) (lf 55530505150469) (lf 55530505150469)) (lf 2023639) (lf 123155771768860)) (node (node (lf 990879889489035404) (lf 1080990369439416422) (lf 990879889489035404) (lf 990879889489035404)) (lf 1495239061920104460) (lf 3178801) (lf 1026932871938015272)) (node (node (lf 100066766635142) (lf 101164197330952) (lf 100066766635142) (lf 100066766635142)) (lf 1777753) (lf 3473785) (lf 1116992771199516724)))) (node (node (node (node (lf 1138821) (lf 105560230330420) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 6124985642184786214924) (lf 26941055082509) (lf 26941055082509)) (lf 16711885001) (lf 9329000488)) (node (node (lf 112710479126669) (lf 8486466144289054965814) (lf 112710479126669) (lf 112710479126669)) (node (lf 532539) (lf 7969714100451206758426) (lf 532539) (lf 532539)) (lf 16040911055) (lf 126453166194790)) (node (node (lf 10805764245) (lf 7896161336625625464904) (lf 10805764245) (lf 10805764245)) (node (lf 98530627489893313900199942) (lf 12348801104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1949886) (lf 9150485866255372320796)) (node (node (lf 10805829789) (lf 5460866824533992112136) (lf 10805829789) (lf 10805829789)) (lf 62127843418185) (lf 3375437) (lf 125351439925288))) (node (node (node (lf 2483101701) (lf 1035940071326974004) (lf 2483101701) (lf 2483101701)) (node (lf 62125695672361) (lf 12349177868) (lf 62125695672361) (lf 62125695672361)) (lf 1576312102153994270) (lf 6040223755)) (node (node (lf 1695879) (lf 109957203165242) (lf 1695879) (lf 1695879)) (node (lf 1581121) (lf 108862389141536) (lf 1581121) (lf 1581121)) (lf 679987) (lf 1008900885000323100)) (node (node (lf 972865490509791368) (lf 1117002666804461640) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 48933166964745) (lf 107758448410692) (lf 48933166964745) (lf 48933166964745)) (lf 3178765) (lf 1116987273641295912)) (node (node (lf 2885984291) (lf 82472499068936) (lf 2885984291) (lf 2885984291)) (lf 46734814781461) (lf 3514795) (lf 864785690750566444))) (node (node (node (lf 13221798021) (lf 117654858416180) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 87970862596116) (lf 12282388643) (lf 12282388643)) (lf 15504007331) (lf 105557411708939)) (node (node (lf 10805715081) (lf 125359358771258) (lf 10805715081) (lf 10805715081)) (node (lf 14161600707) (lf 130852890460196) (lf 14161600707) (lf 14161600707)) (lf 2023543) (lf 7527091322972686172188)) (node (node (lf 15944730714125) (lf 1008923978502946900) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 14496284760) (lf 1663051) (lf 1663051)) (lf 3326231) (lf 131948912001064)) (node (node (lf 94569074278532) (lf 91268592222216) (lf 94569074278532) (lf 94569074278532)) (lf 52232775720983) (lf 3457393) (lf 1008923975818592300))) (node (node (node (lf 900799099506311300) (lf 126450951569460) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015642841239) (lf 909828289865531414) (lf 105015642841239) (lf 105015642841239)) (lf 127008828350631) (lf 123158188318784)) (node (node (lf 10182836931262867980292) (lf 9150485886046581620800) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125908377182403) (lf 7305793455477668479024) (lf 125908377182403) (lf 125908377182403)) (lf 16577650871) (lf 1080949679992553500)) (node (node (lf 6375612447) (lf 1103500665089097736) (lf 6375612447) (lf 6375612447)) (lf 120960038027460) (lf 3473717) (lf 116554273030184)) (node (node (lf 26940786663461) (lf 7969876220142187741192) (lf 26940786663461) (lf 26940786663461)) (lf 66526426865737) (lf 3219847) (lf 116553870164020)))) (node (node (node (node (lf 1204359) (lf 954873077803057204) (lf 1204359) (lf 1204359)) (node (lf 96768634470564) (lf 82472767504396) (lf 96768634470564) (lf 96768634470564)) (lf 1558297154224275530) (lf 94567328596012)) (node (node (lf 7526974222789667537028) (lf 918839882200645690) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 532533) (lf 7305793443383040573466) (lf 532533) (lf 532533)) (lf 202317723713584) (lf 85765799608348)) (node (node (lf 12416458903) (lf 8486457146985404858440) (lf 12416458903) (lf 12416458903)) (node (lf 127007486189767) (lf 1507422) (lf 127007486189767) (lf 127007486189767)) (lf 3260675) (lf 954848890023739420)) (node (node (lf 123708011454623) (lf 630578719991365640) (lf 123708011454623) (lf 123708011454623)) (lf 1728595) (lf 3244369) (lf 1117024657037197352))) (node (node (node (lf 2483200005) (lf 963886874261880884) (lf 2483200005) (lf 2483200005)) (node (lf 106114751766673) (lf 9395896332) (lf 106114751766673) (lf 106114751766673)) (lf 15101296800) (lf 125351036878859)) (node (node (lf 1140957193) (lf 109958276907066) (lf 1140957193) (lf 1140957193)) (node (lf 106115288670369) (lf 828753601907441700) (lf 106115288670369) (lf 106115288670369)) (lf 2007251) (lf 864776894657495068)) (node (node (lf 1269787) (lf 1117015866312949832) (lf 1269787) (lf 1269787)) (node (lf 48933703852041) (lf 909835982688829510) (lf 48933703852041) (lf 48933703852041)) (lf 3326221) (lf 15032811560)) (node (node (lf 12013838499) (lf 7231844327605877866504) (lf 12013838499) (lf 12013838499)) (lf 1531270608053633044) (lf 3457381) (lf 123156845510700))) (node (node (node (lf 319495) (lf 126450683035700) (lf 319495) (lf 319495)) (node (lf 29140480991253) (lf 882786896194338836) (lf 29140480991253) (lf 29140480991253)) (lf 195719848296484) (lf 112159514787898)) (node (node (lf 1543675923) (lf 136354475212858) (lf 1543675923) (lf 1543675923)) (node (lf 46734143692867) (lf 101166210596902) (lf 46734143692867) (lf 46734143692867)) (lf 7986798679) (lf 8486322014807327686684)) (node (node (lf 1946329101) (lf 1117015867118256212) (lf 1946329101) (lf 1946329101)) (lf 113263389532298) (lf 3211553) (lf 954868679756480552)) (node (node (lf 56627600613411) (lf 792708306576998408) (lf 56627600613411) (lf 56627600613411)) (lf 103367511432038939215151174) (lf 3424627) (lf 864791188308672564))) (node (node (node (lf 352267) (lf 136347495776308) (lf 352267) (lf 352267)) (node (lf 9076653869361651925158) (lf 882787995705966614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108016365720846502) (lf 109960491647048)) (node (node (lf 14295474325) (lf 8412634137495366893632) (lf 14295474325) (lf 14295474325)) (node (lf 125908377247941) (lf 909823888060923952) (lf 125908377247941) (lf 125908377247941)) (lf 206716307161176) (lf 7822284264148849655836)) (node (node (lf 4228112407) (lf 16442900502) (lf 4228112407) (lf 4228112407)) (lf 120960037978252) (lf 3350935) (lf 116555346772008)) (node (node (lf 1333091880732508196) (lf 7969885227341442498568) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14564384981) (lf 85765396856843) (lf 126450682773556)))) (node (node (node (node (lf 1335435) (lf 1026930672914726964) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 7453178237092054122508) (lf 3288719403) (lf 3288719403)) (lf 15101305045) (lf 9328607284)) (node (node (lf 81605370723245044590002182) (lf 1026926274868150330) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 434205) (lf 108861986488346) (lf 434205) (lf 434205)) (lf 16175186096) (lf 1116978477548240924)) (node (node (lf 12416458901) (lf 1008923977697640520) (lf 12416458901) (lf 12416458901)) (node (lf 8486466154191170060422) (lf 108864402407486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3482023) (lf 1116978477548650524)) (node (node (lf 106113677893777) (lf 7231790284410349322248) (lf 106113677893777) (lf 106113677893777)) (lf 6107586579) (lf 3490133) (lf 900814488306352172))) (node (node (node (lf 10000343173) (lf 1035944469373550644) (lf 10000343173) (lf 10000343173)) (node (lf 105564995944592) (lf 6125012668180596998164) (lf 105564995944592) (lf 105564995944592)) (lf 6913040483) (lf 136347495333899)) (node (node (lf 2214731785) (lf 112157300195386) (lf 2214731785) (lf 2214731785)) (node (lf 106115221553312) (lf 828755800930730020) (lf 106115221553312) (lf 106115221553312)) (lf 2023603) (lf 963856087936040988)) (node (node (lf 87421711769747) (lf 9150611991234194735176) (lf 87421711769747) (lf 87421711769747)) (node (lf 119310502125765) (lf 13288210502) (lf 119310502125765) (lf 119310502125765)) (lf 3260687) (lf 136347495333928)) (node (node (lf 12013887651) (lf 828752500516749320) (lf 12013887651) (lf 12013887651)) (lf 121510330671253) (lf 3424615) (lf 1116987273641410604))) (node (node (node (lf 1368199) (lf 125359358771252) (lf 1368199) (lf 1368199)) (node (lf 30239992635415) (lf 108861583835156) (lf 30239992635415) (lf 30239992635415)) (lf 1099004218327990436) (lf 15033491514)) (node (node (lf 12013707411) (lf 7527172407557188288576) (lf 12013707411) (lf 12013707411)) (node (lf 55530505183301) (lf 891803991053746214) (lf 55530505183301) (lf 55530505183301)) (lf 16712130791) (lf 900805692213379100)) (node (node (lf 121506572181645) (lf 9150611998930776129622) (lf 121506572181645) (lf 121506572181645)) (lf 44535388921925) (lf 3227943) (lf 954873077803057192)) (node (node (lf 88859811084653856798556166) (lf 891813890416492552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1108004270019068054) (lf 3375481) (lf 123157516566580))) (node (node (node (lf 1400971) (lf 123157516599350) (lf 1400971) (lf 1400971)) (node (lf 9076653868811560468630) (lf 111060741341206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1630363545429098538) (lf 123159530528852)) (node (node (lf 10256632915856606773254) (lf 8412679173491640680512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7822338331541218279556) (lf 13154844740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136905708437688) (lf 8486367050803601473564)) (node (node (lf 10671579287) (lf 1103500666968145956) (lf 10671579287) (lf 10671579287)) (lf 6376005711) (lf 3342661) (lf 117654858416168)) (node (node (lf 58827831877675) (lf 111059801817096) (lf 58827831877675) (lf 58827831877675)) (lf 14564384969) (lf 864776894657298439) (lf 900825483422728244))))) (node (node (node (node (node (lf 548883) (lf 123158187737140) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 9127575560) (lf 1417261) (lf 1417261)) (lf 16711885013) (lf 117656804573224)) (node (node (lf 81000834017446539126980612) (lf 900819988146356278) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228341787) (lf 6125039693076896153626) (lf 4228341787) (lf 4228341787)) (lf 16175194343) (lf 136348770959450)) (node (node (lf 14429642899) (lf 9150666030031676768320) (lf 14429642899) (lf 14429642899)) (node (lf 47833655337027) (lf 13289062470) (lf 47833655337027) (lf 47833655337027)) (lf 2015470) (lf 1008916278163341340)) (node (node (lf 1297054836638056464) (lf 16443293766) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 13893198023) (lf 3342663) (lf 131956428636200))) (node (node (node (lf 7158066364012550996100) (lf 954875276826345524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468971) (lf 7969714092754625363980) (lf 7449468971) (lf 7449468971)) (lf 14832738461) (lf 112159514787892)) (node (node (lf 1302667) (lf 918844280247222330) (lf 1302667) (lf 1302667)) (node (lf 12953575583) (lf 882793493264105504) (lf 12953575583) (lf 12953575583)) (lf 974899) (lf 7379472334386467536924)) (node (node (lf 14564139169) (lf 1026930672914874440) (lf 14564139169) (lf 14564139169)) (node (lf 40136939708425) (lf 108864805060676) (lf 40136939708425) (lf 40136939708425)) (lf 3227913) (lf 9150666010240467468316)) (node (node (lf 123708011454609) (lf 7231799291609604079624) (lf 123708011454609) (lf 123708011454609)) (lf 14430134419) (lf 3473755) (lf 1035922479140732972))) (node (node (node (lf 13221601413) (lf 123159664312372) (lf 13221601413) (lf 13221601413)) (node (lf 3959873587) (lf 6125039689778361270292) (lf 3959873587) (lf 3959873587)) (lf 15369789635) (lf 123157517230134)) (node (node (lf 9731940489) (lf 123159664312378) (lf 9731940489) (lf 9731940489)) (node (lf 14161584323) (lf 7305766427282834440228) (lf 14161584323) (lf 14161584323)) (lf 2040053) (lf 1080949679992504348)) (node (node (lf 1286173) (lf 9150666034429723279432) (lf 1286173) (lf 1286173)) (node (lf 110514207752328) (lf 118760812511306) (lf 110514207752328) (lf 110514207752328)) (lf 3211543) (lf 15032860712)) (node (node (lf 55528894308389) (lf 7305658325498614562824) (lf 55528894308389) (lf 55528894308389)) (lf 9003002018649834291348) (lf 3457387) (lf 1008916279237083180))) (node (node (node (lf 9740205138888510980100) (lf 125351439925300) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107957927) (lf 84672461881366) (lf 101717107957927) (lf 101717107957927)) (lf 13208400238163494748198) (lf 136347495383051)) (node (node (lf 14161240211) (lf 8412616123096857378880) (lf 14161240211) (lf 14161240211)) (node (lf 97926681079912863791333380) (lf 891806190077001770) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023607) (lf 1026906483658801180)) (node (node (lf 2214846491) (lf 131956428636266) (lf 2214846491) (lf 2214846491)) (lf 1495237412451287052) (lf 3211569) (lf 112157300195368)) (node (node (lf 126455045701766) (lf 12349145096) (lf 126455045701766) (lf 126455045701766)) (lf 48934106603593) (lf 3506553) (lf 105557411708980)))) (node (node (node (node (lf 1204357) (lf 1080969471201902644) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 7305577262904345001996) (lf 97318390292645) (lf 97318390292645)) (lf 9150593986187843240136) (lf 131950724382760)) (node (node (lf 95118293049477) (lf 9150548930943806783542) (lf 95118293049477) (lf 95118293049477)) (node (lf 483381) (lf 87971265249306) (lf 483381) (lf 483381)) (lf 131957436235982) (lf 1080990363735162982)) (node (node (lf 10134659209) (lf 954873078205808712) (lf 10134659209) (lf 10134659209)) (node (lf 98531217785703672605851654) (lf 1507408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3162371) (lf 1008918477186629660)) (node (node (lf 123705863954589) (lf 5682227753418909384712) (lf 123705863954589) (lf 123705863954589)) (lf 12396576851988690042896) (lf 3391821) (lf 126450951569448))) (node (node (node (lf 4630585349) (lf 112157300195380) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 891789697402585100) (lf 62126769446957) (lf 62126769446957)) (lf 123709890961569) (lf 9328869428)) (node (node (lf 1695903) (lf 123158724673594) (lf 1695903) (lf 1695903)) (node (lf 106115691389105) (lf 111061412429856) (lf 106115691389105) (lf 106115691389105)) (lf 1666396739890462770) (lf 9150359765465805717532)) (node (node (lf 972878685320429716) (lf 1026943873765376072) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 48933703852101) (lf 13153992772) (lf 48933703852101) (lf 48933703852101)) (lf 3195149) (lf 3892740136)) (node (node (lf 2886000675) (lf 5903651732698609958920) (lf 2886000675) (lf 2886000675)) (lf 48933972254741) (lf 3375461) (lf 900814488306401324))) (node (node (node (lf 1105927) (lf 1080981565829988404) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 101165002522644) (lf 12282388627) (lf 12282388627)) (lf 1876069) (lf 105562444922938)) (node (node (lf 11879456905) (lf 126458870415418) (lf 11879456905) (lf 11879456905)) (node (lf 15235342531) (lf 828759099599880230) (lf 15235342531) (lf 15235342531)) (lf 8121147495) (lf 7822239228152575868956)) (node (node (lf 1946378261) (lf 9150548947436481200212) (lf 1946378261) (lf 1946378261)) (lf 58829979623499) (lf 3162395) (lf 136347495383080)) (node (node (lf 125355869642914) (lf 828759097586614280) (lf 125355869642914) (lf 125355869642914)) (lf 48934106488855) (lf 3482023) (lf 1117015864433901612))) (node (node (node (lf 1138699) (lf 1080990361923141684) (lf 1138699) (lf 1138699)) (node (lf 100617327796375) (lf 101165136855062) (lf 100617327796375) (lf 100617327796375)) (lf 135805726941351) (lf 954873077803057159)) (node (node (lf 10182981046450943836164) (lf 7822338327135587500096) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125907840344261) (lf 882802289357127728) (lf 125907840344261) (lf 125907840344261)) (lf 2039929) (lf 1116978477548388380)) (node (node (lf 2080595991) (lf 16442785800) (lf 2080595991) (lf 2080595991)) (lf 112713499443340) (lf 3522869) (lf 123159530078248)) (node (node (lf 22542605918217) (lf 882780300064096264) (lf 22542605918217) (lf 22542605918217)) (lf 1549304248486510664) (lf 3416479) (lf 117653516009524)))) (node (node (node (node (lf 1335431) (lf 963880277192015924) (lf 1335431) (lf 1335431)) (node (lf 96768634470540) (lf 6051225687487578062860) (lf 96768634470540) (lf 96768634470540)) (lf 1558297154224275482) (lf 1116987274916986924)) (node (node (lf 7527046280383705464964) (lf 954868679756480570) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 532525) (lf 882790194729222170) (lf 532525) (lf 532525)) (lf 202317723467824) (lf 864776894657396764)) (node (node (lf 12416376969) (lf 954873079279550536) (lf 12416376969) (lf 12416376969)) (node (lf 127008023060679) (lf 15973417070) (lf 127008023060679) (lf 127008023060679)) (lf 3285391) (lf 9150539909450900865052)) (node (node (lf 10805813393) (lf 76974940848136) (lf 10805813393) (lf 10805813393)) (lf 5839167571) (lf 3342673) (lf 819749693805723692))) (node (node (node (lf 4630683653) (lf 116554273030196) (lf 4630683653) (lf 4630683653)) (node (lf 132504104607917) (lf 118756651761676) (lf 132504104607917) (lf 132504104607917)) (lf 15101264032) (lf 126453166161972)) (node (node (lf 2214731789) (lf 1080973869248479290) (lf 2214731789) (lf 2214731789)) (node (lf 869299194036617376) (lf 7305658340891777351716) (lf 869299194036617376) (lf 869299194036617376)) (lf 2007219) (lf 900805692213329948)) (node (node (lf 50031738724379) (lf 8486529204579442917448) (lf 50031738724379) (lf 50031738724379)) (node (lf 12101460473106039095364) (lf 111063962566726) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3162383) (lf 126450682724392)) (node (node (lf 11476983971) (lf 7305631303900850290696) (lf 11476983971) (lf 11476983971)) (lf 1531272257522401300) (lf 3506533) (lf 1026915279751823404))) (node (node (node (lf 581639) (lf 7114276916) (lf 581639) (lf 581639)) (node (lf 3557072917) (lf 107762072190996) (lf 3557072917) (lf 3557072917)) (lf 125909316706469) (lf 116557561364538)) (node (node (lf 1812111379) (lf 125351439925306) (lf 1812111379) (lf 1812111379)) (node (lf 55530505150531) (lf 12349390886) (lf 55530505150531) (lf 55530505150531)) (lf 7986798647) (lf 819740901202378780)) (node (node (lf 88521223397517) (lf 9150611997831264501844) (lf 88521223397517) (lf 88521223397517)) (lf 112163810721930) (lf 3244321) (lf 963875879145439272)) (node (node (lf 56628540153895) (lf 7969786148149640167432) (lf 56628540153895) (lf 56628540153895)) (lf 103367511405016791359471638) (lf 3473779) (lf 918834384642424884))) (node (node (node (lf 614411) (lf 1117024657037197364) (lf 614411) (lf 614411)) (node (lf 9076653869361651925142) (lf 107762206408726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1108012517094375590) (lf 123158725189704)) (node (node (lf 14295408773) (lf 7896161332227578953792) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311429) (lf 12752191550) (lf 125907840311429) (lf 125907840311429)) (lf 25233924184) (lf 864776896402423836)) (node (node (lf 6375596055) (lf 1103490770692259866) (lf 6375596055) (lf 6375596055)) (lf 1695823) (lf 3547567) (lf 1117009263874179112)) (node (node (lf 1333088032240467976) (lf 891787499318853640) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 123709622509769) (lf 85771235524636) (lf 7114014772)))) (node (node (node (node (lf 1597579) (lf 1035937872303685684) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 6051252709085342334988) (lf 3288719399) (lf 3288719399)) (lf 15101305037) (lf 105557411659783)) (node (node (lf 1187979) (lf 1035933474257109050) (lf 1187979) (lf 1187979)) (node (lf 368669) (lf 10335420442) (lf 368669) (lf 368669)) (lf 16175186096) (lf 774704901304713244)) (node (node (lf 12416360585) (lf 8486466154184659615816) (lf 12416360585) (lf 12416360585)) (node (lf 8486466157489772093574) (lf 118760007204926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3514795) (lf 1035951070067343388)) (node (node (lf 123705863938193) (lf 7305577260705321746440) (lf 123705863938193) (lf 123705863938193)) (lf 14430150867) (lf 3359063) (lf 954857684640104492))) (node (node (node (lf 11074084997) (lf 116555346772020) (lf 11074084997) (lf 11074084997)) (node (lf 131954281685164) (lf 7305604288900155785236) (lf 131954281685164) (lf 131954281685164)) (lf 7181475939) (lf 136348770959412)) (node (node (lf 3288473609) (lf 123159530078266) (lf 3288473609) (lf 3288473609)) (node (lf 5033730115) (lf 828759099465662500) (lf 5033730115) (lf 5033730115)) (lf 1859795) (lf 123155771719708)) (node (node (lf 711654513434574986) (lf 1035937872572366920) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 110514274869385) (lf 118760544075846) (lf 110514274869385) (lf 110514274869385)) (lf 3178773) (lf 112155286781992)) (node (node (lf 15235113123) (lf 7969732104954111623176) (lf 15235113123) (lf 15235113123)) (lf 9003002018649834406084) (lf 3457383) (lf 7896071249239915102252))) (node (node (node (lf 1630343) (lf 126458870415412) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 111060607123476) (lf 34638307581975) (lf 34638307581975)) (lf 134155788124324) (lf 15032860683)) (node (node (lf 14161191059) (lf 7822320312737077985344) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 108862791794726) (lf 55531042054213) (lf 55531042054213)) (lf 16712130775) (lf 918820090991296540)) (node (node (lf 720662262378037388) (lf 126458870415450) (lf 720662262378037388) (lf 720662262378037388)) (lf 44535388921869) (lf 3309863) (lf 1026930672914726952)) (node (node (lf 88859811120682653817520134) (lf 909828288926007304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9076770979996205891734) (lf 3408249) (lf 1035927976698888244))) (node (node (node (lf 1663115) (lf 100062672142390) (lf 1663115) (lf 1663115)) (node (lf 12953526455) (lf 10066984982) (lf 12953526455) (lf 12953526455)) (lf 1630363545428901930) (lf 123159664713814)) (node (node (lf 10256777031044682629126) (lf 123158187950144) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412634141899923931268) (lf 909835988728627270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1121531563521802424) (lf 864776897476165660)) (node (node (lf 12819095707) (lf 1103500667773452336) (lf 12819095707) (lf 12819095707)) (lf 5302214727) (lf 3162439) (lf 1117010363385823272)) (node (node (lf 90067113590792198824411146) (lf 972852292208951304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16711885015) (lf 954848891969896476) (lf 918839882200645684))))))
set_option maxRecDepth 524288 in
private def p15354 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe7c1e04bd985ea11725ebc5b90b192f56276810907ea0f725e9c2f108b12f462248026979f179c27a4bcd85ce15e42c94bcb8bbe13d25e4c4c90a052f1e2248447004d11fe03b807508fd067e2458435031f067c0c780b0978b03d41e04bc3846e12825e0c12302c1127611b849c840706cc1014bb780ee01d45d54bb18bc217125d5c43f0901106e1cc841a96cb109c5b280b100f2058a5d4cbb708c915560c2855501052e9e023809496bf01240e84b438062014c05b8b350b8e15142964b3582a2020a599c4c903a129b621081648be300ec04a45ef881210da0bac17504be03f22f6c5ed06fa0e0c59945ed96860dec59a45eb8846132c28142cf884a140a166c2cf059a13122f1c2c905f9176e0898a6c8bb3122c28345d789ca142a2aac52f0aa917565c8818686c30d84042456785860bf22a8c0ff0a8a14fa299c0ff0aa204ea28ac5430a29059e06c81670a6214cc2a4855901fa061412d82ad0555056e0ad850285930b2416384c4817313942834033843e07b405c8033041a159a13dc39905b60ec2139c273097a09ea2b3c0710acd173e1be83928b9701c45d445c782d22f022dec1691761131e19a8b5e80d30144034406580a20192033c05100cd076e02a81da810f01c4043413b80e604ea187c057061d020e0388082861b015c186431180ae0c420efc05503bd078602a81e083bb01540ee410580a6041207fc05301fd040602981008207014c08140fd80a603f2042c07101090226038808887f7131c1fd45b38bc617522d6c5e30b79163e2f185b28aef17bc2c745138bb6144a2a0c5db0a8114de2f585368a1f17ac287456f8aee15ba2cec5ad0b3916462d685908b1716b42c545c18b9e171a2dfc5cf0b7d16262e785888b6b173c2da451b8be2146a2dcc5f10b8116ae2f885b88aeb15d42d5457d8aea15f22acc5cb0ab115e62f68578895f176425745d18bae12ba28dc5d1095d002628d80088a2b145400445138a260022287c50f0011289605e805114492e3e06c8b8980a62e22280c4c70a01025e03c809688b7132422d41e580ba07921a9c07f06a50d5e03f835683d301740f441e780ba079a0f5c05d03d5080e03e82028783132c1e0410b80b6042a04ac0790129117e264845e88bb132422e43c789960f1a1e1c4cb07850efe26583be878b132c1e2406d80b201b227ec4c709f913fe26384fe827f01ec09f414380f6050a18ec05f06390c7e02f831e8637017c18d420580fa0812525c03f070d28965d5806489f702fc5c743fb87f6137c27d4a11944a052c0a48a10944b28940a68a4a8b2f05c45d3859703092e9e0b8805504be2e9a2a7c52d0bd6153a5e0c0d501f92efe0e38b56977b06c40e84bbb862e0f7a29ec059007e01b204ec53d013904e602a81389773102421c45438b96150a5dbc5d30b752ed603e80b086ab01fc1aa4239847202c22e1c09d0b8603fa1acc07f06b12ece05282429763014407f4b838a4e165229bc5370139174e2f785d3095d0a2e02881ef005a019209cc0d902de01d4145825f02722e9c2a8c5490aa11446004809d17061442107c1b3041d2ebe0d982168b0f15d42c34bad851e1b7229cc5390139152e03e854a841f01f4107820297572e440c24ba980a202d404180670a4e14c25d3c0d901f9173602e85cc974b0e641d841ff80ea07fa5cbc28d11d522864508295051a1fda46dc873051e236a450cb9711412e8e2b980db02c92e865d087f68f770a3c3dd4ba1851a20325cfc051017a05a40c280fd0b2f15242ab45358b2e15d429a4b9d8196084c11e46eb851e1baa049c0790196084c04945618b9e15825cdc1a50871147e28f859c9733066c21c4b97851e20322d2c5ef0b4917862f185e08b3717bc2cd4b9587f210ca39cc74b051e1ce20a2c17d02892e4e0d881cc8d470a3c351455d8bb615725c8c5570a4f176c2934b8f80aa07c401580648a5f17b4297455f895e157c2d74093808a024a5c6c1a1057914ee29d809c8b07176c2c14b8b81b2145a2b3c083046614bc2f685668a2f145c04e45498bb615222e1c5490bb614ea28bc5170a7915162f585448a9706dc10245178a2e152c07e455b8b86156a5c4c16f01f92e1e2f5855a970b01f40d982048aff17ac2bf4b838bda14e20a0c07b02812e060bf85728b8717ac291455f8be21742100c07d0401146628c855e83a717bc2e141cf839e00440e9414580f603840a24565846602742b285eb0a6d17360d881e48a3b14742e6457380f60512290c4ed04fe04241268276837714842b941b9837206ec2624b65884e2d92201c4c7080613ea28fc51f0bcd2dfe084827896fb02341ba4b7b899e13c25bcc0eb02592dde2ef856b8bde15aa1eac4d506160f525bac7b7051e1e922b8c5f10ae12dce07a816096e3132c1cf83f5084a03d41e04b6f87320eca5b6c4df07fe2da22eac5d5095d168e2f885a296d7034411e4b69898e13ea2cfc5f10b3d2d9e11d80b096cb0674046816288b3132422c4b6387ce2d861cb83b086a3003c01182fc85970b2c1a84b5f865227e25aec5cb0a952d6e25c84bf07b9140626e85008b5317ac2d443e1898e136c27f438780b2033c036435180fe0e1c1a843db87c212ec1ed4b59884e140a5abc4f308a62d562ef85b18bde16c25a9c4b516a3107c2814b4f869e106a1d0c3a10746009a19bc30b066d) (q (ReplayFast.packedGroup 6 0x278c196811d07ea18c208ec11d086d267e02f8b10865b017c4cf832d14b60cd452c432d865a0cac530499f80be01644d1899e93c7017c52989e287eb01644ce83f50652280a4cec32d185918c65888bfb00be016c02c89f513520f3433f43f580b228121dec321133a0fd431889eb13da0cac193832d13fe0ef459549ff93d627b44ce83f50c620cb41958aa5161527b64ce83f50c6227ac190805f13da0ccc19a8b21160a2c024f6c05f06422c0c59c8331160a2c8a4f5c63107ea2674190805f00b2278c4f589f513e60cbc58289e893d7278c02c832113d627fc1918b0513d927ae4f1805906420ca419289eb160b0ef4552c11d08710ef600c800b077a279620f82fc93c7017c02c89dd13c60ca44f0499b8032002c26584c9060118c6318899d00b2048c4f246318c622672344caa506562a9a318c05f0c62048c5824631865618c233dc01900162f24180463182462c321fac3ff0d1630ac31883e513361a2418584cf0cfe13c42ef859b18620c9c1f283f50cf530c63188c2f985e267233dc3b70cf5266e318899d133630be02c812313cd266e1ff832100be0064005812314460eec207899b060118c631883ff0d16016433d83ed140a0ffc345867b07da30ac616c32b169530ae4ce863107fe1a2c02f80590cf60fb4615805f02462c1a318c99d01ea180c14e8630985727d4588cb3d066a2cfa4cec05f14ba26741958a6295f713c457cc51b0bb9268e4d183291341000e2c2858316ba14ec00180fe95ab111422d4a89897e12e41ef49d993b227322c5c58b0bcd29be02f8b3c94a72c4c1968b0694472bf41938b0694370c9c57d4a078792103a4ebc9d71512053451149d782a2052450d49af86d6140a4cdc4e90a9d266602c805f13ed0dd60488374931f02ac00a8b59027d26364c7899b131a052c4cc498f931e26440a689ae931f05440a4898e937719ac4ee49ad80b2279a4cec05913491a0e02d80591359182602c89ba8af31a243048c2a8a4b00bc03382e70af2149233bc43d08a10f561cb83d48cdb0cac1988a528ca3267c191899c8c47188c14786508cd70cac1988af88c8f017c02c8b410656281a303c2450c0d18ae0f681ef13ad181e21e8be509ae157a1ffc3ff169a181c02d8a828c13191c34481d70c11181e30383cf0c55191626d8b688c57017c5a046078c0e0a0c02d83ff00be0f6c33582950c55181e1ff805b00be0f6c02e8b11160a29bc56a83cf09fe137427086830c8a075c30343ff87fe0a0c33682950c610ffe1ff8c2d09fa137433f867706161a2233bc40d0ced30b602f8b0493b307b44ec465d8cba0a3c3184abf83e207bc55f4c2b80be01741858ade8a9f017c02e8361888a11da06bc0bb02e6053420983610a9e035a09dc2c506a5035e06b814d027530a62738508984f06e40f2410582de036408241e184460782299c16f01b205242994c21818e01b25edc2950ff10fc61fb843081b7058c53680db0ae504361f88bdb086604346104c25831e19222d3c5c10b4d30760d2812c96ef177c2d884508d1f121c346c4e30a0d19a616f864b887e1142324c421086915b627382a50a1512ae16e8450894f129c2da8453094612ac2798b7704b1129e2b685e504b2129c2794643888a11621ecc4ed07b10c0e21f830308f5183e242844108f5183604882168c170ba41798026815300740f286130bd215bc054864b0c1e187434740a98c2617a42b786430c1602a4306848f090a2c5a321c6130bd215bc054807f00fa190c5728b09091e1a3423c8b168c87184c2f4856f0152123c00e81e50c3a2c5c24286488c3b075c56b46158c2601e403e82190c86187412281c1183a19a426984f3053a177c2fd856b0c2a03ac12c4c1d8ade28ae26d84fc8c2b01e403d819902bd184e3098c1d0c2908361068a2a9753075c5d44c23871a124a309c2910c2530861cf84e507b9307e0d282bc9823120c28644af895e303e2ce83b086e3109c1b8477187fa0f722b7c7710add184e14786128ee3304460b8c0e8c7f01e403e82168bd301e403e8237042d15be141863f0c86307c30a856f0ee217ea2b7cc1503823084075861d048a09642b785e91835308603c807d00f6057c15a8216983f0a4460e4c1780f201ec60b4c1d8536187260dc4d309e52f6e20e83f117b5282e522814b1415306621f8452982f10840d08162882b0d3c20a463f8c7e19a260ac07900fa0862609c01d03992cce03c800d00fa00742818b330431098e10b809f048506ee13184f3037617a2608c293051e17da607c28f0c6530360cc82b8981701e403d84210336058a31fc28f0c7d090604f824089bf137c1ff84fe8ee30a7430e475d808e025a0dfc7710ec60b743ae41bd837a06fc2624c098362079a0bdc17b01610c7e1c5831e855705ec15982aa980f28b40188a50980b10fc5ab4c0388aa30065aa84f297f7016c5fd4bff892a2ff628e85e497f7017c1ed4bf98716141a2e1c0530b852fde27584c497eb05f4070810a97e7109c048816497e312c42814bef8842140a5f5c28317d52fb6141840707c12fae20583e097d310845cc4be78dc20a6444b4be5887a114a5f1c199084210e25ebc0db027d0c0e228858f0b890bee5eb836680270bec009830297c3166c2d8845109520ec25efc2f1073e0f0a5eec2f1078d0b1e25f845b08b2013416382fc97b7) (ReplayFast.packedGroup 6 0xa3435944df8fee0a4c36244c78d6a0a4c3f344b58ffa0a343f444798d6e0a4c3f443bb817a0eea06dc42101b5101e1be842c84bf134412f43ff80622cd21fac0c30b9d0f8e01485ca86eb109c1ba43d7807630821e9c28309bd0ee62208480875f0a54147864c87571784279436b834219221b4c3f3077d0d6e1528c2886b30ff41ed432d976213d2184c4c304f1078601f8b92835f06bc0f04049809203e2183cbe7051a0a4c37a430196122c5c23c8ae484bf0fa41cb83d6841f10741e041d981a210da09cc32b0271061e275844508e505d6067824282af055c50184c71409055e4ce8b10823b0b8c16f875a81fb031c2f840ef889a009a056c4cf087a2ddc27940a195f213ca042c42702c9002e00586830142002c02d832b14fd01c625a84b107c5013e1918a008033055c04a401589922d42005c25f023a05d40508127002a0da4056800b0032017402c804f0c1227344fe835f01090066190836900320c041b483210c610066050811d02ea097c00a8369015a002c09380d500e20f240778169018603fc2a48557003103be190899b00b22644107850280e30474050817504be00541b480ad001619fc1e886468033062c14c81868017049c06a832100ba0164027801900160c1c038803113f627244dc837f058205a40a880b7010a0d6c17e83ab0802101c077832d0a7e151428781d90b8d0216018807101aa05a405b80fd01090c1e1908059132a083c31840ad803202b41ac40fd8a6214bc2a4830901fe026c18380fc8613151c1848538865b03542e18537079214fc1964309861203fa1b4c0150d090ce605b8554865b0cb4077401581420054190832706560ce4281432d8756103a00ac11d014205d412f80150656049c55880a10656097c08e80d506420cb41dc820f06d2035c2de83ff140d0da600c800b05fa0d6c01583690a8d0cb6050832b01570c9c597401586560c9c0938321015a02ac00c8015065a107c1808421027e0d4c5538b2d152e2ca41e884130a650da6297808514690ce64cd8982865b0cac4c4850285170ea4262425f87ea02820bac175135903f6018807101aa05a404280b70a6214b42a485130a6e076407e420f8032002c1b583d282eb02841958b0e81af05dc1e880fe8143017c58380a1133e035a050c127014104e6593833116790286050805f1559028602f805b06d2028409c816914f504e606b811d017a017c02e81870aae149c09c84fb15bd04e602f8af281430ce453780d7066204e41b4811d017a00ac07583210142017c00c800b04be03540b48175055e061c2ab823d0a822fcc07783ab05fa2c9a0bac13901ae153c08e825f01aa0da405e802b01d6017c10782ad065a0eac21280ef02ca14fc2a18b9d0a8a14a40ba828b158d0cb6190811d01ae0da453783310272153c12f80d5041e0ab407580a100be00640058b2705fa2fcc11e425f80be016c53d420f80be2e7c12f8b1c82730da406b811d017a03ac02f805d00b60164095812d075e0cb456e8a79153604e415682af0b2e2c6a09cc05b00be29e401584f900b6017c53c805d15ba02f405580a105162b2c11e8213041e081c5178ae7010604e40b38b1a865b0f9406b83310c0610041fc840b0bfe1804302839709a20cb4278454f80be017456f44f982d202f42ea4369823a02ac02f8015028e05241b4813f15350da608e814701ae0cc41d7836887a70ee417e43af8156005409f43698292051c02f80a1001625dc4eb8a95135e025219cc11d01d6016c02c812a82b714bc04140d780b2017c02d89a9023a277406b815b136e05a406a80ff0a92155c4f980c3030e051c061805900be016c4d4816901aa03fc2a48557015600540c3813f035305244d9408582a202dc042415b80be01640ad812713e9056e02c805f064202ac05080190016056c1d583af07da27a417e836907a60ce420f81a905061a2a1e9c05900b60f945bc43698642056c1d580190016017c02c83af13d20bf4213833980be01644b5850282b7016402f8339132625ac050800b02b60254281805f00b20dac4f9832f13d1056e02c805f00b60ce44c983e501d604b402c805f12d6056a19cc05900be016c4d480d506d226cc0b7855106710da605580150ae5035e02c805f13e6035c26389f4867300c40a680ee86030064005841d13c9035e1808401067100de01b80d686730c0402c805f12d62d44190801900160bf4342430180b2017c4ee805b13520da44fa83210032002c19c84f9080e0a0434283010a9e15e219cc05900be016c4d4836913320f4c345833905a61a1219cc4f10b160ce21b4c3cd07d60ffc345411d823a0da461749a3936a26e419189b68d0b017c02c89f913e20c8c501467b864626aa249cbfd09250eee2ea806486d319ec1b483bb0d090da61b4805f1445263e2f284f6885710ac2ba854c8cf70c9c1b4811d00be288c0918a5686d30da408e812314c619ec02c832b134919ee33d868580be297233dc3690777048c08e4369823a0da41dd8a5086d30c841b4867a8c63266c28143bd8a9a15d421643698642266c08e83bd00be006400583b905fa107c1b4898f134618c457f86851521268e02c801900160ee417e899b131e0da420f89df13621a1620986848c630c8400c800b023a0ee417e8427002a0cac07c8a4e8a3f134427a432d8a3e0ec208ec3bd00be))) (q (ReplayFast.packedGroup 6 0x75c2344b05817e01a2130c425178906161238260817b02f40c28b9100cd017e02f805906912c0e2d881d317ca11f623e81c103f6085228bc2f10c8513e623881e686e702441b943ff852a13e205bc0b707fd043620e810c83bb014c28b400380a6000a032c0650002077257fc3fd06912be611a80b0892f125c2794af38842137a43fc87f0fc12bc602582fc95df069c56f420f8802083a573c48b01612b8e2858adf854e02c24a9c401173521fe147887e8c1318244a945cf8116173a527ca2f149d031e0638096959f111c1768458945728ac22f4acb898212e413b446f88de1312563c4eb08ed0e8e1d18572957f11240e4845a90330a3c40c4abd884e2ad61fc843095632a9c556c44908b5256e276895a92a30a344a84aa7840a0862552c28d0f3123de47b83e907da2382105cac5145a082c5724a9b80da04b22f3c4e90bcd0836571820d15790b1603f82c4952f103c5894a959746058a548c04d08b10b16162802694eb22bc1f688be939f0a6c4e740ff81aa03fa539c237043517b61c085ec94df117c0238a2a94c308dc10282148c932f0c0e6405b80b606040728649021527560f388f892a30a543f8489393aa2bbc1938af08b4f169c4498950938713ac51784c48e9f0a443a749bd938626f455f8ab494b72004147889694af20e414788be94a709e407284c4949f13b42f34a2f849a28ba4e7c28f0f69270e4e189ce945f093c01346c58d8a201a515c2fd088e116a4e1c1f303da270a511c2851625281e4f38aeb03e22b5a0c6c13d01e206340af4a0189da0e9c12784c4920b1cf414a875891f313b45bf437181220dc2139c10904e5239648288f907da23924e7cacf157e273a408c25105911a2e3458295051a1fea345c68b102127fe06e80df09890dce213837293f715cc0af418f831e02c404580da93eb1fe4146880e91ef237c1f588f6934f29d44d3832b14e527ce3fe84ab887e12aa1a6c1fb069a12024a7c43f08f51de61cb877892170b8c48545c7890a171a485c2df1215242617182df1211067e210819f0a0d169e1cc839b129d112e2d38b4e883311ec2d3841881df13a4262844b01dd27b626981c5887e07124c7c4530b6a263a4ccc4d31331264e2788b55183106760ce80b08f831f044c94135826a058223ec43f08f927ae22084d7090a04560eb84648223044408a816093d30ed4323864a93cb207414a88e686c70d3c1b149e38c8e11524acc2e312b1277e02681cc8757133c1d5860e8a13138c2844601874a180224bcbfd092d256e1d284c486db0b4c1b64283850628aa1f0c40d07c112a61a78b4f095211ec499c4831265158e30584588a2b049c5e0451385b62d8a239c44508e50926241850681db092c124851501d907fe2458498835b06b4289856303fd11ce18b847292ab0e645a740118022009417e494d899211145fb4935848a134c130491d90ca206c1f688389223244448e8934922325344aa83eb122124761f483ed123924d649a83e712b52736220848508f91f6626984d10fb11e863d082971005065e0cb8165018e04b21f0c28307c126e60298b8a936f109407a8405078d06760ce82ba933b03d44ce49b588ee11d41c5831a85eb0bd422c47c185360a543e049b3858a0d5a4d8cb2d16760c9c50049af96aa13c24d6cc010c9525664ac864a93570b7c3348959981e16da452c39911270e5c4ac46a58d4a224c45246a5852a0a74352499f884e2df24cec19902c9266e14d86ac9327264c4034999848a2bea4cac2e317c107160e28b5693270a5c3d14991883e10c23cfc79f053e1aea27ec29f0d61137626e84fc8b5716ac2ee4989887a133c5ab4983848a135c28d4977899e1f7a17bc45f08b60bdc5e846c1852a1b024b5c4ed02120f723b8c4ed02121dc2499c4db0a0d1a9614d86a4914b1a7c14b86b49147141c241847a9133133c27948938532224a354c29b0d51224e14f879a8fef011404a475b852a1afa393c29d100d1c5e24184988e03210c14e87168dfb0a5437e46ff8d720a643ff46038c060d4a24dc48309351bd61718b6088e713a423945f9873202822fac5f5053a0a3c2fc45f58bea0a4c30d460189ca131223cc479053a2eb22ffc6010bfd12d625a8295051e224a375c28f11451b8614687f48db71fc414688068d8f0a54362c28f11351a2e14788a48d0b0a3c44c468383320aea33fc2ef06e919261d280268143110426780a08c8f16742db460385a2180a196c4cf065a183a318c6c30532202a304c3ed126505f6177864281c305f4070813e8c0b0b4c3214603858a1162256c4ad0765180614e82950e0117fe3648299102117c614e87268a8f0a7439243ab8756171227ec28309f914a629485468bcf0e9c26245e1853a1bea2eac43f177d129e0e384a6802f005c10245cf846a086a2e5c5cb051e0a5444b45cb8fda0a3440045c78616118a2dec5b30b8a1202298c2df16c5137e29884de8b2f0bbc22e458b8b3a13445e745798b3a179c5bd455785ee15560e5845c82f305e40584551853a1b9227dc52d09f5153e09783430255152640482990d81151e36282991019150e3fc82930d8d14fe29f8541853a0a3c372453f8fe20a4c35f45398a6614de147829d0dc114ce35d82930fd914c614e86ea8a5b0a5414e828f0db514a614a829d0dfd143e3f982930d8113ee26384f98532) (q (ReplayFast.packedGroup 6 0x30c0018b068113302423080a700f201f403d87e10b9a096c3e38343067e0c8404d8099167a022410381e0813302642c28b5d02062e3c550409986220b041e78b46811302645748a31166e2a74112835f02962c740b38088800705a41bd800303ba036455040df81be25340e847e1821e047c53847c78236047c55146ff8c160742376c6ed0de700fc5de46ed830e0cfc321404b8092012c22e45438dfe0a542a146a385260a3c364463b8616275a23ec17708f918e626789ae8bb30fb43e3458b80b200f44ec453d853a0a6c35143578b162afc305413b897a130423a40f9871204ea06ec3fd021204bc07c8021074e03741ab89d4819b033429e45a9850a04ba2c5c58b08b103e6084812f056e00f407c458b978e072c22f4563957e158a2bcc3510095150e14e86f28217150c147829d0dd9038e071810a837b12f426181bd040903de07b84b38fde0a4c35e40f7853a0a3c37140f381e603dc013435789d20d5a187c383061d000e06180028727030c1c9431d89660c722a9c41f17e11036140840c852f081c14b4529816a20421f9c2370429064613f819082b30fcc5ef404382b2010a26cc4e50bb112ee1278a528857107c5dc40ff885603fa064c0c9174d00660648018808b084c02244938b52154a184c4bb061111a64dd8b00863b12e4260831c86db10f41f4836c88a310145ee4433884a2dca068c0d110c1061626b818487ef08ec2504369884a0da21b6c45116c10cde26c830b08d109ee5ff84f2826b03ac09a419387da09ea068c19301a2107420f883f105e0f94204840b07f2208443a884d0b16144a068c19301a2102c43a40d183260f940688873066e10d4219884d07ee175c05c810d104220fc1c6882f09260eec1b6857910d9124e31c863b15de3094294436d8712215c1b68ba48867064c26883e508121004410883f09e2177c2cd85311792219a19bc3370fc215b45d0433783260cdc24184d301a221cc1f2849309e10cde0c983e50a0e02e434684b9109a21b45bd85e50b1210242008821107e0cdc16982df08b2219a0c9caf30866064c0d2880c83272bcc21982ad15c1034606883e50d1e21b4582882f0326208420583f9080221d4426883f0af2144a582cb051645191e1fc83da88a3191c22841938812034631c863b086e128424c80d103262b9a4a9c41d12a52c8e20f8434960b0694570c19b0a512b4e27483de959b038c128444b869e112c23d47bd851e1ef2512c2470ba528260e78baf03a1277e5b682848ecb0a3c3a6475f82d22892126c4c1049e09342b144ff95be175a1ddc4e3091a141a08ec2ef08bd025604a811d0ec90b36166831a837f05a41dd411d837e025416d875e812b04740df40438192010c04a431d859a0c721abc3fd17750b46168835689c32b8456681ef1411103620684e109fd1eb617184508b870c5c1b0455b854a175a13bc4bb098609da1e0c4b917a50dd61f486f483bf26b40edc2d306e9032e0788bf2812f0a443f840458196011404b8b59012501a60d88c09039e277c321400583be00b4034400386f605a419483cf000600142e14003865205a41e78002800307c41e0800103b511be235846e83c713ac0f18474878307c4582400380060c32187c3d10621042e0c0810a80bb017413784c5059203941d083a885830b0418740698ab601a203ac075044a14ea0b2c08b02c909861e0826117ad0a5e1c88291052e1f9a1c8c29505360a3c3d6408381760d7c1bc839101052a2e2648bbc820705a41e7810287270dec19483928097012c07c42a386ba0a8a39bc737051e1d22033c0c1066a0e4c5c18066872314d41c845c38b86000c003c00706192a165628ad703de279a522c40b16d129060c98436947704a40b94a1d85320a3436e4a1186560c8c4f846818842066c5dc467d813e01e403e8243042d18be33e83e90d010ece1cb83e9076517de31785f70c4e18ec1a7807f00f201ec5088a3b1516054450e4a3b80fe01e403d8a1114810dbe03f807905de0dba302c60516c1288631f81cc9417282c51d4a1f943e2a140a68a44941f053451049d793ae283a012c0250046094200bc219002e2ed24d7c9af0c95155617c8554950713245414ac385c6192a547c84305c620ca080c0d50201077e0d581ef03bd2a0e10981ce949f0a3c43e48d987ae292c10b419d95f206722afc55f08a121c6438828f11b110661a78418822b135c08a4a498116086a523c22908a50b3e26582ce93b327fc01348a3887e0d3c32585af0b72228a4e0ca4f004d06160eb818482e705cc4ec89c082e705cc0f881ef158505ce55d81f315a504fe0b781731505014e028805300ae26a2063c421027d00ee01d80c6873f0e7c5ea46698cd20fb44d744158736105251fc10902610f1621283c486d30e7c1b44a1982a2052450c4a3d836209c40f241ed958a2bac0f68ad6941f28fc5074a0d947a283251fca49029628fa51eca3d0296291a134c151029a2a3a0dcc1eb03ce09a40dc456f84fe15ba590c16901792c6e160837f061d204601480668873100421c471f804a008c408469b807e11640e845b58da61a6c0eb871e836f06dc0f24565834a10da15bc10902650a8e1bc83908323064415182b688fb03141be856488a710fc2da85c108fa114a162c04d05892c460bb83cd01fd2c361bf82c106192c2e159850a88d3) (ReplayFast.packedGroup 6 0x2c48b843f069e19bc3398671055a120c2458249129e0d5416b82e50b8a17242c785ad0b222f942318465035608941cd839d121a002427f858704760c340a8838306ca106409b803315e908c61278945087e0e64171864b046216bc26684e70a36091c444424f87320b8c133824912b208c424183e909ce1394127891e84cf0b8c49f843d099e0db42af8921048e156c443424f85c610f4267836d0abe091c05c888283c3249c489893903c224dc243824e83c30d3c1cc893d0882133c133848306b6221412385d10b8212040fe81e084cf0d3c23d85c50ada16cc1238884849f0a440f0c49d0f9107760e6821d039a02b40ee81e10d1e0b8c14688ed11d623a431c88f7045e09261a7830283bb07740e6c0ad116222a445688b9116a073434788b2839b0b8c1b688ab09ca08c2056c1d1015a09240e68818844b16cc123856d1101073605681cd049e08ac1128248849f02b4124828f01a1073605681cd049322d445888a9115a08ae171834f12660c0a056c0ad03a103160628510815b02b41154231869e0b8c12440ad8462206400980ad0462073414782e309c6228c068424984920c0a118c8b5116222b445c834f05c60e6418189590906093a056c26f05020b8c056892b1286251c4a0834f06da0c0c491822f890602e2056c2e3045e24b40568928845f0b8c1188399045e24fc4ac83e5052624c45f1870a845f0e641718677045e2a64133814514ed08c6118828d11c60a34475834f04d10a064938939127a24ec49b8399069e1214196844108960f9409b892f17d21c22137c8b5116222b445b88b3069e0b8c134c4850605099e2db859d0b5e168c1cc8ba5082e0ed41e68177162215342ba8407165d093e45483e9017222aa117c43d0cee08bc2d74231851a23a2117c289050e146c58c84cf09ae0a94444422b91520896147881484130824453421d851a238a109c1e11151082614688dc83c30a3446f41dd851a239a0e8c8a7051e204a0e6c28f1039060e48c890b127905e61528c0c82eb0c9c56d41678882171a02fc02d0ebd002e005805f0cb9056e1938aaa82a30dec186414b8122086a02fc40900bd002e005862282930e5c57d413f883a10c2081c1f3139502ae0818a0301562cf209cc4c1097a130c6138476820704e450889f8820310941e340df8552175a05bc7cd07d21f2a04cc0991415027e03d81788133287c0a88149142d017620e83a880b3016401f81b11516000c03681e5013e0294604805d08da02641618a2f016e0c6a041cb31167e0c8c5a5405d820200fc0d88a8b00060794036809f1812020c235809909d601740e6820701be096c06683d7023e04a45408ab3146e2d0c53241018362000c01f806d1812020c04c8a8b03ca027c275846b00ba04040668aa3007e0734103825b07ae29c45a18a2c820304040908a5082032c4c06fc059007e06c4545800303ca01b404f83e5181213ac041846b014a033404c805d01be07440e680a302020b24262858b074204bc1408437122104061f28267145e093c280812f159e01240c7891080bb042402e4083836200fc0f28083181103fe03989b881bf13b41ef8a89098602da06cc22b04621f42043c37906be0e3c29a8086816f256c4e04003800606c46048099807e0744222869a81130fa43bd40838362061c0e8406f834a17ba034c7950e5a08bc3ac400380de000c53f8117161d000e01f81b103a2152c17882e9036202640f3846100d2020c190833f000601bc06c837b011201ec03c80b7147229f45358a6914ce285416080c5006208240a6815b0b0102de01f801b0b9a06c40f38a8b021209bc1d4846e81130ba404c85cd0362079c235806901060cfc03780d9007e2a2c02c860b011203944e1408983ce11ac230837b00ae0c8453e8a6b14d2022403b82c1018a08745338583027e14ea04cc1b10131020e0d88083013307940d886ed03cd020e07c82ef0de501a60d8803f181217340e886ed05d20bbc04c803f068601bc05b80ff0b9a000c0d881d105e20bbc1748069040e3024376846b081a084c19f8a8b00b2020c248817501be0ad40d282b3022609dc50a8a7d13862b4c1af862f0cf1020e19080590202044c51c8a1514fa02240188a67029a020a080c321149a28a45578089006209a404140ff9566044c54040b78b9a000c01f81b103a20bbc1748069040e3024376846104260c8419f834300de03641bd818301be12442448353016e0e4c1fa8b4c816f0c842ca85930b0614bc1608a5f016e28ca06fc5cd02ea09fc2a78a3d0571036653d8117160d01be0d8806f03c9029e0928b0681370494589406f80060d0c19f8321007e06c412d806f14c62d2c59e83cf020207442a682ef0b0e2c345a280f9030e079a037c1b103ce0d0c190846100de0dec04d854d0b0e0c3c18883cf1699026e376846b04b6000c1a1803f151606c402c8b8f03a2026c08083cf01122a8204dc089148501be376846b00060d0c19f803f151606c402c8a5d03a20ba41778089153a02640b78b3706f22cfc03783cd168102661c4835280df2cdc0378b4081130ba403d860b01ce270a037c41301fd000e00185cd049e00fc0d880df03cd000e02c81b1058a1f842e6825b0f8e0d0c19f8321007e1bfc03d8c0908c2000c59e8b4506fe0262001c08900de01ec08f87e10b9a096c3e38343067e)))) (q (q (ReplayFast.packedGroup 6 0x1ada252c2990d750b6607681cd020306f416c825d02010b6616c815101da0a5c27782850cfe2a5a050c4d309e617742cf85e50b7e209c4148813014220b216cc0ed037a09740a884ef051a0a143f584d309e6177c2cd84a505a626cc16c44a588b20b44584834f10a50b6658484f5099505460de80ed02a2065e0cb83fe82a309740de828d0fe1040614c86be81db06f408082d9052a03b442483e9107503b626984f30bbe074c2d8843f135a2d5c5db82d30072070425283e90f5a20a407681510f411296269843f16ae26b401c84f30bbe074c5db80ed093f20d41f588150d02114624f883885b304040de82d904ba152426984f30bbe074c21f89af13262edc01c80ed89a613cc2ef859b0bba0a6418385f301da1af216cc45106d903b61cb82d9076603b428d44518202134c0de84f30bbe0a544c981c1135e0b4c0e9843f051a0a5c0a8856284bb0a540de4101852e06f412e83ff07ca134c07a82c102020b4c4d684d084bb06f412e82c107fd09760de83ff09a2134c27985df03a616c412e89af05a60a544db854e85f3102458941bd898e1b140de81cd88422f220cbc421033603d4200845102c204045fa82f9032e2a6a0dec4d309e6177c362819b058212ac0de84c3039a2fcc14b41cd91ee166c0e684a489871b14210819b058212ac0de816117ea13bc20485a8837b134c27985df03a6166c2d880eb09860ecc21f864b18320b8c47881bd0b0d12ae36282c111f6134c27985df0b6230642cd854d1001129647d88fd11ce144c47a41cd8b3616c425584a5039912ae47784ab11bd161e401829b0f7d160614c875a8aeb1c9c37c44b7848a12da296c4271791131e29684c68ad70a542a445638fda06ac3f5454f903612ac41543698c960b4c21f84d30a9e0da42b18bbf100d158e3aa81ab0ea5153e21f854f177e27cc3ff454f8ea612ac3a8454d838e095c3aa83b30ead152e46b81ab117914ee237880a896f091c3f3444d8bc22022050c39709a6028212ec993087e26bc0dec1c105a60542050c44101420c2c233825d04bd062625b81bc8187030c0c441e3889a078a175c4e517f109b622382ea81c709b40714001843e0002002c1ef000913fe51d81ec84c30e8c130418982da06221b9c3f90ac90d3627f87ce82cf13540b3415182a20d341b94535980a0342297cafd160e0c8c58744ff8bb21f2a252c669094a26aa27acba516c22112274c4e90dd6203a274c28d17b5134614a885c86db0db444e828f1011130e47e83b311f510ae0d2842a8897112c261869e89970d3c41b44c385221aca25ec29d0d5112b614e899a893f0fa44234413853a104c350448b8d260a4c3974489853a0a3c37344818c620a7437e430d957e06060f2841682bb0c3436086fa8277130c25e8c27027503a6553815d097e130425c80e90302142a23bc6e1101511be1478295113d0d660838358827312dc09c446d941a28645078a8688d7134c4bb440d899e1032232c29b05221fca231c46305220a3c3cb44638f560a6c3e9439183020f6a1b0c3610fe60a443d2429787220a5c552879a88970a7c20cc2930f31105e27485c288270a6c27e42e5848e0b92206c4d109a6223210bc21704290bd622282f4880f1c7c17e43f58e620a7434b421d843a127a1b0c28f05361eda175c2eb08b109d6273827f04e90b0e2228361058626d21f1c1090c8d083e32182ed041d0f7e3d382910fe90f3e14d828f0f71096627a85df0b3615ac2568258879b069435243c785e2117a1abc7650e750226044876e8007000c22e420f888a0be41ab40f3842603cc10743a584de11621d0c2f1136d0e4e1188346871f27fc09842178fee085a11cc45f05d608e21baca4b09410aa627382a90a150db614682950fe50d961b2828f05361caa1b2c72f05221ca21abc4cb04260a02001c003068d0c461698b60861f0a3c466417984fe05e20bdc1a302f50c3614c829d101103be1d280ee86070b8c4d642f78ae224d20dfc401037d0ad615a8702837f10840cd8a6d02c20f5c0a2812c805b00b40df42e583fa16f2004c00908f105360a683e2858b184c12740bd82d200bc05e4009859e0022012c02505990b06212840117310ae614e8706850f136414342b58e1a0fa4382409f813e0a7414f879c813f1adc14d86a68017002c04f40f3801603ca159c00b06ad0a260058562849b002c12640ef801603ba143c00b09fd05ee005817a833b002c0ce42818016270a137c00b178d09a60058ae284cf002c57c424f80162b7a11dc00b15cd063e005818e8473002c17b42318016182a115c00b047108960058b64843b002c5b340b1801602c2013c00b004d084e00583a0841316ec08a41e183a616ea0eeca1d0de20a743fe41cd839a23720cfc00b09ce067a0e8c2e306d907361ba88e0815f002c0578c24835726545e540db838e181a051c14b170a1832004c009096a036c149828f05220024312879d0d6e02445ac84b11036002c05140db8016194c3f4829b053a1ebc36e809116b212c445780a38342036c05180af15c505460488218815b14745238494801300241418209042600244f280ad043a08ac5cb40ad915a08ac45a400983a202b40e681dd0d1e002c0f080090cea243c496890912520db448d892509b213fc0d3803387f210da004c1e10462246448a84cf00120a4424e87c48013) (q (ReplayFast.packedGroup 6 0x5d656a80a102ea091414d828f079e1ecc2fc87b082eb028414d87ba8143010c05081cd01a22b54081413592aa04d45b740a18086028408ac4251791028601c8bc309de010c01c81cd155a2b5405480a1123a0fdc22f823103fe1d740c6821c81432b5426984f10bca16fc06883df08821c5c08a4097812e1e8a021c30709f605d4021832d060e13ec050817594e60fdc5d3845e814302840ba8412814305d41838aad09f62984050417582ea13ec18383f708be2e9c539844a856b03f40b9417582ea0c1c27d83f708be2e9c53984ac82eb0c1c0218aad02ea13ec021830709a613c42ef859b08be2f0c16982b882eb13ec27783e507da0a7403782b514c202e43098175086d0c1e0858307066a0a743eb80d1053a1f6c1a78ad507561f7a19ac6d70d9a1b441a78ad507561b52183c335053a010c1b484d3060d0da619a829d07360cd426984f30bbe0a7412283690e360db61cc85d30876116a1b4c33509a613cc14e85e50b7e27ac1478ad50dd10c1e27985e50b7e1c5456a8306866b034424582d9066a2b54361433585262b543fa42b9865a0a7414d82b886670a7414786ca85732e94355409f813e0fb4196410390c60b6442f40a189fa1e5a021c3c7066a13ec199836905722b54539823702060f9402182bb05420e1c26984f30bba15c41ce89348087032402180a0820713ec19a82b907e606dc53983d706da08dc4de83690666040c09382bb070e13dc2ee8571054224d456a839d853a16d215cc36906660ae41c3c29d0da50ae61b4833305720a7438742b986d20ccc15c8333066a0da41ce84d306da0e1c114838d092d0e7614e872086d30ccc3ee833306da13ec19a84d309e6177c0e9882b06d22b541f9885f03f6214c068834f07710da6415886306d2125c1148387843608541eb81b702e50db61b6838707370a3c34a4387853a0db61998734866b0db419a84190d3d0db614d844a86d30e3440d433586660a743564175832a05d2199c95309f50cbe29e844a865b12f43cf429f853e1ab414d86be853f0a7c14e87a281b321bc42c884f0fc611041cd8a250ff101a606c8068845b006c00f83a8803303f400c812c81b3036448380d904590be646782c985b223420e8c5a503a20be451282c9065e1dcc3b6841106590cbe3b587750ec610543b643299182230c46282d910f50c963a587490e7e1d343a087450e860d3c1f4832c8647091c5d44319855e142a183c6990e2627ac36741bb89a6091c0dd4303869e0612116c22d0f850be621f84410f1507463ba878d0ece1e3c0e8877c83c3152c46141858c1e07844f54151888205440c242d9983616ac4f542c987321de2104c43f16060822125c0890f11087611d821c83b7224c12581da84c722941da418384c6060a0a0c14102fe142a145c2c905150b5e45f83e9118d056e4d186890662056a041c08305ae2cbc1948b2685af0cbc1928b3c84c7098c4ab82db05be252a131c2dd05be252201ec03d070d077e00981de82730c6409c4099813226320abc1570ace07ba077c5e701de009a12ec66d14aa0c9c52c424b86620cac57642338ca226820f7c1ef04660ccc1978a02846727c419a8b2e844f2d6c22e41ef96622d2c1988a04813302640f7846c837b269c0de867b1351013e4f7804f13ed077e05580088207040c31589bf03e22b02081cad102062ae20bac1a7047502fe0ba81de80cb02fc10f82330ad2149c2ae806483bf27244e28323138d05d60ba833106562b620bac17515b9076e4e8832313a506f6198832714f106ae23481ab143627820d6c769069e1e0a0d5c66b0646276a0a8c2a118220452086c2df13c614c201cc039021a1f541478878821b0a5414687d281db01e413140a188ba12fc1e14039914200e405080ed0a5a0ffa076c297007202841ff84d303be0db2050c297014200e429684c68143028401c80ed07f22642076c0a1007215d42698abd09e6177c48085b103b6192a01cc039021a1a9201cc0ed035600e40e683fe81db06ac01c80a101da0544183854309a613cc2ef85b1158615aa0d5c10d01da028401c83f9060e150c0d5844d035a07741f684ef144506b6186848109de0a140f5861d07e906ae18384d3060505461fc8be8821b00e4210819b172a0282076c039021a028201cc7c1007216042ba803992a200e40508b7109de239426981ab09e60c342ee80ed100e054448141ab89a62404279843f0bbe16c40d587ad11e506ae40085d50ea900e64a88297007215d20cbc029067105462208983073223fa01cc4d309e2177c2cd85dd0072028407684b702a20e645d2851b088214ec18684b505b61ffc147889482a31a144024101982a08ac52480b081db2dc452d4039852e0284269803901da113418381ab0a8503b61b684d309e2177c2d883688073081c0508b710a86057426989af05ae264c01c84f10bbe074c21f85dd02020a74149861f100a0d3c076839d0496146a080c4d3135e0b5c4c9803909e2177c0e9843f0bfa1ad437b828f13320d3c1ce80ed976e253c5d582270359028612e80a101da06f4080819702a20a6418383e90d790546080849f07d20fb4340881682031144080881b07421602080c3eb108d02860768101002a04040a880ed037a0b6412e84ef01420a1417c40a1894a134c27985df0b3612ac4148605014112ae14c86bd0a26) (ReplayFast.packedGroup 6 0x2e41568147016e2fd427b85df0b6200d415e812300bd00d64c58129081e0c8405682d308aa25ec4ba897112de00d459040ad864202b205cc2bd084e051c0b082250a2a0444075805f01120bac038405f857a047c15680b900bd01be06e8095002e109c03740dd812a005c21380d997e2142a044c089094e1142061c60d029606cc5af40bd81222fcc10382ad028e02f45898aa315ee28b4090816b067200a44f340bd823e048c5598b1f146e28140b5819681730af409180fc80bf25cc4b6897d00be25e2037c2af00dd02be04a81a11646005e04a82cf002e070405780b9051e22ec43e84d316ae300c21f82e3118502e63ee84d30a6902be05783e517c60252057c017038213dc2ef85b1183202bc1478455017222f41698095089e0b744db80088173005c0e0844f09ee177c057898f09460a3c2d88c1903c102be00b81c109ee177c2d88c1901a102b64bd898512de02f44ba409589f602542f584df015a02bc14e84d3087e0a3c5df8694815b0cbc26f80af09a602e414984f30bca037408580ad0906121434687f481731afc05c829d0172025420f84df087e113c199828f0a6e134c12281010cd21b8c1f880088173025426f844f015e14cc269866908560022057c333037d028614786de813f0a8417b4095812a0a7404a806d03820a4c29a84d30fa5025604a806d0382064204ac6b109a601b40e0853480db005c27d403d80da00f460f408f8782100a02ac2a504e901160b780fe805b2a0c0224023837209f200bc0a102f204cc057802d004608d402a848d002d015601d80a1026602bc01182ab013e0b3c15782a7028e0ab40548b15158a2a8c133836b02da0ddc587808f01860f24249842c804702bc0168133014218fc011848d0279008e05081330c7e02bc01685050542081c15681eb0b9e09a41c4836b00462c545758ad703da2c245878055043e1d1c03b828f08fa06ec3ee4023815e00b401d80a10a0a04cc31f809f0b9e09a41b582a70716008c04a840d01b1025604a8aff03bd025608b812907b500b6346802c802f0a9c1278079002d00b601d80a1015e00b416782af013e2b144c08bef0172023e20684f30bbe025409a81750206071c187402d8d1a02bc01d80a1013e04cc15381eb005a008c0f68b1702a20d5a011c425056204bc07a8433011e2e0413083a30046101417f83c4805b00ec050809f03d600b428384cd09ca036627985df026a025406c8175864a02240e840d982060a3c17c409591a6236c14780d8805b051c0d08b8d17c61a0408c84ff0252004c04a8ac914ee27c40168aa8827b173c12740af8076028404f81330d06143405784830452142c266813c815f305c5f48409080202bc0048013033a0e2c04541518e72121439b41038206034209ec27b11a60a3c4314133807604f40ba8360813f02840bc80a1013e08dc2f485cf0d060a9c11d849c813f04f4099809f090e273c1b2846b02a105d64e780d10f46118c4f6836482671a3c04f817502660d920bac365017210340a8c0d108c60f7c27981c50bca17743cc85bf0ae2054209ec36b014315b429f813d02ea02840e38191832213cc2ef85b11832137a0c8c4d30665028605081750322120c19780d1036e134c0dfc7d305261ac20dbc4f30bca02b4085419181721f640ba84f30bbe16c406884b30322254c2994191887e2b0c08087d7048e1faa0bac03b0293122428740a18ada028409ec13d09150286050832e827b0a741cd4133838e26241e7410187d2052207ec96d12fe07cc4be40e9853a1b7a06ec2370936114a050c23707e629cc0db82b4813f00ec5ba803b08c9022e05581290a5d01be4c08502808703d40df403b8076027c037804308b611241028219042a022c121409f808601bc04f8aad08b630541598bc903fe040409e80e8813f010c167845f00de00445378aa6810f02ec043406f80760a5a021c4fb0077010c0bc853f00de00ea036c27f034a037201dc04302f200ec15b829f12a6027a01dc13307ca010c01d80a1084a064407a819904c2058201dc133008613bc01d821b01fa08742e7808f00da05d207ec03b0266010c277821b01fa0f9410e891103d20424113403b8266010c277809f043a18241a68a7502ea09fc0fe803b0402083204fc09f0267010c0bc8256825f10944ce404b93fe012a01ec1a5021204bc1fc803d0265095e12b832f056f08d422f8ba71561095e56a80a1059e095a050c0a1183e14fa12bc0a109de095c54b804301422ab44ea84c108b5095e021821d84fe307a097c1a507f2042409740b785ae0a4405b417587ca24440cc817483d30f94488857904fe28fa0bac27f056d028613f80438142010c09aca4f0fb9028601c813500860284269817508be13cc2ef857705a608740408747051e07a4399421d843608a456a827b0e6e12143c241e986ce1e141a7878082eb2f0c3c34097939e025a021c1cd008504d60508364822b04d406840a180860b3c050811503d22b5402184c90142134c0ba84f317de177c122836d043905d608a817507ca010c01c80a1048a2f8c56a81e912ce258c2fc896482eb05d422f421d92c20b644af4175814204540ba81e9851e2b54194417595aa0284169804302ea13245f78abf03d2134c27885df0b360edc5d282571576075c4af418d91962e9445f4115808604540ba8bc30071))) (q (q (ReplayFast.packedGroup 6 0xbf422d82c707f201fc0468351008201f4264801f009204ac07184c4803f007c264819f0e3d003e0e6844508920234003800f008200dc200807f099213042f183f9063a02ac0ee4037880201fc3248a2a80470914044400f801e117c0e581cd065d003e2648bef000e102c222807f009a00ec4388047088e02342008af1001e0fe418e8449008201f401180370286026a01bc03b088a0c741688449006d008e003840b088a01fc026803b10e2011c223808d08022bc41fc831d05a21124020807d004600de09580e103ce01d401b402380fe013401d8047088e0234003840115e2003c22283f9058e102c020807d0992046421a8285037221c418e82d1004600dc03a817f018d00de392871d0e22011401b409b94e609fc0f380f081332a4422d4041811a01fc03e84c90132116c22f84c10972010405785e281330dd4046c07d0bdd02065f784fa80ff2c8c03ec07d000f001c24c407d885e2f2203ac09913ae21c43bf830b0ec101b60d38195077602c201ec03d0992042c5f78862807b13a44318869007a213c036884107d2147c2ef859b00ea14c44114075807a213c036884107d221a428f85df0b361bd42158830807b21a443184e9002e09fc01e406d90c6254c4fa40518392072c05b40458e320c2c3864037869e2cda013c41f084201b2010c1090042009c276824d04f1009e03f8b0900f228b41b78b0f06be189c14786548043009c01083c9064206c401b8461062e060412d8051008a01ec03e807900fe28b44f38ae516122c1c54980b516360dfc2c2858316ba0414538827115ee01ae0b88074808b132401b8445004e06c40c0802114020c5c1c940379812009e22d84bf0ee200dc010802715aa116c22481e7150a277c1fb80a9050d00de08e803b07f600dc39680271786241201bc11d00760fec3a7402b8502309a013c11d00760fec04683fb023a00ec0108abf08be116c169843b0972111443881e7156202040138215005608bc5428319006d00ae3c987950ed206b424282fb08f5009e04081fb042205cc3c987950ed227342e48591035a0d9a010c02108be116c19f82f306862a24013810704dd009e010845f0686116c19f8a89023a00ec1fd807d00f2086430b8117041500861fd8059007e009c010807b00fa01e403f836f182617a45e4802b04b604240228125023e00cc0ac815f0851011656b8b0f161228b45728a9314e20de405d8223008900ae03f828500722c243438691069e19e2010c02700420fdc1434021804e008406784a08043009c010803f04de0a24015402780b2105c01f83fd01360cfc013807d182603b42b780a907b20424184402781360ba4010806b05de009c3ae833f07fa175c1c883db021e044c4fd832e8137016420b809b007e016400e807d182603b434d856f098223e4054409b807e0e94010c021067e0d62010c3fd020e0e9c1ee802109721a6a049c0a10d71021e06a83d1077a035a033c5230a5100de27080fd02e500c61f383d4805300a403f83708053066405e400b82fa180a003c029086e10c400384211322002c03680cd027e00c40268156806310dc4c884310842002c003806d019a07ba014c431000e10dc21081a503b9002e21884210c8a15942ff40078942002c00384370346069411e8031060a0d240928b14801710dc005830501360d22005c4370346069401b4007932210c401480f9086e10840d181a5001601b40038037805600c621b84310842264401480c91482002c60a821b04560e2c0538348800f0c8418283cb07de16842bf8007161a0d2409285da805708f42504029886e2904218842100160d140d1838b079a3054058400b932200dc07c8a41086e069401b84a103b210c4210813f01260c845b5820700160d24092811b0221002e103832109220e2c19f800b0162006c0248029142628cc51a8a37132e0de40154029805200c45318a9f029a280a018c087168e2d244fe810300cd00a60148031134904465878c071612021c51640378942076421884210126264421b834506960e2c16581250236002c5288b1515262c3c5848a2d006e2bf2081c37d07022d12015c02b00cd04061af8a2c81ff007c09c80ee81fb2ecc24740f587760aa40584027839607240134023897213040118aca81e706d456640f181e21e443b0869d0c761dfa078c0990db21abc36487190e1a1c8c0e1830b03ae2ada06ec35d05460afc5e640d9853a1b62012c0250635001e2a2857f07a20e0c00380d680a3014402b89dc81970c7c28340c380fa0c0434840bd84da032c05e404f809e26c205ecabf004e072c11c404f809e0cac1988b24817312fc2aa8212816f107420080f304260bb41df40af883a10e201ec3f917c6254c01e40ad84ba08ca044c3e70111028e1cb83e71355024635187fb053a1bba046c08d0f520a443fd408d85361ef2044c39709aa12ba042c10906b60a94290827304ee13e41ec407188de11da037c6c70db5017e093812317e500d65b78844802f02541678095002e02bc01a842717e22ccc2818091014608d4585816300de017c12780d880df109c281844f17e603ac04480bd13020abc0614035812a066404a8017084e140c037844f039e037415380af017200d402f82c5011a0214078857280bf0bac0a28070806b025400b80af01ba0a9c22781cf00de13bc15e84270a06) (ReplayFast.packedGroup 6 0x20f40c9881f001e0fa4042800c801f20f42d2859b10aa20b45b780eb001e1b0c0a9814f02aa06942048a8d144e038400c400f8342108408a400d80ea212a001c559000500060078001001a13241478bef0061003e0078001001a00442ef859b00420a3c074853908f20b6c00f402b85a6007a010c001001a0a3c00a8030803f14e423c8b6301ed003e00f832f001a1114007828f003e00840e4820e804317ec14c856d0c9d007e000800d051e010c00e4001803e000413f8296803f003400885df088a0a3c2cd851708b20b4c032801f0cb22d8432b401f80ca111422c82d3008a00bc28b801f001a00442ef828f000213242cd8281072a09fc1d88896803f0a54006c029002a001c01e80110bca147400f850909061254114803b039a13ec15d800d00d9007e152801e802301dc1cf8011005601ba008c037005a00ac00884f707ca175c1dd810907c625ac18b83a716a610c401384210cfa0b1c02480f502f607640104037805613cc2678070805f072c2ab803a805b0a5c015c4f707ca01fa010c03f0259004627b84f3099e004434780708023156c032400b8992012a002c35100220942001c0730139000656a844500022b1c02c8b070006002c1a3400182fa0b2c5848b0f0642113c000833d06822bf44f382bf06ba030429240018002000c0be82cb16122c3c2758445099211c425d8501000a0a2403c81010cf100163218461067e279c190800308e22b5c12d8001161e03040028ac505e20bcc5898501062e0c4c01080070496080c5038ae5005a06bc5168b8700cd0086589850109d6111426484bb00422bac50380690c22092c140805d17350086275823f048200dc02a4003800213ac0c381e3062605f41658643067a0cfc2228475099214041a582f3018600ac11880e5071d0006000847301150006000844501022b1c5838003001701644f38b0f00422c241c4800a804303041bd802100ae0c842308b1b0b0a160c5ae802f049a0624135807b15ca2bdc0358a92805f0bc422284c909d62534145825b01a603940738a7117122a4a000c0210116120c0be8315062611c456b8b0f00ca0c84227825b16260cf41a08afd13ce0d4c01780c11612037415f835d09ee0b9c2f2857b0afa147428c852b00021252045c445030e0194589833d08b100fe1eb803e811302940c7408586e600a2041c4db0be1005e00b81488103165c01d4073810202240394081852a01ca01bc4c1049a00da039c081010601cc2698619051e1902039c08100e613ca041c56d010501de03284f680e7177c2d28083010201cc03b808b002e02142fa808d059e0a3c314841b0c59022e04185df0116023c2ef808b01a1023e1478664811b13245f7801c8117074c23f848306b5020604083af0c420226146861a810b198c1478634810719341478620810301045f5863d051e199a03fc27f010901f62ff809502b901d614788c8807f086c01f8a0880cb010403289530082019416084fa80cb019407b806507d214e2032c04100c70f945f44061807a21da026c08b0105011e0f88064808300a4147801c80531b6c01488631786025a014c0d1005215b436d40298e6a1f7402088651836179428e804710ba0b6442f8445012e13243198abf0052145c17a80b9103620ac611848309c604ec2624029808e217402088650fba0b6442f8445012e11641698099157e306c2ef859b09921b6c026830d00c200a429f406181fe0bf2026ca57108e11445b040418082295c36d885307321cd43ee84dd10be110424284d706460072020c04710ba0134020882a809b011c42e8853011e206c1c6834f00c20b4c0264061808e21743ee864310be061439a404d90a60d8c2c685a30b720b3c25486bf026e0072023c6db002e21940238bed108e295c051881b07c21b6a023c6db002e0f4c432404585d2190a01bc2c308b10076044801d006e1fc2018c04d0062234c022887d0fe20a743728295113614b413f807c808b1fc412d804711aa00de026807f0e8d00c63a3804711aa023453a88af0d1e233c26784f10bba167c2f285bf0b1215842ef859b008a295c32d865f00ea231c20783b3061600c45b1825f05aa0b8406a817700c600dc0fb833b03f2087c0ea837d018900de43e80fb01d60184098827f006d018e18581d7066e07dc0fa846704420e1403184430a2101d6023868f119e01d402388d5011a29d434788cf099e13c42ef859b0cc21fc414e86e501be1364058818d011a295c45782d305b6267c45d40458fe201140e0804d0a5a00ec04088d4811b14fc2128bc9009901d603a87f0809b0134044c04711a9020614a828311350136466804d003b1fc42b6801c80ff00742778075119e21f460d85df0b360a6c3da807f01020b3c2a04081915e295c53a829d0dca00a445d82db031901fe28b830d0c86295c46382d7062101f645d88af071a2c3a03ac01d00fa01d4469407d91aa21f40eb80970a82226411b85dd013e1a0a03ac8d5059221f2026c7f1002e0072023c283006d01162a887f08083108c5e440378fe2007614a889a801f2f6401d400d803a00345104007811a001c007840100fe12e422c8011013200dc00fc4c90101003e03f808d000e100400784590132004401b8007011a003c00f850b00fe1004163840b099213141328284803f142c007845900fe001c200808d0132)) (q (ReplayFast.packedGroup 5 0x74001c36b00050006000868a80070244000c007059e000c000806e8007001c3408007000a302c0058063055210845e48003001200340078b59002600441dd818e8023108455a8bc90012032c026400f9816108455a819b17920024001898b00be048c094801302ca25bc4c280f5064e032c4c3400d981610841908bc9000626045ac801308422ad40cd82a90642022454a80f501960f5c0d54007800213ea002c001052d000e020800309ce136c00586810121000e020855309ce002c0018009000e136c2718871000a13942d3800d099a060c00780110abe091412a810d111d003e448802312b9001e00384db09ce002c27188710006001427280410b4e003426687e510a221ac42d80d10146209400a80610856003c24e82370906082439e400f90660d3c00787a8802b136c273800b01a2000c43584e310e2010442d84850aa62a3c12488328023002c16f826313d216644c1887e800f01042588bef09b6139c005807d0007000c02084db000e01840e680828007000c00a80408007010426d800301a207342a3400389b6010427285a709c621c427384cd00061f9442d883306061cf2001c4410006073406c400f85ca1fea006c00d0002172a006c041001a073426d8700801b136c27384e309ca003443885a71086222c4ab80db0eed0036273800b800200e2002c43d088225a2001c2450b66174c2e285bb0c1e27ac0d64001805a0014000800f00322f24020841d039a1114271800b004e072c0e480150992003400180ef0c2a0a3c2fb4003801e001422284e3099200342628019179200840208027170a236400a83bb06aa10740e58001080e07240f281cd055a0b3423c822d00220aec10b805b0166014c0de804f017e076c0ad81690bda087c001818a801b00640078bc9004201040138005170a236400a83bb06aa132420e81cb09c6000420381c903ca0734222800b028211845e18207055a03cc128801b0022307401983e5004a13dc28385e5090614740858479017e308c02780ad037a076c0ad80930bda05b4043804703510006007855b000100160208033001e0064020802117862f2400a81cd083a009c0e5802b054a001422c843b0382103403284f1003e177c2f2859b0b7e042c29c8017075a174c07b84df08f2094c0b3800c800b1324169845705fa001438f8601099a007e03284f10bbe166c00f402b801e01040108bc9083a07342eb80650a1613dc25c85df08b2166c0154021804200b60d28040804317bc0204019865e003c0e68096802f0ecc12c8034801f01041b5800e802308d4134400f8ada005a006c637002a20b401d8855039613cc2ef859b00a2) (ReplayFast.packedGroup 0 0x300822914000400389b600060008005000600a2002c28f0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15354 : (runProg 6 (evenMask 217) (s15354,get4 s15354 0) p15354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h76 h84 h87 h90 h93 h104 h109 h111 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15354 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5342 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z6875 u104 104) u111 111),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u76 Z2281 76),Z4086⟩,⟨⟨Z247,Z5444,Z247,Z247⟩,⟨(R u76 Z1430 76),(R (R Z7288 u52 52) u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2744 u54 54) u61 61),(R Z4596 u48 48)⟩,⟨⟨(R Z517 u12 12),(R Z5632 u48 48),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1762,(R (R Z7749 u28 28) u104 104),Z1762,Z1762⟩,(R Z3121 u116 116),Z4989⟩,⟨⟨(R u71 Z748 71),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1992 7),Z3644,(R (R (R Z5165 u48 48) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5359 u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1139 7),Z6933,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2390 126),(R Z4263 u90 90)⟩,⟨⟨(R u71 Z319 71),(R (R Z5517 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1553,(R (R Z7393 u52 52) u116 116),Z1553,Z1553⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z4922⟩,⟨⟨(R u76 Z587 76),(R Z5676 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1818,(R Z7798 u104 104),Z1818,Z1818⟩,Z3339,(R Z5039 u48 48)⟩,⟨⟨Z800,(R Z6743 u104 104),Z800,Z800⟩,(R u121 Z2117 121),Z3725,(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5379 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z7062,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R u57 Z2518 57),(R Z4315 u93 93)⟩,⟨⟨(R u7 Z341 7),(R Z5546 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1672 1),Z7518,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2962 121),(R Z4946 u90 90)⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5699,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1853,(R (R (R Z7830 u52 52) u111 111) u116 116),Z1853,Z1853⟩,Z3415,(R (R Z5105 u84 84) u93 93)⟩,⟨⟨Z864,(R (R Z6804 u52 52) u116 116),Z864,Z864⟩,Z2185,Z3801,(R Z5240 u48 48)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5399 u48 48) u90 90) u117 117),Z141,Z141⟩,⟨(R Z1363 u28 28),(R Z7163 u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2613,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R u65 Z424 65),Z5589,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1727,(R (R Z7632 u52 52) u116 116),Z1727,Z1727⟩,(R u121 Z3048 121),(R Z4969 u93 93)⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5819 u48 48) u109 109) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1937,Z3512,(R Z5136 u84 84)⟩,⟨⟨Z943,(R (R Z6843 u28 28) u104 104),Z943,Z943⟩,(R Z2240 u111 111),Z3860,(R (R Z5323 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5346 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R (R Z6883 u52 52) u116 116),Z1079,Z1079⟩,(R u76 Z2286 76),(R (R Z4162 u48 48) u84 84)⟩,⟨⟨Z271,Z5452,Z271,Z271⟩,⟨(R u30 Z1453 30),Z7300,(R u30 Z1453 30),(R u30 Z1453 30)⟩,Z2857,(R Z4654 u48 48)⟩,⟨⟨(R u76 Z529 76),(R Z5655 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1770,(R (R (R Z7757 u28 28) u52 52) u116 116),Z1770,Z1770⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4996⟩,⟨⟨(R Z782 u48 48),(R (R (R Z6682 u52 52) u104 104) u116 116),(R Z782 u48 48),(R Z782 u48 48)⟩,(R u71 Z2019 71),Z3656,(R (R Z5176 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5364 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R (R Z6944 u52 52) u116 116),Z1182,Z1182⟩,(R Z2396 u109 109),(R Z4275 u90 90)⟩,⟨⟨(R u71 Z326 71),(R Z5522 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u127 Z1598 127),(R (R Z7466 u52 52) u116 116),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u57 Z2945 57),Z4927⟩,⟨⟨(R u76 Z592 76),(R Z5682 u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1823,(R Z7803 u104 104),Z1823,Z1823⟩,Z3355,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z808,Z6757,Z808,Z808⟩,(R Z2131 u109 109),Z3750,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5384 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1250 57),Z7075,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2542 121),(R Z4356 u117 117)⟩,⟨⟨(R u71 Z362 71),(R Z5554 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1695 65),(R (R Z7544 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4950 u90 90)⟩,⟨⟨Z653,Z5715,Z653,Z653⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z7840 u52 52) u111 111) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3425,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨Z897,(R Z6813 u104 104),Z897,Z897⟩,Z2189,Z3808,Z5252⟩⟩,⟨⟨⟨Z164,(R Z5405 u90 90),Z164,Z164⟩,⟨Z1376,(R (R Z7236 u52 52) u116 116),Z1376,Z1376⟩,(R Z2638 u52 52),(R Z4416 u93 93)⟩,⟨⟨Z436,Z5593,Z436,Z436⟩,⟨Z1741,(R (R Z7671 u52 52) u116 116),Z1741,Z1741⟩,(R u121 Z3058 121),(R Z4974 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5858 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1955,Z3547,(R Z5146 u84 84)⟩,⟨⟨(R Z967 u84 84),Z6856,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2245,Z3864,(R (R Z5328 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5350 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z6895,Z1105,Z1105⟩,Z2306,(R Z4184 u84 84)⟩,⟨⟨Z293,Z5497,Z293,Z293⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7355 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2878,(R Z4716 u117 117)⟩,⟨⟨(R u76 Z575 76),(R Z5665 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1790,(R (R Z7763 u28 28) u111 111),Z1790,Z1790⟩,Z3319,Z5010⟩,⟨⟨(R u76 Z790 76),Z6716,(R u76 Z790 76),(R u76 Z790 76)⟩,Z2053,Z3677,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5370 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R (R Z7020 u52 52) u116 116),Z1200,Z1200⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z4286 u48 48) u90 90)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5526 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1638,(R (R (R Z7481 u52 52) u104 104) u116 116),Z1638,Z1638⟩,(R u121 Z2949 121),(R Z4937 u90 90)⟩,⟨⟨(R u76 Z596 76),(R Z5688 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1831,(R (R Z7813 u52 52) u116 116),Z1831,Z1831⟩,Z3375,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z6769 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2157 u46 46) u58 58),Z3776,(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5388 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4374 u93 93)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1704 65),Z7584,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3021 57),(R Z4958 u109 109)⟩,⟨⟨Z663,(R Z5766 u109 109),Z663,Z663⟩,(R Z1919 u109 109),Z3445,(R Z5115 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6831,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2207,Z3833,Z5310⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5410 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1384,(R (R (R Z7255 u28 28) u52 52) u116 116),Z1384,Z1384⟩,Z2658,Z4475⟩,⟨⟨(R u76 Z467 76),Z5599,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1752,(R Z7713 u104 104),Z1752,Z1752⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4979⟩,⟨⟨(R u7 Z719 7),(R (R Z6162 u52 52) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1974 u104 104) u118 118),Z3572,(R Z5151 u84 84)⟩,⟨⟨Z976,(R (R Z6861 u52 52) u116 116),Z976,Z976⟩,Z2269,Z3881,(R (R (R Z5333 u48 48) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5355 u90 90) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6919,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2319 u46 46) u61 61),(R Z4255 u90 90)⟩,⟨⟨(R u7 Z305 7),(R (R Z5513 u93 93) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z7375 u52 52) u116 116),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z4911 u84 84)⟩,⟨⟨(R u76 Z582 76),Z5670,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1805,(R (R Z7774 u52 52) u116 116),Z1805,Z1805⟩,Z3326,Z5027⟩,⟨⟨(R u76 Z796 76),Z6732,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u57 Z2089 57),Z3707,(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5375 u48 48) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1224,(R (R Z7051 u52 52) u116 116),Z1224,Z1224⟩,(R (R Z2506 u104 104) u128 128),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R u7 Z337 7),(R Z5530 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7497,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2955 121),(R Z4941 u90 90)⟩,⟨⟨Z620,(R Z5694 u117 117),Z620,Z620⟩,⟨(R Z1842 u52 52),(R Z7823 u104 104),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3384,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z6788 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2173,Z3784,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5394 u90 90) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7153 u104 104),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2607 u116 116) u118 118),(R Z4388 u93 93)⟩,⟨⟨(R u1 Z398 1),(R Z5579 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1720,Z7605,Z1720,Z1720⟩,(R u57 Z3034 57),Z4964⟩,⟨⟨Z689,(R Z5794 u109 109),Z689,Z689⟩,(R (R Z1923 u109 109) u117 117),Z3472,(R Z5125 u84 84)⟩,⟨⟨Z928,(R (R Z6837 u52 52) u116 116),Z928,Z928⟩,(R Z2236 u111 111),Z3840,(R Z5318 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5418 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1391,(R Z7273 u104 104),Z1391,Z1391⟩,Z2735,Z4548⟩,⟨⟨(R Z491 u90 90),(R Z5610 u48 48),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1758,(R Z7741 u28 28),Z1758,Z1758⟩,Z3107,(R Z4984 u48 48)⟩,⟨⟨(R u71 Z733 71),Z6334,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1981 7),Z3633,(R (R Z5157 u84 84) u109 109)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z6867 u52 52) u116 116),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u76 Z2275 76),(R Z4067 u93 93),(R (R Z5337 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5343 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z6876 u52 52) u104 104) u116 116),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2282,(R Z4094 u48 48)⟩,⟨⟨Z268,Z5445,Z268,Z268⟩,⟨(R u76 Z1439 76),(R (R (R Z7290 u52 52) u111 111) u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2825,Z4602⟩,⟨⟨(R Z518 u12 12),(R Z5633 u48 48),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1764,(R Z7750 u28 28),Z1764,Z1764⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z4992⟩,⟨⟨Z758,(R Z6610 u104 104),Z758,Z758⟩,(R u7 Z1995 7),Z3645,(R (R Z5170 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5360 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z6939,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2391 126),(R Z4266 u90 90)⟩,⟨⟨(R u71 Z320 71),(R Z5518 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1585,(R (R (R Z7451 u28 28) u52 52) u116 116),Z1585,Z1585⟩,(R u57 Z2939 57),(R Z4923 u93 93)⟩,⟨⟨(R u76 Z588 76),Z5677,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1819,Z7799,Z1819,Z1819⟩,Z3351,Z5049⟩,⟨⟨(R u76 Z802 76),Z6744,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u121 Z2119 121),Z3733,(R (R Z5201 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5380 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z7066 u52 52) u116 116),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,(R u57 Z2522 57),(R Z4316 u93 93)⟩,⟨⟨(R u7 Z343 7),(R (R Z5547 u93 93) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1689 65),(R (R Z7520 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2963 121),(R Z4947 u90 90)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5702 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1859,(R (R Z7834 u104 104) u111 111),Z1859,Z1859⟩,Z3417,(R (R Z5106 u84 84) u93 93)⟩,⟨⟨Z875,(R Z6808 u28 28),Z875,Z875⟩,Z2186,Z3803,Z5245⟩⟩,⟨⟨⟨Z160,(R (R Z5400 u48 48) u90 90),Z160,Z160⟩,⟨(R Z1364 u28 28),(R (R (R Z7165 u52 52) u104 104) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2634 u52 52),(R Z4399 u93 93)⟩,⟨⟨(R u65 Z427 65),(R Z5590 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1729,(R Z7633 u28 28),Z1729,Z1729⟩,(R u127 (R u121 Z3055 121) 127),(R Z4970 u93 93)⟩,⟨⟨(R Z702 u94 94),(R (R Z5820 u48 48) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1945 u46 46) u54 54),Z3521,(R Z5138 u84 84)⟩,⟨⟨Z958,(R Z6844 u28 28),Z958,Z958⟩,(R Z2241 u111 111),Z3861,(R Z5324 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5347 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,Z6887,Z1082,Z1082⟩,(R u76 Z2287 76),(R Z4172 u84 84)⟩,⟨⟨Z287,Z5471,Z287,Z287⟩,⟨Z1461,Z7301,Z1461,Z1461⟩,(R u127 Z2859 127),(R Z4666 u48 48)⟩,⟨⟨Z545,Z5661,Z545,Z545⟩,⟨Z1773,(R (R Z7759 u28 28) u104 104),Z1773,Z1773⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z4997⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z6694 u52 52) u116 116),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R u71 Z2022 71),Z3658,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5366 u48 48) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R Z6972 u28 28),Z1193,Z1193⟩,(R Z2423 u48 48),(R Z4278 u90 90)⟩,⟨⟨(R u71 Z327 71),(R Z5523 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z7469 u104 104),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u57 Z2946 57),(R Z4929 u109 109)⟩,⟨⟨(R u76 Z593 76),(R Z5684 u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1825,(R Z7808 u104 104),Z1825,Z1825⟩,Z3359,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z6759 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2136,Z3757,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5385 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1251 57),Z7076,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2547 121),Z4360⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5559 u48 48) u93 93) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1698 65),(R Z7547 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4952 u93 93)⟩,⟨⟨Z654,Z5741,Z654,Z654⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z7844 u52 52) u104 104) u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z3427,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨Z909,Z6814,Z909,Z909⟩,Z2194,Z3823,(R Z5270 u48 48)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5406 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1378,(R (R Z7246 u52 52) u116 116),Z1378,Z1378⟩,Z2652,Z4434⟩,⟨⟨Z440,(R Z5594 u117 117),Z440,Z440⟩,⟨Z1744,(R (R (R Z7695 u28 28) u52 52) u116 116),Z1744,Z1744⟩,(R u121 Z3059 121),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6002,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1968,Z3564,(R Z5148 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z6858 u104 104),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,Z2250,Z3866,(R (R Z5329 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5352 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z6899 u52 52) u116 116),Z1114,Z1114⟩,Z2310,(R Z4192 u90 90)⟩,⟨⟨Z294,(R Z5509 u93 93),Z294,Z294⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u76 Z577 76),Z5666,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1794,(R (R (R Z7764 u28 28) u52 52) u116 116),Z1794,Z1794⟩,Z3321,Z5016⟩,⟨⟨(R u76 Z791 76),Z6724,(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z2055 u48 48),Z3690,(R (R Z5188 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5371 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,(R (R Z7025 u52 52) u116 116),Z1203,Z1203⟩,(R (R Z2503 u111 111) u128 128),(R (R Z4288 u48 48) u90 90)⟩,⟨⟨Z334,(R Z5527 u93 93),Z334,Z334⟩,⟨Z1640,(R (R Z7484 u52 52) u116 116),Z1640,Z1640⟩,(R u121 Z2951 121),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u76 Z597 76),(R (R Z5689 u48 48) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1833,(R Z7818 u104 104),Z1833,Z1833⟩,Z3376,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6772,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2159 u46 46) u58 58),Z3778,(R (R Z5227 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5390 u48 48) u90 90) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1294 30),Z7145,(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4376 u93 93)⟩,⟨⟨Z387,(R (R Z5569 u48 48) u93 93),Z387,Z387⟩,⟨Z1712,(R (R Z7586 u52 52) u116 116),Z1712,Z1712⟩,(R u57 Z3022 57),(R Z4959 u48 48)⟩,⟨⟨(R u30 Z664 30),(R (R Z5770 u48 48) u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,(R Z1920 u117 117),Z3469,(R Z5116 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6832,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2208,Z3835,(R (R Z5313 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5412 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1388,Z7265,Z1388,Z1388⟩,(R Z2660 u116 116),Z4476⟩,⟨⟨(R u76 Z470 76),(R Z5601 u48 48),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1754,(R (R Z7716 u52 52) u116 116),Z1754,Z1754⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4980⟩,⟨⟨(R u7 Z720 7),Z6218,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1975 u118 118),Z3579,(R Z5152 u84 84)⟩,⟨⟨Z982,(R Z6864 u104 104),Z982,Z982⟩,Z2270,(R Z4057 u90 90),(R (R Z5334 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5356 u48 48) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6925,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2320 u46 46) u61 61),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u7 Z316 7),(R (R Z5514 u48 48) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7378 u104 104),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4914 u48 48) u84 84)⟩,⟨⟨(R u76 Z583 76),(R Z5672 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1813,(R Z7777 u104 104),Z1813,Z1813⟩,Z3327,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u76 Z797 76),Z6733,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u57 Z2095 57),Z3708,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5376 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1228,Z7054,Z1228,Z1228⟩,Z2507,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u7 Z338 7),(R (R Z5535 u48 48) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7499 u52 52) u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2956 121),(R Z4942 u90 90)⟩,⟨⟨Z621,Z5695,Z621,Z621⟩,⟨(R Z1843 u52 52),(R (R Z7824 u104 104) u111 111),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3385,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z6791 u52 52) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2177,Z3786,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5395 u90 90) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1341,Z7154,Z1341,Z1341⟩,(R (R Z2608 u116 116) u118 118),(R (R Z4393 u48 48) u93 93)⟩,⟨⟨(R u65 Z418 65),(R (R Z5581 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1723,(R Z7607 u104 104),Z1723,Z1723⟩,(R u127 (R u121 Z3045 121) 127),(R Z4966 u93 93)⟩,⟨⟨Z693,(R Z5800 u48 48),Z693,Z693⟩,Z1924,Z3498,(R Z5127 u84 84)⟩,⟨⟨Z938,(R Z6840 u28 28),Z938,Z938⟩,(R Z2237 u111 111),Z3854,(R (R Z5319 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5421 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1392,(R (R Z7276 u52 52) u116 116),Z1392,Z1392⟩,(R (R Z2740 u54 54) u61 61),(R Z4562 u48 48)⟩,⟨⟨Z493,Z5611,Z493,Z493⟩,⟨Z1759,(R (R Z7743 u28 28) u104 104),Z1759,Z1759⟩,(R (R Z3118 u116 116) u128 128),Z4985⟩,⟨⟨(R u71 Z739 71),(R (R Z6342 u52 52) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1984 7),Z3639,(R (R Z5158 u48 48) u84 84)⟩,⟨⟨Z1023,(R Z6869 u104 104),Z1023,Z1023⟩,Z2276,(R Z4068 u93 93),(R (R Z5338 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5344 u90 90) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z6879 u52 52) u116 116),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R u76 Z2283 76),Z4114⟩,⟨⟨Z269,Z5448,Z269,Z269⟩,⟨(R (R Z1442 u84 84) u90 90),Z7293,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2826,(R (R Z4622 u48 48) u109 109)⟩,⟨⟨Z519,(R Z5636 u48 48),Z519,Z519⟩,⟨Z1765,(R (R Z7751 u28 28) u111 111),Z1765,Z1765⟩,(R u127 Z3255 127),Z4993⟩,⟨⟨(R Z779 u12 12),(R (R Z6622 u52 52) u116 116),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1997 7),Z3647,(R (R (R Z5174 u48 48) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5361 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),Z6940,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2393 126),(R Z4268 u90 90)⟩,⟨⟨(R u71 Z322 71),(R Z5519 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u127 Z1586 127),Z7461,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u57 Z2940 57),Z4924⟩,⟨⟨(R u76 Z589 76),(R (R Z5680 u48 48) u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1820,(R Z7800 u111 111),Z1820,Z1820⟩,Z3352,(R Z5052 u117 117)⟩,⟨⟨(R u76 Z803 76),(R (R Z6746 u52 52) u116 116),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u121 Z2123 121),Z3735,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5382 u90 90) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),Z7068,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2535 121),Z4334⟩,⟨⟨(R u7 Z344 7),(R Z5548 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5703 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z7835 u52 52) u104 104) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z3422,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩,⟨⟨Z877,Z6810,Z877,Z877⟩,Z2187,Z3805,Z5248⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5401 u48 48) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1368,(R (R Z7168 u52 52) u116 116),Z1368,Z1368⟩,(R Z2635 u52 52),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u65 Z428 65),(R Z5591 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1731,(R (R (R Z7650 u28 28) u52 52) u116 116),Z1731,Z1731⟩,(R u127 (R u121 Z3056 121) 127),(R (R Z4972 u48 48) u93 93)⟩,⟨⟨(R Z704 u94 94),(R Z5844 u48 48),(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1948 u46 46) u54 54),Z3545,(R Z5142 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z6845 u28 28) u111 111),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2242,Z3862,(R Z5325 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5348 u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z6888,Z1088,Z1088⟩,(R u76 Z2288 76),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z288,Z5476,Z288,Z288⟩,⟨(R u62 (R u30 Z1504 30) 62),Z7303,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u127 Z2868 127),(R Z4696 u117 117)⟩,⟨⟨(R u76 Z573 76),Z5663,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1787,(R (R (R Z7760 u28 28) u104 104) u111 111),Z1787,Z1787⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z5000⟩,⟨⟨(R u76 Z785 76),Z6713,(R u76 Z785 76),(R u76 Z785 76)⟩,Z2042,Z3671,(R (R Z5179 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5368 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1195,(R (R (R Z6999 u28 28) u52 52) u116 116),Z1195,Z1195⟩,(R (R Z2426 u48 48) u63 63),(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R u71 Z329 71),(R (R Z5524 u93 93) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1606,(R (R Z7472 u52 52) u116 116),Z1606,Z1606⟩,(R u57 Z2947 57),(R Z4930 u48 48)⟩,⟨⟨(R u76 Z594 76),(R Z5685 u109 109),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1827,(R (R Z7809 u104 104) u111 111),Z1827,Z1827⟩,Z3372,(R Z5071 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z6762 u52 52) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2145,Z3763,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5386 u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),(R (R Z7080 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2548 121),(R Z4371 u93 93)⟩,⟨⟨(R u71 Z365 71),(R (R Z5566 u48 48) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1700 65),(R (R Z7566 u52 52) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3018,Z4955⟩,⟨⟨Z657,(R Z5754 u48 48),Z657,Z657⟩,⟨Z1871,(R (R (R Z7849 u52 52) u111 111) u116 116),Z1871,Z1871⟩,Z3430,(R (R Z5112 u84 84) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6816 u52 52) u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2196,Z3829,(R Z5278 u48 48)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5408 u90 90) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1379,(R Z7251 u28 28),Z1379,Z1379⟩,Z2655,(R Z4442 u48 48)⟩,⟨⟨(R Z461 u12 12),Z5596,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1746,Z7705,Z1746,Z1746⟩,(R u121 Z3060 121),(R Z4976 u93 93)⟩,⟨⟨(R u7 Z714 7),Z6014,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1971 u104 104) u118 118),Z3568,(R (R Z5149 u84 84) u109 109)⟩,⟨⟨Z971,Z6859,Z971,Z971⟩,Z2256,Z3868,(R (R Z5330 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5353 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z6915 u52 52) u116 116),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R Z2316 u46 46) u61 61),(R Z4200 u93 93)⟩,⟨⟨Z295,(R Z5510 u93 93),Z295,Z295⟩,⟨(R u62 (R u30 Z1513 30) 62),Z7370,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u76 Z578 76),Z5667,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1797,(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),Z1797,Z1797⟩,Z3323,(R Z5017 u117 117)⟩,⟨⟨Z794,(R Z6726 u104 104),Z794,Z794⟩,Z2083,Z3691,(R Z5190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5373 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1222,(R (R (R Z7029 u52 52) u104 104) u116 116),Z1222,Z1222⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z4291 u90 90)⟩,⟨⟨(R u7 Z335 7),(R (R Z5528 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1649,(R Z7491 u28 28),Z1649,Z1649⟩,(R u121 Z2952 121),(R Z4939 u90 90)⟩,⟨⟨Z599,(R Z5691 u48 48),Z599,Z599⟩,⟨Z1836,(R Z7820 u111 111),Z1836,Z1836⟩,Z3380,(R (R (R Z5081 u48 48) u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),Z6785,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2161 u46 46) u58 58),Z3780,(R (R Z5228 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5392 u90 90) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1296,(R Z7147 u104 104),Z1296,Z1296⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4380 u93 93)⟩,⟨⟨(R u1 Z389 1),(R (R Z5570 u48 48) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1714,(R (R Z7594 u28 28) u111 111),Z1714,Z1714⟩,(R u57 Z3032 57),Z4961⟩,⟨⟨(R u30 Z669 30),(R Z5772 u48 48),(R u30 Z669 30),(R u30 Z669 30)⟩,(R (R Z1921 u109 109) u117 117),Z3470,(R Z5117 u84 84)⟩,⟨⟨Z921,(R Z6834 u104 104),Z921,Z921⟩,Z2210,Z3837,(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5413 u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1389,(R Z7267 u104 104),Z1389,Z1389⟩,(R Z2661 u116 116),(R Z4484 u109 109)⟩,⟨⟨(R u76 Z479 76),Z5602,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1755,(R Z7720 u111 111),Z1755,Z1755⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4981⟩,⟨⟨(R u7 Z722 7),(R (R Z6226 u52 52) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1976 u104 104) u118 118),Z3613,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6865,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u76 Z2272 76),(R Z4059 u90 90),(R (R Z5335 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5357 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),Z6926,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2386 126),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u7 Z317 7),(R Z5515 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z7381 u52 52) u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z4919 u84 84)⟩,⟨⟨(R u76 Z584 76),(R Z5673 u48 48),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1815,(R (R Z7780 u52 52) u116 116),Z1815,Z1815⟩,Z3335,(R Z5034 u109 109)⟩,⟨⟨Z798,Z6740,Z798,Z798⟩,(R u57 Z2102 57),Z3713,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5377 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1229 u84 84) u87 87),Z7055,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R u57 Z2509 57),(R Z4307 u90 90)⟩,⟨⟨(R u7 Z339 7),(R (R Z5538 u93 93) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7502 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2957 121),(R Z4943 u90 90)⟩,⟨⟨Z626,Z5696,Z626,Z626⟩,⟨Z1846,(R (R (R Z7825 u52 52) u104 104) u116 116),Z1846,Z1846⟩,Z3386,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6796 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2180,Z3787,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5397 u48 48) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1355,(R (R Z7156 u52 52) u116 116),Z1355,Z1355⟩,(R Z2611 u118 118),(R (R Z4394 u48 48) u93 93)⟩,⟨⟨(R u65 Z421 65),Z5587,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1724,(R Z7613 u104 104),Z1724,Z1724⟩,(R u121 Z3046 121),(R Z4967 u93 93)⟩,⟨⟨Z696,Z5805,Z696,Z696⟩,Z1925,Z3501,(R Z5128 u84 84)⟩,⟨⟨Z940,(R Z6841 u28 28),Z940,Z940⟩,(R Z2238 u111 111),Z3858,(R (R Z5320 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5424 u48 48) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1393,(R (R Z7281 u52 52) u116 116),Z1393,Z1393⟩,(R (R Z2741 u54 54) u61 61),(R Z4564 u48 48)⟩,⟨⟨(R Z514 u12 12),Z5619,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1760,(R (R (R Z7746 u28 28) u52 52) u116 116),Z1760,Z1760⟩,(R (R Z3119 u116 116) u128 128),Z4986⟩,⟨⟨(R u71 Z742 71),Z6386,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1986 7),Z3641,(R (R Z5161 u84 84) u117 117)⟩,⟨⟨Z1032,(R (R Z6872 u52 52) u116 116),Z1032,Z1032⟩,(R u76 Z2277 76),Z4069,(R Z5340 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5345 u48 48) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R (R Z6881 u52 52) u111 111) u116 116),Z1076,Z1076⟩,(R u76 Z2284 76),(R Z4154 u84 84)⟩,⟨⟨Z270,(R Z5450 u117 117),Z270,Z270⟩,⟨(R u30 Z1450 30),Z7294,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u127 Z2856 127),(R Z4644 u109 109)⟩,⟨⟨(R u76 Z523 76),Z5650,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1767,(R (R (R Z7752 u28 28) u52 52) u116 116),Z1767,Z1767⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z4995 u48 48)⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z6646 u52 52) u116 116),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R u71 Z2016 71),Z3651,(R (R Z5175 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5363 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1145 7),Z6942,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2394 126),(R Z4272 u90 90)⟩,⟨⟨(R u71 Z324 71),(R Z5521 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u127 Z1589 127),(R Z7463 u104 104),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u57 Z2941 57),Z4925⟩,⟨⟨(R u76 Z591 76),(R Z5681 u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1822,(R (R Z7801 u52 52) u116 116),Z1822,Z1822⟩,Z3353,Z5054⟩,⟨⟨Z804,Z6756,Z804,Z804⟩,(R u121 Z2125 121),Z3738,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5383 u48 48) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1248 57),Z7069,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2541 121),(R Z4342 u48 48)⟩,⟨⟨(R u71 Z361 71),(R (R Z5552 u48 48) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1694 65),Z7532,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4949 u90 90)⟩,⟨⟨Z652,Z5705,Z652,Z652⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7838 u52 52) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3424,(R (R (R Z5108 u48 48) u84 84) u93 93)⟩,⟨⟨Z879,Z6811,Z879,Z879⟩,Z2188,Z3806,(R Z5251 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5404 u90 90) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1369,(R (R Z7186 u52 52) u116 116),Z1369,Z1369⟩,(R Z2637 u52 52),(R Z4415 u93 93)⟩,⟨⟨(R u65 Z431 65),Z5592,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1735,(R Z7668 u104 104),Z1735,Z1735⟩,(R u127 (R u121 Z3057 121) 127),(R Z4973 u93 93)⟩,⟨⟨(R u7 Z707 7),(R (R Z5847 u48 48) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1949 u46 46) u54 54),Z3546,(R (R Z5144 u84 84) u117 117)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2244,Z3863,(R (R Z5327 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5349 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z6894,Z1103,Z1103⟩,Z2289,(R Z4180 u84 84)⟩,⟨⟨Z290,Z5479,Z290,Z290⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z7305 u52 52) u116 116),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R Z2874 u87 87) u117 117),Z4700⟩,⟨⟨(R u76 Z574 76),(R Z5664 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1788,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z1788,Z1788⟩,Z3317,(R Z5005 u48 48)⟩,⟨⟨Z788,Z6715,Z788,Z788⟩,(R Z2052 u48 48),Z3672,(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5369 u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z7017 u104 104),Z1197,Z1197⟩,Z2493,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨(R u71 Z331 71),(R (R Z5525 u48 48) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1637,(R (R Z7477 u52 52) u116 116),Z1637,Z1637⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4935⟩,⟨⟨(R u76 Z595 76),(R Z5687 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1829,(R (R (R Z7810 u52 52) u104 104) u116 116),Z1829,Z1829⟩,Z3373,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R u1 Z823 1),Z6764,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2151,Z3775,(R Z5223 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5387 u90 90),Z88,Z88⟩,⟨(R u121 Z1277 121),(R (R Z7132 u28 28) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2560,(R Z4372 u93 93)⟩,⟨⟨(R u71 Z366 71),(R (R Z5567 u48 48) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1701 65),(R Z7578 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3020 57),Z4956⟩,⟨⟨(R u30 Z658 30),Z5759,(R u30 Z658 30),(R u30 Z658 30)⟩,Z1879,Z3441,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6829 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2198,Z3830,(R Z5296 u48 48)⟩⟩,⟨⟨⟨Z194,(R Z5409 u90 90),Z194,Z194⟩,⟨Z1381,(R (R Z7254 u28 28) u111 111),Z1381,Z1381⟩,Z2657,Z4473⟩,⟨⟨(R Z462 u12 12),Z5598,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1750,(R Z7707 u104 104),Z1750,Z1750⟩,Z3071,(R Z4977 u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R Z6022 u52 52) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1973 u104 104) u118 118),Z3570,(R (R Z5150 u48 48) u84 84)⟩,⟨⟨Z973,(R Z6860 u111 111),Z973,Z973⟩,(R (R Z2267 u12 12) u48 48),Z3875,(R (R Z5331 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5354 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6918,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2318 u46 46) u61 61),Z4248⟩,⟨⟨Z296,(R Z5511 u93 93),Z296,Z296⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7372 u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4908 u84 84)⟩,⟨⟨(R u76 Z580 76),(R Z5668 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1799,(R (R (R Z7768 u28 28) u52 52) u116 116),Z1799,Z1799⟩,Z3324,Z5019⟩,⟨⟨(R u76 Z795 76),(R (R Z6729 u52 52) u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u57 Z2086 57),Z3696,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5374 u90 90) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1223,(R (R Z7032 u52 52) u116 116),Z1223,Z1223⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z4296 u90 90)⟩,⟨⟨(R u7 Z336 7),(R Z5529 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1653 u94 94),Z7494,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2953 121),(R Z4940 u90 90)⟩,⟨⟨Z609,Z5693,Z609,Z609⟩,⟨(R Z1839 u52 52),(R (R Z7821 u52 52) u116 116),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3382,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u65 Z849 65),Z6786,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2162 u46 46) u58 58),Z3782,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1305 30),(R (R Z7150 u52 52) u116 116),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2596,(R Z4384 u93 93)⟩,⟨⟨(R u1 Z392 1),(R (R Z5573 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1718,(R (R (R Z7595 u28 28) u52 52) u116 116),Z1718,Z1718⟩,(R u57 Z3033 57),(R Z4962 u117 117)⟩,⟨⟨Z680,Z5777,Z680,Z680⟩,(R (R Z1922 u109 109) u117 117),Z3471,(R Z5118 u84 84)⟩,⟨⟨Z926,Z6835,Z926,Z926⟩,Z2213,Z3839,(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5415 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1390,(R (R Z7270 u52 52) u116 116),Z1390,Z1390⟩,(R Z2663 u116 116),(R Z4486 u48 48)⟩,⟨⟨(R u76 Z481 76),Z5608,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1757,(R (R (R Z7739 u28 28) u52 52) u116 116),Z1757,Z1757⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4983 u109 109)⟩,⟨⟨(R u7 Z723 7),Z6266,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1977,Z3620,(R Z5155 u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z6866 u111 111),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2273,(R Z4060 u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5358 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),Z6932,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2388 126),(R Z4261 u90 90)⟩,⟨⟨(R u71 Z318 71),(R Z5516 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z7390 u52 52) u104 104) u116 116),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4921 u90 90)⟩,⟨⟨(R u76 Z586 76),Z5675,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1816,(R (R Z7792 u52 52) u116 116),Z1816,Z1816⟩,Z3337,(R Z5037 u48 48)⟩,⟨⟨Z799,Z6741,Z799,Z799⟩,(R u121 Z2112 121),Z3716,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5378 u90 90) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1230 u84 84) u87 87),Z7061,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,(R u57 Z2512 57),(R Z4308 u90 90)⟩,⟨⟨(R u7 Z340 7),(R (R Z5544 u48 48) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1666 1),(R Z7512 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2961 121),(R (R Z4945 u48 48) u90 90)⟩,⟨⟨(R Z646 u93 93),(R Z5698 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1848,(R (R Z7828 u52 52) u116 116),Z1848,Z1848⟩,Z3412,(R (R Z5104 u84 84) u93 93)⟩,⟨⟨(R u65 Z856 65),Z6802,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2183,Z3789,Z5238⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5398 u48 48) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,(R (R Z7161 u52 52) u116 116),Z1358,Z1358⟩,(R (R Z2612 u116 116) u118 118),(R (R Z4395 u48 48) u93 93)⟩,⟨⟨(R u65 Z422 65),Z5588,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1726,(R (R Z7616 u52 52) u116 116),Z1726,Z1726⟩,(R u121 Z3047 121),(R Z4968 u93 93)⟩,⟨⟨(R Z699 u94 94),(R (R Z5818 u48 48) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1928,Z3505,(R Z5132 u84 84)⟩,⟨⟨Z941,(R Z6842 u28 28),Z941,Z941⟩,Z2239,Z3859,(R Z5322 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5427 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z7285 u52 52) u104 104) u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2743 u54 54) u61 61),(R Z4594 u48 48)⟩,⟨⟨(R Z515 u12 12),(R (R Z5625 u48 48) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1761,(R Z7748 u28 28),Z1761,Z1761⟩,(R Z3120 u128 128),(R Z4987 u117 117)⟩,⟨⟨(R u71 Z745 71),Z6518,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1990 7),Z3642,(R Z5163 u84 84)⟩,⟨⟨Z1044,(R Z6874 u104 104),Z1044,Z1044⟩,(R u76 Z2278 76),Z4082,(R Z5341 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15354 ok15354)
