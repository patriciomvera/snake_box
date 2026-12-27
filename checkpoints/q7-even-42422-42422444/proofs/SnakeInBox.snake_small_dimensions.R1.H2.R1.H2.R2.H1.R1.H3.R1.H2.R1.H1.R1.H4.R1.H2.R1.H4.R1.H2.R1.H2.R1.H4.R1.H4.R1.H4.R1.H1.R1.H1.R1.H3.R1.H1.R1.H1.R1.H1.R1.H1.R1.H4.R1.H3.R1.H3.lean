import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s35690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960491614280) (lf 114361558171728) (lf 57349)) (node (lf 12148121765) (lf 7379562422871689527354) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 7453205256490795139080) (lf 1646665) (lf 1646665)) (node (lf 140203773485287) (lf 828752501456273430) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 106507) (lf 1080992562758418538) (lf 106507) (lf 106507)) (node (lf 95119165653132) (lf 9150639008433912496192) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989319) (lf 891787499989942280) (lf 6375989319) (lf 6375989319)) (node (lf 16712122584) (lf 7453223280784909303834) (lf 16712122584) (lf 16712122584))) (node (node (lf 14027071633) (lf 125351037157404) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 6040502356) (lf 101716973740181) (lf 101716973740181)) (node (lf 16644776136) (lf 7010510422517748121612) (lf 16644776136) (lf 16644776136)) (node (lf 3244337) (lf 1071944679627227168) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 9150666019036560490540) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362469408) (lf 5460866824533992112136) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941383) (lf 8191075026037589147668) (lf 135805726941383) (lf 135805726941383)) (node (lf 136348770959388) (lf 7453277332776530870314) (lf 136348770959388) (lf 136348770959388)))) (node (node (node (lf 1138823) (lf 136347495530503) (lf 7674755366246876266558) (lf 1138823)) (node (lf 12416589991) (lf 1116994970222952506) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 7231871349203642138632) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856716849) (lf 7674638250666331865110) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017453136398098442) (lf 837768490630152220) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 1053952271081701448) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 6124985642184786214924) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203706269886) (lf 101165405372442) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1220629) (lf 1080992560946429980) (lf 1220629) (lf 1220629)) (node (lf 64875347099670) (lf 1053968763756265556) (lf 64875347099670) (lf 64875347099670)) (node (lf 1827033) (lf 936849886958714892) (lf 1827033) (lf 1827033)) (node (lf 3162443) (lf 909828290805055524) (lf 3162443) (lf 3162443))) (node (node (lf 10805829787) (lf 9371810779537410097204) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 5534689829625983565832) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 855785094202769428) (lf 66528037642341) (lf 66528037642341)) (node (lf 837768496066019380) (lf 7674755355251759988778) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 1409392645) (lf 125351037157387) (lf 936856481612562500) (lf 1409392645)) (node (lf 58827831894059) (lf 900825484228100160) (lf 58827831894059) (lf 58827831894059)) (node (lf 7969930299079227113608) (lf 7010555456314998652936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 811059) (lf 855766399552307222) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 1080966172666970140) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 1144024264971337800) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 6272568601973985820684) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 7453250305681208459296) (lf 3244301) (lf 3244301))) (node (node (lf 712727) (lf 9150422824656682041388) (lf 712727) (lf 712727)) (node (lf 102816351084699) (lf 1117018059967332438) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 6272568606372032331796) (lf 15504023779) (lf 15504023779)) (node (lf 3228009) (lf 7010555472807673069606) (lf 3228009) (lf 3228009))) (node (node (lf 10625612834976808796176) (lf 1116991671688069172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412128261) (lf 5903633718300100444168) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407411962059) (lf 8191237155624174780436) (lf 131407411962059) (lf 131407411962059)) (node (lf 1116991672695062580) (lf 7674755358550294872112) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 73735) (lf 136348770959450) (lf 8781587038866296668234) (lf 73735)) (node (lf 1417261) (lf 105559156768832) (lf 1417261) (lf 1417261)) (node (lf 1053955576127045770) (lf 7453340364479616499720) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523800663) (lf 8781559988681230073878) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1117002666804314140) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 6040485964) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 7969687071156861091852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178789) (lf 855771897110446112) (lf 3178789) (lf 3178789))) (node (node (lf 48379988181000) (lf 1035922479140929580) (lf 48379988181000) (lf 48379988181000)) (node (lf 106115691405471) (lf 1144050653250650202) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369781412) (lf 7010456383720266088468) (lf 15369781412) (lf 15369781412)) (node (lf 105562444922908) (lf 7453367402570055188518) (lf 105562444922908) (lf 105562444922908))) (node (node (lf 15235080355) (lf 1026919677798596660) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 6051225685288554807304) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574799) (lf 1071938082557460500) (lf 69826572574799) (lf 69826572574799)) (node (lf 105562176651328) (lf 891820490707484740) (lf 105562176651328) (lf 105562176651328))))) (node (node (node (node (lf 548869) (lf 1053952273296474184) (lf 130854232637544) (lf 548869)) (node (lf 15369412773) (lf 8486367067296275890234) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 8781370829800298774536) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 7010510428015306260502) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155211) (lf 1117024658312331376) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 109956934762568) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 8191264170624869285896) (lf 14027448519) (lf 14027448519)) (node (lf 2089087) (lf 7453232287984164061210) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 126450683035676) (lf 1812111379) (lf 1812111379)) (node (lf 101167217918100) (lf 131948912230484) (lf 101167217918100) (lf 101167217918100)) (node (lf 51683154083914) (lf 7010528436916257636364) (lf 51683154083914) (lf 51683154083914)) (node (lf 3277119) (lf 828755800930730020) (lf 3277119) (lf 3277119))) (node (node (lf 17594132365324) (lf 837768492509249588) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115288670369) (lf 6051162634893771505672) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846534) (lf 828752501322055700) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 837764098019508268) (lf 909828291207708714) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1204363) (lf 9328836692) (lf 7969930293024530235454) (lf 1204363)) (node (lf 11879620745) (lf 1116994970223018042) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 7969741112153366380552) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129789599792) (lf 882806692101259286) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 94567463469188) (lf 98961684070428) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819226791) (lf 109957203279944) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226405969936) (lf 7010429357724455305228) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139))) (node (node (lf 5704687637) (lf 1144046255204073500) (lf 5704687637) (lf 5704687637)) (node (lf 16711688377) (lf 1080992560946430036) (lf 16711688377) (lf 16711688377)) (node (lf 14967054497) (lf 7453340366678639755276) (lf 14967054497) (lf 14967054497)) (node (lf 3293515) (lf 855774096133701668) (lf 3293515) (lf 3293515))) (node (node (lf 10671579287) (lf 900818887560986676) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 6493920521460625080328) (lf 14161600707) (lf 14161600707)) (node (lf 13282196226605860044900) (lf 936849887495585812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 98965375254580) (lf 855785096081817648) (lf 98965375254580) (lf 98965375254580)))) (node (node (node (lf 4630683653) (lf 128652189450326) (lf 7674755370644922777670) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 8633977051981774651456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972891882211803272) (lf 7969786148149640167432) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023635) (lf 7969876227838769135638) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 105558753935388) (lf 1433739) (lf 1433739)) (node (lf 132504104607919) (lf 9150611991234194735176) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 7453160222693544607756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 8781442900588476366880) (lf 3162383) (lf 3162383))) (node (node (lf 10604437638) (lf 9150449846254446313516) (lf 10604437638) (lf 10604437638)) (node (lf 102816283967642) (lf 1117019159478976598) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772475619) (lf 7231799298206673846292) (lf 15772475619) (lf 15772475619)) (node (lf 3244399) (lf 891813892429758502) (lf 3244399) (lf 3244399))) (node (node (lf 1335331) (lf 1035926877187506228) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 6493929528659879837704) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130857656139978) (lf 7969885233938512265236) (lf 130857656139978) (lf 130857656139978)) (node (lf 102263910137914) (lf 8781560002974881234992) (lf 102263910137914) (lf 102263910137914)))) (node (node (node (lf 1122439) (lf 1053967666459263076) (lf 1071971067906293840) (lf 1122439)) (node (lf 26941055082509) (lf 1144019866924793920) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 855758702970912776) (lf 44535388872717) (lf 44535388872717)) (node (lf 974935) (lf 6051252716781923729434) (lf 974935) (lf 974935))) (node (node (lf 5435957257) (lf 6040420380) (lf 5435957257) (lf 5435957257)) (node (lf 483379) (lf 126450683002956) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 7231844329804901122060) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 7969876233336327274528) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 1035922479140995116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866543) (lf 8855491123045232099428) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455)) (node (lf 9328754716) (lf 7674755353052736733222) (lf 9328754716) (lf 9328754716))) (node (node (lf 55528894275619) (lf 1144013269855060020) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 828747002958528520) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361578709332567638062) (lf 7453178242589612261398) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 1035933476472012864) (lf 107764488405060) (lf 1035933476472012864) (lf 1035933476472012864))))) (node (node (node (node (lf 286739) (lf 1117002668079775816) (lf 7969876249829001691198) (lf 286739)) (node (lf 1368103) (lf 900822185827434554) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 7010501413119470108680) (lf 57730333745223) (lf 57730333745223)) (node (lf 9372026984762366017710) (lf 7969741119849947774998) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155085) (lf 810742494416699420) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 1053952271081635912) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 936823496263729160) (lf 14966972619) (lf 14966972619)) (node (lf 69826907979838) (lf 7453250302382673575962) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 12013707411) (lf 1053967664244621340) (lf 12013707411) (lf 12013707411)) (node (lf 4228276247) (lf 131948912263252) (lf 4228276247) (lf 4228276247)) (node (lf 1826911) (lf 828759097855049740) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 765702103586127908) (lf 3227973) (lf 3227973))) (node (node (lf 4228128799) (lf 7379562419573154644020) (lf 4228128799) (lf 4228128799)) (node (lf 869299194036617376) (lf 828739306377019400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720617126) (lf 7453232284685629177876) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 94567328809004) (lf 7305766430581369323562) (lf 94567328809004) (lf 94567328809004)))) (node (node (node (lf 1597587) (lf 131950455947348) (lf 8781650082664010203198) (lf 1597587)) (node (lf 96768164659336) (lf 1144016568389910586) (lf 96768164659336) (lf 96768164659336)) (node (lf 119311039013063) (lf 6494019600652427411464) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175186096) (lf 972878684648833046) (lf 16175186096) (lf 16175186096))) (node (node (lf 647179) (lf 1035926877187244060) (lf 647179) (lf 647179)) (node (lf 35737416622125) (lf 1080973869248593992) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948553) (lf 7674512144379207122956) (lf 16174948553) (lf 16174948553)) (node (lf 3326211) (lf 882790196339834906) (lf 3326211) (lf 3326211))) (node (node (lf 12080816274) (lf 810742496027377708) (lf 12080816274) (lf 12080816274)) (node (lf 32439015923739) (lf 1144050653250650196) (lf 32439015923739) (lf 32439015923739)) (node (lf 1712289) (lf 7674755338759085572108) (lf 1712289) (lf 1712289)) (node (lf 3244369) (lf 7674755351953225105444) (lf 3244369) (lf 3244369))) (node (node (lf 14966579351) (lf 9150485879449511854132) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 7305577260705321746440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196226605860028488) (lf 7453340371076686266388) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 98962086723595) (lf 1071957878195994672) (lf 98962086723595) (lf 98962086723595)))) (node (node (node (lf 11074084997) (lf 136348770959446) (lf 936857581124190278) (lf 11074084997)) (node (lf 129204227498147) (lf 1116998268757835840) (lf 129204227498147) (lf 129204227498147)) (node (lf 99739700883462732043010058) (lf 909828288926007304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 1080969471201902620) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 9150620998433449492552) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734747664404) (lf 6272586616372495335436) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293455) (lf 909828290536620064) (lf 3293455) (lf 3293455))) (node (node (lf 2214780937) (lf 900814489514475564) (lf 2214780937) (lf 2214780937)) (node (lf 35738356244527) (lf 1144046255204073558) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 7969669061156398088212) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 999900283486847014) (lf 3252619) (lf 3252619))) (node (node (lf 6644080675) (lf 1144013269855010868) (lf 6644080675) (lf 6644080675)) (node (lf 109964384813188) (lf 7305586267904576503816) (lf 109964384813188) (lf 109964384813188)) (node (lf 1071985919098699946) (lf 8191264177221939052564) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 1026922978950807610) (lf 882809992917844030) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 1122313) (lf 1144039658738401380) (lf 1122313) (lf 1122313)) (node (lf 26391299260428) (lf 8486529200181396406336) (lf 26391299260428) (lf 26391299260428)) (node (lf 1695823) (lf 7674728314962298044424) (lf 1695823) (lf 1695823)) (node (lf 139654621749478) (lf 7010483408616565243930) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 9731940489) (lf 6040485916) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 1035953265466703948) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 7969714092754625363980) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 891800694129475616) (lf 3326247) (lf 3326247))) (node (node (lf 102815008776339) (lf 1026915279752085548) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019871287689374) (lf 9372063007504822370404) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029942616103) (lf 6493974571253223391252) (lf 61029942616103) (lf 61029942616103)) (node (lf 9328836636) (lf 8781559997477323096102) (lf 9328836636) (lf 9328836636))) (node (node (lf 10773132750418740527108) (lf 9371972909123995729972) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007083520195) (lf 7674539163777948139528) (lf 127007083520195) (lf 127007083520195)) (node (lf 140203907735787) (lf 7010483406417541988374) (lf 140203907735787) (lf 140203907735787)) (node (lf 1116998269764829248) (lf 108864000032838) (lf 1116998269764829248) (lf 1116998269764829248))))) (node (node (node (node (lf 1138821) (lf 125353654517836) (lf 7674737351848366751806) (lf 1138821)) (node (lf 1035923583015338118) (lf 8633977048683239768122) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 6272640657369000624136) (lf 57729796874309) (lf 57729796874309)) (node (lf 9372022478413690945710) (lf 7453250300183650320406) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 42334217805837) (lf 94564040146972) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 109956934828104) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 5534689831825006821388) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 882806692369694746) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161207443) (lf 1053968763756265500) (lf 14161207443) (lf 14161207443)) (node (lf 34088216215574) (lf 1053967664244621396) (lf 34088216215574) (lf 34088216215574)) (node (lf 105785658223678075989245982) (lf 792710507210866700) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227975) (lf 7969786163542802956324) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 8412580087702768582708) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 7453115184498247565320) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 7453250299084138692628) (lf 57731273498697) (lf 57731273498697)) (node (lf 1053936880133685292) (lf 8781505956480817807402) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 872488965) (lf 136348770959444) (lf 891820485338775620) (lf 872488965)) (node (lf 1400875) (lf 9371981919621785370682) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 7453250292487068925960) (lf 114912455598217) (lf 114912455598217)) (node (lf 974947) (lf 7305766419586253045782) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 1144013269854748700) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1035937872303833160) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080978823360086160) (lf 8781316788803793485836) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293449) (lf 7453223284083444187168) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 8412526040109193527340) (lf 1237015) (lf 1237015)) (node (lf 32438948806682) (lf 139646433181782) (lf 32438948806682) (lf 32438948806682)) (node (lf 6913040483) (lf 5682272796012252938260) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 7305676356389798494246) (lf 3277151) (lf 3277151))) (node (node (lf 35736342749213) (lf 98962086920244) (lf 35736342749213) (lf 35736342749213)) (node (lf 46734412161093) (lf 8191020976244990836744) (lf 46734412161093) (lf 46734412161093)) (node (lf 60480320979018) (lf 7305793440084505690132) (lf 60480320979018) (lf 60480320979018)) (node (lf 1035926879402246196) (lf 855780693203468336) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 13221601413) (lf 126453166162010) (lf 8781650087062056714310) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1035933474257272896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 101164197412872) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147495) (lf 7674755344256643710998) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 109956800512028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174817457) (lf 9371999941716876279880) (lf 16174817457) (lf 16174817457)) (node (lf 52232775720983) (lf 7231817308207136849932) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 101165808025632) (lf 3277083) (lf 3277083))) (node (node (lf 5972959253) (lf 9371846803936382615596) (lf 5972959253) (lf 5972959253)) (node (lf 69823350956063) (lf 1117019159478976602) (lf 69823350956063) (lf 69823350956063)) (node (lf 57181383442500) (lf 6125012668180596998164) (lf 57181383442500) (lf 57181383442500)) (node (lf 94567328481308) (lf 7453340380972290916390) (lf 94567328481308) (lf 94567328481308))) (node (node (lf 12013838499) (lf 1053941275965440052) (lf 12013838499) (lf 12013838499)) (node (lf 125357748953220) (lf 8191029983444245594120) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129856929871) (lf 936830093333495828) (lf 62129856929871) (lf 62129856929871)) (node (lf 1116994971498381370) (lf 972881985465417790) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 13490004101) (lf 1117019160485757030) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 9371972915721065496640) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 7453376393276635529224) (lf 7449747535) (lf 7449747535)) (node (lf 8121139304) (lf 7674566195271317061658) (lf 8121139304) (lf 8121139304))) (node (node (lf 10805715081) (lf 131948912214044) (lf 10805715081) (lf 10805715081)) (node (lf 3557179428) (lf 1117019159478976588) (lf 3557179428) (lf 3557179428)) (node (lf 5973385289) (lf 7453223273088327909388) (lf 5973385289) (lf 5973385289)) (node (lf 3260715) (lf 909815092638990368) (lf 3260715) (lf 3260715))) (node (node (lf 837756402512576650) (lf 9150611975841031946284) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 9372063008604333998182) (lf 1581121) (lf 1581121)) (node (lf 4353927054535982596134) (lf 7305631310497920057364) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 126452897726492) (lf 8781650069469870669862) (lf 126452897726492) (lf 126452897726492))) (node (node (lf 11611185315) (lf 9150639001836842729524) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 6493974564656153624584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058063) (lf 7969714098252183502870) (lf 132507192058063) (lf 132507192058063)) (node (lf 109960491532360) (lf 999910180299456586) (lf 109960491532360) (lf 109960491532360)))))) (node (node (node (node (node (lf 90117) (lf 1026930675263766600) (lf 118759604682840) (lf 90117)) (node (lf 11611185285) (lf 864793388674187322) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 7674566185375712411656) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994831) (lf 7453223278585886048278) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 221195) (lf 1117021359777448042) (lf 221195) (lf 221195)) (node (lf 96768634421388) (lf 9150666030031676768320) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731143) (lf 8781541966586139164680) (lf 7449731143) (lf 7449731143)) (node (lf 16712122552) (lf 6272640667264605274138) (lf 16712122552) (lf 16712122552))) (node (node (lf 14027202705) (lf 126450683002908) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 125351037157460) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 7453232280287582666764) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309873) (lf 828753601907441700) (lf 3309873) (lf 3309873))) (node (node (lf 17594132414484) (lf 9372062976718496792620) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691389105) (lf 5534653800828964536328) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 720657311219318804) (lf 135805726941351) (lf 135805726941351)) (node (lf 139647305891868) (lf 7969786166841337839658) (lf 139647305891868) (lf 139647305891868)))) (node (node (node (lf 1204359) (lf 136348502523980) (lf 7969903271426765963326) (lf 1204359)) (node (lf 11879637129) (lf 102260353433658) (lf 11879637129) (lf 11879637129)) (node (lf 57730333810761) (lf 7305658325498614562824) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454063665) (lf 7969786155846221561878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774698310208405636) (lf 864790088797028380) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 1080973869248577608) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 6272559594774731063308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1148553160883421374) (lf 1071957876719599642) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29139004465171) (lf 1117021358502264860) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 1080990361923141716) (lf 12953526453) (lf 12953526453)) (node (lf 1827025) (lf 972878683977744396) (lf 1827025) (lf 1827025)) (node (lf 3195211) (lf 101166076461092) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 900818886621462580) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 5682263782215928414216) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227529) (lf 882806691967041556) (lf 62129454227529) (lf 62129454227529)) (node (lf 864790088797028363) (lf 7969903260431649685546) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 2483134469) (lf 125353654517846) (lf 972885278631592004) (lf 2483134469)) (node (lf 58827831861283) (lf 900825484362317888) (lf 58827831861283) (lf 58827831861283)) (node (lf 936859236700815496) (lf 7305703361494888349704) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 679987) (lf 7305793441184017317910) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 1116994970222805020) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 8486529204579442917448) (lf 132503030849709) (lf 132503030849709)) (node (lf 14161559698) (lf 6493929530858903093260) (lf 14161559698) (lf 14161559698)) (node (lf 3260685) (lf 7010555469509138186272) (lf 3260685) (lf 3260685))) (node (node (lf 86871553228934) (lf 9371783753541599313964) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155454634) (lf 1144039658134208598) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772459235) (lf 6493929535256949604372) (lf 15772459235) (lf 15772459235)) (node (lf 3309929) (lf 7453277330577507614758) (lf 3309929) (lf 3309929))) (node (node (lf 12953329823) (lf 98961818550324) (lf 12953329823) (lf 12953329823)) (node (lf 97926090784102505085681668) (lf 6051207670890045292552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962027) (lf 882786897804951572) (lf 131407411962027) (lf 131407411962027)) (node (lf 1116991672963498036) (lf 7969903263730184568880) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 188423) (lf 139647305891930) (lf 1071967769371410506) (lf 188423)) (node (lf 26941055131685) (lf 1026926274868330560) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 7674701293364533772296) (lf 44535388921925) (lf 44535388921925)) (node (lf 1040503) (lf 936831192845123606) (lf 1040503) (lf 1040503))) (node (node (lf 5435957261) (lf 1144024264971190300) (lf 5435957261) (lf 5435957261)) (node (lf 434227) (lf 126450682986572) (lf 434227) (lf 434227)) (node (lf 4353854988144777773078) (lf 693631315408535564) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3195173) (lf 8781505950983259668512) (lf 3195173) (lf 3195173))) (node (node (lf 48380659269640) (lf 1116987273641558060) (lf 48380659269640) (lf 48380659269640)) (node (lf 140200686117051) (lf 8855473108646722584676) (lf 140200686117051) (lf 140200686117051)) (node (lf 125909249589412) (lf 7231817312605183361044) (lf 125909249589412) (lf 125909249589412)) (node (lf 109960223064092) (lf 7969876236634862157862) (lf 109960223064092) (lf 109960223064092))) (node (node (lf 12013887651) (lf 1035926877187555380) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 6125012661583527231496) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 5903651740395191353366) (lf 69826438324327) (lf 69826438324327)) (node (lf 105558753935371) (lf 909834889216999492) (lf 105558753935371) (lf 105558753935371))))) (node (node (node (node (lf 548871) (lf 1080973870792310856) (lf 7305793463174249873470) (lf 548871)) (node (lf 15369281669) (lf 9150449853951027707962) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 6125057697579801018376) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203773452495) (lf 7305658333195195957270) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 1144046255808168048) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 109957203198024) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 909801898499457032) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 6494019610548032061466) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 131948912263196) (lf 1812127763) (lf 1812127763)) (node (lf 99517749035156) (lf 136347495612500) (lf 99517749035156) (lf 99517749035156)) (node (lf 51683154083866) (lf 7453250294686092181516) (lf 51683154083866) (lf 51683154083866)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 8486340042399976734772) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 6124949611188743929864) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 7453223277486374420500) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 864785695783780396) (lf 972878685991010346) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1335435) (lf 6040485899) (lf 936853183077679166) (lf 1335435)) (node (lf 12416491657) (lf 1144016568389894202) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 8191102041038283653128) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129386946608) (lf 891813891356016662) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 385041) (lf 98961818288156) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 1026930672914841672) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 7231790286609372577804) (lf 14027448521) (lf 14027448521)) (node (lf 3227907) (lf 855768598575562778) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 1144050653250650140) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261812) (lf 1117021358502264916) (lf 136352328261812) (lf 136352328261812)) (node (lf 14966988961) (lf 7969849200743446724620) (lf 14966988961) (lf 14966988961)) (node (lf 3342667) (lf 8781505953182282924068) (lf 3342667) (lf 3342667))) (node (node (lf 12819095707) (lf 8412616116499787612212) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 828743704423596040) (lf 15235342531) (lf 15235342531)) (node (lf 13282160193960349040712) (lf 972878684514615316) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 98961684070411) (lf 909828291610361904) (lf 98961684070411) (lf 98961684070411)))) (node (node (node (lf 4630814725) (lf 131950455947350) (lf 909835983359918150) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8855337980866691924032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 855785093397463048) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 882787997316579350) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 105558888153116) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 9371972920119112007752) (lf 12953460909) (lf 12953460909)) (node (lf 48384216547396) (lf 7674521151578461880332) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211535) (lf 855785095008075808) (lf 3211535) (lf 3211535))) (node (node (lf 2214780949) (lf 9371810775139363586092) (lf 2214780949) (lf 2214780949)) (node (lf 855786745484361882) (lf 1144040757645852758) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772442819) (lf 7305586274501646270484) (lf 15772442819) (lf 15772442819)) (node (lf 3285391) (lf 909828290939273254) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 1053941275965423668) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 828744803935240200) (lf 125907571876035) (lf 125907571876035)) (node (lf 130857656139946) (lf 891794097059708948) (lf 130857656139946) (lf 130857656139946)) (node (lf 102263910203450) (lf 7969930285327948841008) (lf 102263910203450) (lf 102263910203450)))) (node (node (node (lf 1237127) (lf 1080989263955099748) (lf 1071975465952804952) (lf 1237127)) (node (lf 26391299309604) (lf 1026926274868363328) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633099844) (lf 8781505937789120135176) (lf 43985633099844) (lf 43985633099844)) (node (lf 17114800375) (lf 6272613645666841002010) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288604689) (lf 125351037075484) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 131948912230476) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 7305631306099873546252) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 882793494874718240) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 1116987273641623596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 9150639028225121796196) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273482279) (lf 7969687075554907602964) (lf 57731273482279) (lf 57731273482279)) (node (lf 5637373963) (lf 7969903258232626429990) (lf 5637373963) (lf 5637373963))) (node (node (lf 29140078338053) (lf 8486529193584326639668) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768226848774) (lf 7010456377123196321800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110621361578709332299202606) (lf 8191048005539336503318) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1035933476740448320) (lf 909835988728627270) (lf 1035933476740448320) (lf 1035933476740448320))))) (node (node (node (node (lf 548899) (lf 1144024265575612488) (lf 882809987549134910) (lf 548899)) (node (lf 10847144907794593103878) (lf 900822186095870010) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 7305649318299359805448) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 747680008495218710) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 94563100622876) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468971) (lf 1080973869248512072) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 972852293282758664) (lf 16040714443) (lf 16040714443)) (node (lf 140204310388959) (lf 7010555466210603302938) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161191059) (lf 1080989262411497500) (lf 14161191059) (lf 14161191059)) (node (lf 3422871575) (lf 136347495645268) (lf 3422871575) (lf 3422871575)) (node (lf 69825364451415) (lf 7010555458514021908492) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342661) (lf 828759099465662500) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 864790090139303988) (lf 6375612447) (lf 6375612447)) (node (lf 106115221553312) (lf 7010393326728413020168) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870067985174806694) (lf 7674593213570546450452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 94567328825388) (lf 7453340383171314171946) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1597603) (lf 136347495596039) (lf 1071961172301643838) (lf 1597603)) (node (lf 101166211170440) (lf 9150611983537613340730) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912455614601) (lf 828755799051681800) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507124760752) (lf 999900282413105174) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 385031) (lf 1053941275965161500) (lf 385031) (lf 385031)) (node (lf 62126769446959) (lf 1117002666804428872) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027399313) (lf 7969660049559096819724) (lf 14027399313) (lf 14027399313)) (node (lf 3178761) (lf 7453376403172240179226) (lf 3178761) (lf 3178761))) (node (node (lf 98966046916740) (lf 810742496564248620) (lf 98966046916740) (lf 98966046916740)) (node (lf 34088820293674) (lf 126450683035734) (lf 34088820293674) (lf 34088820293674)) (node (lf 14564335777) (lf 7969903243938975268876) (lf 14564335777) (lf 14564335777)) (node (lf 3260753) (lf 909817291662245924) (lf 3260753) (lf 3260753))) (node (node (lf 14966841503) (lf 9371846808334429126708) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7453151213295266594824) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7674701299961603538964) (lf 1925227) (lf 1925227)) (node (lf 98965375369268) (lf 7305766433879904206896) (lf 98965375369268) (lf 98965375369268)))) (node (node (node (lf 13221568645) (lf 139647037456470) (lf 972886378143219782) (lf 13221568645)) (node (lf 129205167038635) (lf 1144019866924712000) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 936849886690279432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135255098540210) (lf 8191246163922941165590) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433759) (lf 1116998268757737500) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 9371981927318366765128) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216432660) (lf 6493947545257412608012) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326223) (lf 936849888300892192) (lf 3326223) (lf 3326223))) (node (node (lf 5972959255) (lf 8412616112101741101100) (lf 5972959255) (lf 5972959255)) (node (lf 35738356244511) (lf 1144050653250650198) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731139264581) (lf 675621314945531924) (lf 57731139264581) (lf 57731139264581)) (node (lf 3187075) (lf 101166210678822) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 98962087002164) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 7453160220494521352200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 909808495569223700) (lf 1957999) (lf 1957999)) (node (lf 1035930178205564986) (lf 891817192172601406) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1140924421) (lf 1053968765970890854) (lf 1140924421) (lf 1140924421)) (node (lf 97318390292645) (lf 8634103152771341254720) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 7969876220142187741192) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 7231844337501482516506) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 125351037141020) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1080989262411497548) (lf 12550824083) (lf 12550824083)) (node (lf 5973401673) (lf 828752500785184780) (lf 5973401673) (lf 5973401673)) (node (lf 3162411) (lf 7674755349754201849888) (lf 3162411) (lf 3162411))) (node (node (lf 86871821664394) (lf 1035922479141044268) (lf 86871821664394) (lf 86871821664394)) (node (lf 9371810785588751483038) (lf 9150639029324633423974) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 65427989127207) (lf 828750302298767380) (lf 65427989127207) (lf 65427989127207)) (node (lf 6040027147) (lf 972868785957175334) (lf 6040027147) (lf 6040027147))) (node (node (lf 10773348923200854310916) (lf 8855473082258443518004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486189767) (lf 8191047997842755108872) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192090831) (lf 7305631311597431685142) (lf 132507192090831) (lf 132507192090831)) (node (lf 1116998270033264704) (lf 1071965575314260038) (lf 1116998270033264704) (lf 1116998270033264704))))) (node (node (node (node (lf 1204357) (lf 126453166161996) (lf 8191246185913173721150) (lf 1204357)) (node (lf 11879637157) (lf 8855337977568157040698) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 6494001586253917896712) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 7969759134248457289750) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 1026915279751708700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 109957203263560) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 5682263784414951669772) (lf 1712209) (lf 1712209)) (node (lf 140204243271902) (lf 909828290133966874) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12013756563) (lf 1080990361923141660) (lf 12013756563) (lf 12013756563)) (node (lf 64875347197990) (lf 1080989262411497556) (lf 64875347197990) (lf 64875347197990)) (node (lf 17114587343) (lf 855785093665898508) (lf 17114587343) (lf 17114587343)) (node (lf 3260743) (lf 792723701350400036) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 8486367063997741006900) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 7674476113383164837896) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 828759098391920660) (lf 66528037642343) (lf 66528037642343)) (node (lf 1116987274648551468) (lf 7453367404769078444074) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1409359877) (lf 139647037456468) (lf 7969903274725300846660) (lf 1409359877)) (node (lf 32438747504683) (lf 9150639005135377612858) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 7674611221371986198536) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 7453340372176197894166) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 864793387331960860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 1053952271081750600) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 5682272791614206427148) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 828753601639006240) (lf 3326217) (lf 3326217))) (node (node (lf 188435) (lf 8486313016404165951532) (lf 188435) (lf 188435)) (node (lf 105015911276715) (lf 1035953265466703958) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 5903633724897170210836) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 4362346527) (lf 1026919677798481972) (lf 4362346527) (lf 4362346527)) (node (lf 55530505183301) (lf 666607518621007880) (lf 55530505183301) (lf 55530505183301)) (node (lf 60480320978986) (lf 7453367392674450538516) (lf 60480320978986) (lf 60480320978986)) (node (lf 1035926879670681652) (lf 7969876242132420296752) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 11074183301) (lf 128652189450330) (lf 1071965570348154950) (lf 11074183301)) (node (lf 8633913991695816810634) (lf 1080969471202066496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 113263322349706) (lf 1071957875511640072) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147479) (lf 7969903249436533407766) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1026930672914726940) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 9150666034429723279432) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 7305604284502109274124) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293467) (lf 1071957877122252832) (lf 3293467) (lf 3293467))) (node (node (lf 5972860937) (lf 94563637755948) (lf 5972860937) (lf 5972860937)) (node (lf 8523341883) (lf 1080992560946430042) (lf 8523341883) (lf 8523341883)) (node (lf 57181383442468) (lf 6272586620770541846548) (lf 57181383442468) (lf 57181383442468)) (node (lf 98965375057948) (lf 7969849215037097885734) (lf 98965375057948) (lf 98965375057948))) (node (node (lf 15235063971) (lf 1080962874132316212) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 675614717875765256) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 8781587009179482718228) (lf 69826572574823) (lf 69826572574823)) (node (lf 1144016569262653498) (lf 999903583229689918) (lf 1144016569262653498) (lf 1144016569262653498)))) (node (node (node (lf 13490069641) (lf 1117019160754192486) (lf 13490069641) (lf 13490069641)) (node (lf 96768634470564) (lf 9150620994035402981440) (lf 96768634470564) (lf 96768634470564)) (node (lf 5302214727) (lf 7674737322161552801800) (lf 5302214727) (lf 5302214727)) (node (lf 8121139288) (lf 7969714100451206758426) (lf 8121139288) (lf 8121139288))) (node (node (lf 11879456905) (lf 136347495596060) (lf 11879456905) (lf 11879456905)) (node (lf 3557179412) (lf 1117021358502264908) (lf 3557179412) (lf 3557179412)) (node (lf 8120901717) (lf 7969732107153134878732) (lf 8120901717) (lf 8120901717)) (node (lf 3309867) (lf 8781559994178788212768) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 9150620983040286703660) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 9150666053121420951658) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 7453205263087864905748) (lf 131407143526599) (lf 131407143526599)) (node (lf 126453166161948) (lf 1071947978162110502) (lf 126453166161948) (lf 126453166161948))) (node (node (lf 12148056227) (lf 9150666023434607001652) (lf 12148056227) (lf 12148056227)) (node (lf 1035937878814244998) (lf 828750301493461000) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192058031) (lf 720658410730946582) (lf 132507192058031) (lf 132507192058031)) (node (lf 109960223162440) (lf 111063023288394) (lf 109960223162440) (lf 109960223162440)))))) (node (node (node (node (node (lf 155653) (lf 1026930672914726923) (lf 1071975470918910040) (lf 155653)) (node (lf 15369347237) (lf 864793388808405050) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 7969714090555602108424) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411994799) (lf 7674584207470803320854) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 352267) (lf 1144042957541720170) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 9372062987713613070400) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 7674755336560062316552) (lf 7449862223) (lf 7449862223)) (node (lf 136905708208312) (lf 828753601236353050) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7674638256168252833928) (lf 136347495612444) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973625493) (lf 126450683002964) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909840411) (lf 6494019602851450667020) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326257) (lf 7010510435711887654948) (lf 3326257) (lf 3326257))) (node (node (lf 17594132414476) (lf 7379535397975390371892) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691389089) (lf 5682227753418909384712) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 6272631656766815633428) (lf 131407143297191) (lf 131407143297191)) (node (lf 810742494416699403) (lf 792726999885283370) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 1335431) (lf 136348770959436) (lf 8191264200311683235902) (lf 1335431)) (node (lf 12416508041) (lf 102260621869114) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852041) (lf 7453232278088559411208) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129789796432) (lf 8781442895090918227990) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 79174300680324) (lf 900818886352863260) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819226795) (lf 1117002666804412488) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 6493920523659648335884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162371) (lf 7305766421785276301338) (lf 3162371) (lf 3162371))) (node (node (lf 3557007381) (lf 1144042956669141020) (lf 3557007381) (lf 3557007381)) (node (lf 136902151184565) (lf 1117019159478976596) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826977) (lf 101164465848332) (lf 1826977) (lf 1826977)) (node (lf 3244363) (lf 7453340379872779288612) (lf 3244363) (lf 3244363))) (node (node (lf 12819112095) (lf 900818887158333492) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 5903624711100845686792) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738633) (lf 891813891221798932) (lf 66527500738633) (lf 66527500738633)) (node (lf 864790093830291508) (lf 8191264189316566958122) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 4630618117) (lf 126452897726550) (lf 999906876395864132) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 900825484630753344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 7453277314084833198088) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 64877763379250) (lf 7453367393773962166294) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1695889) (lf 1144016568389681180) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 8634103157169387765832) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369429) (lf 828744804203675660) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293453) (lf 7453277327278972731424) (lf 3293453) (lf 3293453))) (node (node (lf 86871553228934) (lf 7379562415175108132908) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155454618) (lf 1053968763756265558) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789635) (lf 828744804740546580) (lf 15369789635) (lf 15369789635)) (node (lf 3342697) (lf 855785095410728998) (lf 3342697) (lf 3342697))) (node (node (lf 12953329809) (lf 98962086985780) (lf 12953329809) (lf 12953329809)) (node (lf 97926681079912863791333380) (lf 6124994647185017716744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411765419) (lf 7453376399873705295892) (lf 131407411765419) (lf 131407411765419)) (node (lf 864793392365174842) (lf 8191264192615101841456) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 319495) (lf 1035953267681312868) (lf 972891875701358672) (lf 319495)) (node (lf 26941055131661) (lf 1080969471202082880) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 7969849198544423469064) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 972859989864153110) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 5637767196) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 131948912214092) (lf 3959857203) (lf 3959857203)) (node (lf 4353827965996922093590) (lf 6272613637970259607564) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3227941) (lf 7305793446681575456800) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 94563772039212) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 9150621013826612281444) (lf 140200686117039) (lf 140200686117039)) (node (lf 125909249589412) (lf 7305604288900155785236) (lf 125909249589412) (lf 125909249589412)) (node (lf 109960491499548) (lf 7453376409769309945894) (lf 109960491499548) (lf 109960491499548))) (node (node (lf 15235113123) (lf 1080962874132348980) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 6272586614173472079880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332567834670) (lf 6272586621870053474326) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 105562176667712) (lf 936856486981271620) (lf 105562176667712) (lf 105562176667712))))) (node (node (node (node (lf 286731) (lf 1080973871060746312) (lf 7453367415764194721854) (lf 286731)) (node (lf 125906229502117) (lf 900822185156345914) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 6272631650169745866760) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 7453232285785140805654) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1400971) (lf 1144050653854679160) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1026930672914759752) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 8781559980984648679432) (lf 16040730831) (lf 16040730831)) (node (lf 69826908110942) (lf 828755800259641370) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10134659219) (lf 136347495645212) (lf 10134659219) (lf 10134659219)) (node (lf 101167217803412) (lf 139646433149012) (lf 101167217803412) (lf 101167217803412)) (node (lf 51683154018330) (lf 7969759128750899150860) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178821) (lf 7453250307880231714852) (lf 3178821) (lf 3178821))) (node (node (lf 2214846491) (lf 9150422829054728552500) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272032) (lf 6272523563778688778248) (lf 106115624272032) (lf 106115624272032)) (node (lf 1071983720075411622) (lf 6272640663966070390804) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 900814488306286599) (lf 101166479114282) (lf 900814488306286599) (lf 900814488306286599)))) (node (node (node (lf 1597579) (lf 9328869460) (lf 972881980096708670) (lf 1597579)) (node (lf 12416589961) (lf 1080966172667199546) (lf 12416589961) (lf 12416589961)) (node (lf 119310502125765) (lf 747672311913824264) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507191877809) (lf 909828289865531414) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647185) (lf 98962086723612) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1035937872303800392) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 7305577262904345001996) (lf 132505178595529) (lf 132505178595529)) (node (lf 3252619) (lf 7453367395972985421850) (lf 3252619) (lf 3252619))) (node (node (lf 98966046916740) (lf 7084360466799689891884) (lf 98966046916740) (lf 98966046916740)) (node (lf 1531963) (lf 1117024657037197396) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 855760901994168332) (lf 1777873) (lf 1777873)) (node (lf 3178833) (lf 7969876235535350530084) (lf 3178833) (lf 3178833))) (node (node (lf 14966579355) (lf 8486403092794760036404) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 7010429355525432049672) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757368004680) (lf 999900282278887444) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 98965375320116) (lf 972878686393663536) (lf 98965375320116) (lf 98965375320116)))) (node (node (node (lf 9463472261) (lf 131950724382806) (lf 8781560015069509140550) (lf 9463472261)) (node (lf 102816082665643) (lf 9150485886046581620800) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 882806691161735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 7453376400973216923670) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 105559156588572) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 8634112164368642523208) (lf 11879686289) (lf 11879686289)) (node (lf 48384216547348) (lf 5903651734897633214476) (lf 48384216547348) (lf 48384216547348)) (node (lf 3244303) (lf 882806692772347936) (lf 3244303) (lf 3244303))) (node (node (lf 1543675913) (lf 900814488574951468) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 1117021358502264918) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 7453160227091591118868) (lf 15772442787) (lf 15772442787)) (node (lf 3309935) (lf 936849888703545382) (lf 3309935) (lf 3309935))) (node (node (lf 2885984291) (lf 1080962874132299828) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 7010438362724686807048) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857655943338) (lf 7674755343157132083220) (lf 130857655943338) (lf 130857655943338)) (node (lf 102263910219834) (lf 972874283515314224) (lf 102263910219834) (lf 102263910219834)))) (node (node (node (lf 1368199) (lf 1117018060974129252) (lf 1071978764487688286) (lf 1368199)) (node (lf 26391299309580) (lf 1116998268757950528) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336164282380) (lf 7305793433487435923464) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130791) (lf 6493974574551758274586) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 131948912148508) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 136347495612492) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 7453205258689818394636) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 7453376406470775062560) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 94564040491052) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 9150666049822886068324) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65428391796839) (lf 6125039689778361270292) (lf 65428391796839) (lf 65428391796839)) (node (lf 9328820252) (lf 8191264187117543702566) (lf 9328820252) (lf 9328820252))) (node (node (lf 55528894341157) (lf 8855464075059188760628) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 7305604282303086018568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361574202983892762670) (lf 6493974572352735019030) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 1053947875249963072) (lf 936857586492899398) (lf 1053947875249963072) (lf 1053947875249963072))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328820300) (lf 8781532989073698357310) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8412616119798322495546) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 7453223270889304653832) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372026984762365821102) (lf 6494019608349008805910) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 42333143965709) (lf 94563637493788) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243495) (lf 1117002666804346952) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8781623031379431981064) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388927) (lf 7453277323980437848090) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403111059) (lf 1117018059967332380) (lf 10403111059) (lf 10403111059)) (node (lf 4228177943) (lf 139646433181780) (lf 4228177943) (lf 4228177943)) (node (lf 12913288357382577569822) (lf 7453277316283856453644) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162439) (lf 7010555471708161441828) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 864790090273521716) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 7231754255613330292744) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 6494019607249497178132) (lf 62129454243941) (lf 62129454243941)) (node (lf 94567328858156) (lf 7969849217236121141290) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523988) (lf 7674737355146901635140) (lf 7158066364012550996100)) (node (lf 101166882275464) (lf 9371972912422530613306) (lf 101166882275464) (lf 101166882275464)) (node (lf 119310502125705) (lf 7010528434717234380808) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507124760752) (lf 101165136936982) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 385055) (lf 1080962874132037660) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 1144024264971305032) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 8191020978444014092300) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211529) (lf 7674755346455666966554) (lf 3211529) (lf 3211529))) (node (node (lf 98966046916740) (lf 810742496698466348) (lf 98966046916740) (lf 98966046916740)) (node (lf 34088820293658) (lf 131948912263254) (lf 34088820293658) (lf 34088820293658)) (node (lf 122060287901856) (lf 8191264172823892541452) (lf 122060287901856) (lf 122060287901856)) (node (lf 3342673) (lf 828755801064947750) (lf 3342673) (lf 3342673))) (node (node (lf 8191210140627843104918) (lf 98961684267060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181763) (lf 7674512142180183867400) (lf 42336097181763) (lf 42336097181763)) (node (lf 61030076604459) (lf 7969849205141493235732) (lf 61030076604459) (lf 61030076604459)) (node (lf 1026919677798285323) (lf 7453340386469849055280) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 10000375941) (lf 125353654517850) (lf 8781623065464292442182) (lf 10000375941)) (node (lf 129205167055019) (lf 105558888316992) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385855918090) (lf 972878683709308936) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023543) (lf 891795196571336726) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 1144019866924613660) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 8855491107652069310536) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587159) (lf 828747003226963980) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195163) (lf 972878685319921696) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 8486403088396713525292) (lf 5972877321) (lf 5972877321)) (node (lf 69823350956091) (lf 1035953265466703962) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139264549) (lf 5903651739295679725588) (lf 57731139264549) (lf 57731139264549)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 1026919677798563892) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 7674521149379438624776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929895) (lf 8781559987581718446100) (lf 62129856929895) (lf 62129856929895)) (node (lf 1053944576715079738) (lf 909831590682116158) (lf 1053944576715079738) (lf 1053944576715079738)))) (node (node (node (lf 9740205138888510980100) (lf 1080990363466727526) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 8855464081656258527296) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8191237149027105013768) (lf 5436465223) (lf 5436465223)) (node (lf 66528440295513) (lf 7305631313796454940698) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879456909) (lf 126450682986524) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 1117018059967332428) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120901719) (lf 7010501415318493364236) (lf 8120901719) (lf 8120901719)) (node (lf 3195179) (lf 7969903254934091546656) (lf 3195179) (lf 3195179))) (node (node (lf 102265185853578) (lf 1116987273641672748) (lf 102265185853578) (lf 102265185853578)) (node (lf 1144019871287591070) (lf 9150666050922397696102) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 57731273252903) (lf 7010483405318030360596) (lf 57731273252903) (lf 57731273252903)) (node (lf 9328869404) (lf 8781623047872106397734) (lf 9328869404) (lf 9328869404))) (node (node (lf 10773348927598900822020) (lf 9150620987438333214772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007486173379) (lf 6125039683181291503624) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192090799) (lf 7453205264187376533526) (lf 132507192090799) (lf 132507192090799)) (node (lf 1144019867529101376) (lf 936859785516154954) (lf 1144019867529101376) (lf 1144019867529101376))))) (node (node (node (node (lf 1335429) (lf 128652189450316) (lf 891817186803892286) (lf 1335429)) (node (lf 12416508069) (lf 9150485882748046737466) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745221) (lf 828753600028393480) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913489) (lf 7010555464011580047382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000833945388945089052676) (lf 1116987273641295900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1026930672914825288) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 5903624713299868942348) (lf 62127843434573) (lf 62127843434573)) (node (lf 140204243271870) (lf 936849887898239002) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14161240211) (lf 1117019159478976540) (lf 14161240211) (lf 14161240211)) (node (lf 64875347197974) (lf 1117018059967332436) (lf 64875347197974) (lf 64875347197974)) (node (lf 17114587295) (lf 882806691430170636) (lf 17114587295) (lf 17114587295)) (node (lf 3293511) (lf 855785095276511268) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 8855301945472603127860) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 7969624018563054534664) (lf 5570650179) (lf 5570650179)) (node (lf 62129454243913) (lf 7010555462912068419604) (lf 62129454243913) (lf 62129454243913)) (node (lf 1116987274916986924) (lf 7453376411968333201450) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 2483101701) (lf 9328869462) (lf 909834883848290372) (lf 2483101701)) (node (lf 32438613270563) (lf 9150666026733141884986) (lf 32438613270563) (lf 32438613270563)) (node (lf 119311039013001) (lf 8191120055436793167880) (lf 119311039013001) (lf 119311039013001)) (node (lf 974899) (lf 7969849206241004863510) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 102260621656092) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 1080973869248626760) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 5903633720499123699724) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 7453232291282698944544) (lf 3178765) (lf 3178765))) (node (node (lf 253975) (lf 9150395803058917769260) (lf 253975) (lf 253975)) (node (lf 105015911276699) (lf 1053967664244621398) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806339) (lf 6051207677487115059220) (lf 6778806339) (lf 6778806339)) (node (lf 3342687) (lf 8781415882289246978086) (lf 3342687) (lf 3342687))) (node (node (lf 4362346525) (lf 1035926877187440692) (lf 4362346525) (lf 4362346525)) (node (lf 55531042054213) (lf 8781316786604770230280) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320782378) (lf 7674728321559367811092) (lf 60480320782378) (lf 60480320782378)) (node (lf 1053941278180196404) (lf 7453376415266868084784) (lf 1053941278180196404) (lf 1053941278180196404)))) (node (node (node (lf 13221666949) (lf 131950724382810) (lf 7969930299621600002122) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 1116998268757901376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128656686538890) (lf 7231979435594699227144) (lf 128656686538890) (lf 128656686538890)) (node (lf 991351) (lf 8191264178321450680342) (lf 991351) (lf 991351))) (node (node (lf 1140957193) (lf 1035937872303685660) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 9372026963314640552008) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470487) (lf 7453178237092054122508) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326235) (lf 7453340377673756033056) (lf 3326235) (lf 3326235))) (node (node (lf 5972959241) (lf 94563771973676) (lf 5972959241) (lf 5972959241)) (node (lf 96114251527134608856825886) (lf 1117021358502264922) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 55531914428452) (lf 6493947549655459119124) (lf 55531914428452) (lf 55531914428452)) (node (lf 102263909990428) (lf 8191210143922015158310) (lf 102263909990428) (lf 102263909990428))) (node (node (lf 11476983971) (lf 1116991671688151092) (lf 11476983971) (lf 11476983971)) (node (lf 43435608825923) (lf 8781325793804024987656) (lf 43435608825923) (lf 43435608825923)) (node (lf 62129856897103) (lf 972858890352525332) (lf 62129856897103) (lf 62129856897103)) (node (lf 900825487650652224) (lf 104465953521726) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 900799099506311300) (lf 1144040758250029158) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 9371981922920320254016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 7969885227341442498568) (lf 6375989323) (lf 6375989323)) (node (lf 8121024600) (lf 6272631660065350516762) (lf 8121024600) (lf 8121024600))) (node (node (lf 14026940553) (lf 139646433132572) (lf 14026940553) (lf 14026940553)) (node (lf 3557064724) (lf 1117024657037197388) (lf 3557064724) (lf 3557064724)) (node (lf 8120901705) (lf 738667311682322444) (lf 8120901705) (lf 8120901705)) (node (lf 3178801) (lf 936836690403262496) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 9371981911925203976236) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 9372063010803357253738) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526567) (lf 7674566191972782178324) (lf 131407143526567) (lf 131407143526567)) (node (lf 128652189450268) (lf 828759099868315690) (lf 128652189450268) (lf 128652189450268))) (node (node (lf 15369281699) (lf 9372026952319524274228) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177416278150) (lf 7231844327605877866504) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203907735759) (lf 6272631657866327261206) (lf 140203907735759) (lf 140203907735759)) (node (lf 109960491597896) (lf 1071967774337515594) (lf 109960491597896) (lf 109960491597896)))))) (node (node (node (node (node (lf 286725) (lf 1035937874518523976) (lf 122058139566174) (lf 286725)) (node (lf 12148056197) (lf 8412580091001303466042) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 720650714149552136) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773485263) (lf 828753600967917590) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 614411) (lf 1117024658043895920) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 109956800544840) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 7969903241739952013320) (lf 14027448523) (lf 14027448523)) (node (lf 16711876792) (lf 7010510430214329516058) (lf 16711876792) (lf 16711876792))) (node (node (lf 1204243) (lf 125351037190172) (lf 1204243) (lf 1204243)) (node (lf 101167217918116) (lf 128649974693972) (lf 101167217918116) (lf 101167217918116)) (node (lf 50033349713947) (lf 828755799320117260) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211583) (lf 7453232293481722200100) (lf 3211583) (lf 3211583))) (node (node (lf 15944663597068) (lf 837768492375031860) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691323553) (lf 5903588682303826657288) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 6493992585651732906004) (lf 135805189808295) (lf 135805189808295)) (node (lf 810742500255236140) (lf 855785095679164458) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1597575) (lf 9060401236) (lf 909831585313407038) (lf 1597575)) (node (lf 12416589989) (lf 1080966172667183162) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 7674593206973476683784) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129789796400) (lf 855785094336987158) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 94567664820362) (lf 98961147199516) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040452267) (lf 1144024264971288648) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 828743704692031500) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3187075) (lf 7453340374375221149722) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 1117024657037197340) (lf 5704491029) (lf 5704491029)) (node (lf 16711622837) (lf 1144040757645852756) (lf 16711622837) (lf 16711622837)) (node (lf 14967054545) (lf 1071957875780075532) (lf 14967054545) (lf 14967054545)) (node (lf 3260747) (lf 7969849213937586257956) (lf 3260747) (lf 3260747))) (node (node (lf 14966595743) (lf 900818887292551220) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 6124985639985762959368) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 909828289731313684) (lf 66528037642313) (lf 66528037642313)) (node (lf 900818890580885556) (lf 909820590197129258) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 2483200005) (lf 126453166162006) (lf 1071964470836527172) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 8412616123096857378880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972891882211819656) (lf 7674638242969750470664) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023651) (lf 7674728322658879438870) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 900825483422728220) (lf 1302667) (lf 1302667)) (node (lf 16174686383) (lf 8855464086054305038408) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 7231799293808627335180) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 7674638256163890004000) (lf 3326221) (lf 3326221))) (node (node (lf 10134634630) (lf 864785692495446060) (lf 10134634630) (lf 10134634630)) (node (lf 104466155389082) (lf 1080990361923141718) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789603) (lf 7010438369321756573716) (lf 15369789603) (lf 15369789603)) (node (lf 3162479) (lf 882806693175001126) (lf 3162479) (lf 3162479))) (node (node (lf 105563922088080) (lf 1026919677798547508) (lf 105563922088080) (lf 105563922088080)) (node (lf 97926681115941660810297348) (lf 6272568599774962565128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 129207851638955) (lf 7674737328758622568468) (lf 129207851638955) (lf 129207851638955)) (node (lf 900822189384204346) (lf 909823888732012592) (lf 900822189384204346) (lf 900822189384204346)))) (node (node (node (lf 581639) (lf 1035953267949748324) (lf 8781623070961850581072) (lf 581639)) (node (lf 24741897609229) (lf 1116998268757917760) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 8191210127429340741640) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 1071939182069088278) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 5771984924) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 136347495596108) (lf 3557187603) (lf 3557187603)) (node (lf 4353854987594686316566) (lf 7010483400919983849484) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3309861) (lf 7453367399271520305184) (lf 3309861) (lf 3309861))) (node (node (lf 50031738724379) (lf 94564040474668) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117023) (lf 9371981942711529554020) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369535652) (lf 7453178241490100633620) (lf 15369535652) (lf 15369535652)) (node (lf 5100503051) (lf 8191246172719034187814) (lf 5100503051) (lf 5100503051))) (node (node (lf 1351717) (lf 1116991671688183860) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 6493947543058389352456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 7010456384819777716246) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1026926277217255488) (lf 972885284000301124) (lf 1026926277217255488) (lf 1026926277217255488))))) (node (node (node (node (lf 548875) (lf 1117002667811340360) (lf 7674728344649111994430) (lf 548875)) (node (lf 8412526040113556504708) (lf 900822185693216826) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 6493992579054663139336) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762366017742) (lf 7674593214670058078230) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1663115) (lf 1144050654123114616) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 1035937872303718472) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 7969930263337716285448) (lf 13893198023) (lf 13893198023)) (node (lf 69826908110910) (lf 7010528444612839030810) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 10403094675) (lf 1035953265466703900) (lf 10403094675) (lf 10403094675)) (node (lf 4228276263) (lf 125351037190228) (lf 4228276263) (lf 4228276263)) (node (lf 50033282596890) (lf 765688909446594572) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195205) (lf 7969759141945038684196) (lf 3195205) (lf 3195205))) (node (node (lf 2214846487) (lf 9371783757939645825076) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 6493884492663606050824) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108012517094375590) (lf 828753600833699860) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 94567060373548) (lf 1071957877793341482) (lf 94567060373548) (lf 94567060373548)))) (node (node (node (lf 1335443) (lf 126450682986507) (lf 8781623061066245931070) (lf 1335443)) (node (lf 101166882275492) (lf 1116994970223034426) (lf 101166882275492) (lf 101166882275492)) (node (lf 110514274869385) (lf 8781397851398063046664) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175186128) (lf 936849887629803542) (lf 16175186128) (lf 16175186128))) (node (node (lf 385035) (lf 1026919677798285340) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 1053952271081717832) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 7453151215494289850380) (lf 16174948559) (lf 16174948559)) (node (lf 3318163) (lf 7969876230037792391194) (lf 3318163) (lf 3318163))) (node (node (lf 10000416900) (lf 7379508371979579588652) (lf 10000416900) (lf 10000416900)) (node (lf 34638576050203) (lf 1144046255204073556) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777825) (lf 7453367388276404027404) (lf 1777825) (lf 1777825)) (node (lf 3211601) (lf 7453376408669798318116) (lf 3211601) (lf 3211601))) (node (node (lf 12819095703) (lf 8855337974269622157364) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 7231790284410349322248) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860044872) (lf 101165002719252) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 98965106901044) (lf 101166881767472) (lf 98965106901044) (lf 98965106901044)))) (node (node (node (lf 10000343173) (lf 136348502523990) (lf 7969930297422576746566) (lf 10000343173)) (node (lf 129204361732267) (lf 9371846814931498893376) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979639883) (lf 891813890416492552) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 1035933474257109020) (lf 1433735) (lf 1433735)) (node (lf 16174686381) (lf 8855473093253559795784) (lf 16174686381) (lf 16174686381)) (node (lf 396363501956268052) (lf 6051225687487578062860) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3260687) (lf 891813892027105312) (lf 3260687) (lf 3260687))) (node (node (lf 5972877333) (lf 900814489111822380) (lf 5972877333) (lf 5972877333)) (node (lf 4362592315) (lf 1117024657037197398) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 7674521155976508391444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342703) (lf 972878685722574886) (lf 3342703) (lf 3342703))) (node (node (lf 3422855203) (lf 1116991671688134708) (lf 3422855203) (lf 3422855203)) (node (lf 125357748953282) (lf 7231799291609604079624) (lf 125357748953282) (lf 125357748953282)) (node (lf 129207784521898) (lf 7969903248337021779988) (lf 129207784521898) (lf 129207784521898)) (node (lf 102263910252602) (lf 8781623053369664536624) (lf 102263910252602) (lf 102263910252602)))) (node (node (node (lf 1630343) (lf 1117018061242564708) (lf 1630343) (lf 1630343)) (node (lf 24741830492172) (lf 1144019866924826688) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633050636) (lf 7453367386077380771848) (lf 43985633050636) (lf 43985633050636)) (node (lf 17114783975) (lf 828750302701420570) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 136347495530524) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 136347495645260) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 7674566187574735667212) (lf 5973401685) (lf 5973401685)) (node (lf 3309863) (lf 7674737335355692335136) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 1116987273641639980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287689390) (lf 9372026978707803340900) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029942616135) (lf 6272613642368306118676) (lf 61029942616135) (lf 61029942616135)) (node (lf 9060401180) (lf 909818391173873702) (lf 9060401180) (lf 9060401180))) (node (node (lf 55528894275589) (lf 9150611980239078457396) (lf 55528894275589) (lf 55528894275589)) (node (lf 113812943986883) (lf 7453178234893030866952) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192090855) (lf 828750302432985110) (lf 132507192090855) (lf 132507192090855)) (node (lf 1080969472745799744) (lf 972886383511928902) (lf 1080969472745799744) (lf 1080969472745799744))))) (node (node (node (node (lf 1106053) (lf 9328869452) (lf 7453376422963449479230) (lf 1106053)) (node (lf 15503581351) (lf 8486403096093294919738) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 8191093033839028895752) (lf 48933703852101) (lf 48933703852101)) (node (lf 9372026984762097385646) (lf 828755799991205910) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 42333143932933) (lf 94563771711516) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 1144024264971223112) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1071931485487693832) (lf 16040714439) (lf 16040714439)) (node (lf 140204310257855) (lf 855785094605422618) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013723795) (lf 1144039658134208540) (lf 12013723795) (lf 12013723795)) (node (lf 7986470935) (lf 1035953265466703956) (lf 7986470935) (lf 7986470935)) (node (lf 12913288357382309134366) (lf 7969786150348663422988) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211591) (lf 7453277329477995986980) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 864790090541957172) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 7305541231908302716936) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 7010528441314304147476) (lf 66527500755045) (lf 66527500755045)) (node (lf 1035922481624170540) (lf 855777394668585002) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1089541) (lf 136347495596043) (lf 7969885260326791331908) (lf 1089541)) (node (lf 101166882259080) (lf 9150620990736868098106) (lf 101166882259080) (lf 101166882259080)) (node (lf 119311039013061) (lf 7305676339897124077576) (lf 119311039013061) (lf 119311039013061)) (node (lf 16174940336) (lf 1071957876451164182) (lf 16174940336) (lf 16174940336))) (node (node (lf 647199) (lf 1116991671687872540) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 1026930672914874440) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948497) (lf 666609717644263436) (lf 16174948497) (lf 16174948497)) (node (lf 3227913) (lf 909811794104107034) (lf 3227913) (lf 3227913))) (node (node (lf 12080816260) (lf 810742496966901804) (lf 12080816260) (lf 12080816260)) (node (lf 34088820228122) (lf 136347495645270) (lf 34088820228122) (lf 34088820228122)) (node (lf 1859683) (lf 909804097522712588) (lf 1859683) (lf 1859683)) (node (lf 3244383) (lf 7010528451209908797478) (lf 3244383) (lf 3244383))) (node (node (lf 1318945) (lf 98961818484788) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 7969660047360073564168) (lf 55530505150531) (lf 55530505150531)) (node (lf 58830516477995) (lf 855765300040679444) (lf 58830516477995) (lf 58830516477995)) (node (lf 1035926877187244039) (lf 7969849220534656024624) (lf 1035926877187244039) (lf 1035926877187244039)))) (node (node (node (lf 11074117765) (lf 126450683035659) (lf 999907975907491910) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 1026926274868314176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385788735498) (lf 999900281473581064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 8781541974282720559126) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 109956263641116) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 9150639012831959007304) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 7010456379322219577356) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244315) (lf 999900283084193824) (lf 3244315) (lf 3244315))) (node (node (lf 2214764553) (lf 9150485875051465343020) (lf 2214764553) (lf 2214764553)) (node (lf 8523358271) (lf 1117018059967332442) (lf 8523358271) (lf 8523358271)) (node (lf 57731139018789) (lf 6051225691885624573972) (lf 57731139018789) (lf 57731139018789)) (node (lf 136348770959367) (lf 7305766428382346068006) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 11476967587) (lf 1035926877187522612) (lf 11476967587) (lf 11476967587)) (node (lf 125357547602052) (lf 7969669054559328321544) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826572574827) (lf 7969930269934786052116) (lf 69826572574827) (lf 69826572574827)) (node (lf 1080966174479351866) (lf 936853188446388286) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 9731907717) (lf 1080990363735162982) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 9150611986836148224064) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 882780300735184904) (lf 6376005711) (lf 6376005711)) (node (lf 66528373178456) (lf 7453205266386399789082) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14026940557) (lf 128649974677532) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 1080990361923141708) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 7231862344203410636812) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244331) (lf 8191264183819008819232) (lf 3244331) (lf 3244331))) (node (node (lf 102264984453258) (lf 8486529189186280128556) (lf 102264984453258) (lf 102264984453258)) (node (lf 1144019321196232862) (lf 9372026979807314968678) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029808136231) (lf 7231844334202947633172) (lf 61029808136231) (lf 61029808136231)) (node (lf 125353654517788) (lf 999890383721447462) (lf 125353654517788) (lf 125353654517788))) (node (node (lf 88255274414894044026257412) (lf 9371981916323250487348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 927851487757353094) (lf 6272613635771236352008) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 140203907735783) (lf 7674566193072293806102) (lf 140203907735783) (lf 140203907735783)) (node (lf 1144019867797536832) (lf 972888582535184458) (lf 1144019867797536832) (lf 1144019867797536832))))) (node (node (node (node (lf 1597573) (lf 131950724382796) (lf 8781541996272953114686) (lf 1597573)) (node (lf 11208532105) (lf 9371846811632964010042) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 7010510420318724866056) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 7453277321781414592534) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000834017446539126980612) (lf 1144008871808172060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1035937872303784008) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 6051198665889813790732) (lf 62127843434569) (lf 62127843434569)) (node (lf 140204243140798) (lf 999900282681540634) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7748434236364146507923) (lf 1144040757645852700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64874541793302) (lf 1144039658134208596) (lf 64874541793302) (lf 64874541793302)) (node (lf 139652943691934) (lf 909828289194442764) (lf 139652943691934) (lf 139652943691934)) (node (lf 3342663) (lf 891813892295540772) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 9150449850652492824628) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 8190984947447971807240) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 7453277320681902964756) (lf 66527500755017) (lf 66527500755017)) (node (lf 1144008872681259052) (lf 8781541985277836836906) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 4630585349) (lf 125353386082390) (lf 7969930296323065118788) (lf 4630585349)) (node (lf 58827831877675) (lf 9372062984415078187066) (lf 58827831877675) (lf 58827831877675)) (node (lf 972891882211819716) (lf 8781415865796572561416) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 811091) (lf 8191210135125922136086) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1026922976333217820) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 1117002666804461640) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 6051207673089068548108) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 747685506053357600) (lf 3195149) (lf 3195149))) (node (node (lf 5838725143) (lf 7084387488397454164012) (lf 5838725143) (lf 5838725143)) (node (lf 105015911211163) (lf 1080989262411497558) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 6124994653782087483412) (lf 7181492323) (lf 7181492323)) (node (lf 3178857) (lf 828759099599880230) (lf 3178857) (lf 3178857))) (node (node (lf 35736342732817) (lf 1080962874132234292) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042086981) (lf 5682272789415183171592) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830449360938) (lf 7969876226739257507860) (lf 58830449360938) (lf 58830449360938)) (node (lf 1080962875676033076) (lf 8781541988576371720240) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 13221798021) (lf 136347495645195) (lf 936859780147445834) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 1144019866924777536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128656485138570) (lf 7305766411889671651336) (lf 128656485138570) (lf 128656485138570)) (node (lf 8523800679) (lf 909809595080851478) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1080973869248479260) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497320592) (lf 9372062992111659581512) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 47834326425623) (lf 7674539165976971395084) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277089) (lf 7674701306558673305632) (lf 3277089) (lf 3277089))) (node (node (lf 48380659286036) (lf 1026915279751970860) (lf 48380659286036) (lf 48380659286036)) (node (lf 106115691405487) (lf 1117024657037197402) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369781444) (lf 828747003763834900) (lf 15369781444) (lf 15369781444)) (node (lf 105557411463179) (lf 855775195645329446) (lf 105557411463179) (lf 105557411463179))) (node (node (lf 12013854883) (lf 1144013269855027252) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 5903651732698609958920) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856897071) (lf 999880488116797460) (lf 62129856897071) (lf 62129856897071)) (node (lf 900825487919087680) (lf 1071961177267748926) (lf 900825487919087680) (lf 900825487919087680)))) (node (node (node (lf 1138699) (lf 1144040758518464614) (lf 1138699) (lf 1138699)) (node (lf 96768634470540) (lf 8855491103254022799424) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731147) (lf 8191246156226359771144) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 6493992588950267789338) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879587985) (lf 6040502300) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 1144050653250650188) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885001) (lf 828753600296828940) (lf 16711885001) (lf 16711885001)) (node (lf 3211569) (lf 8781587015776552484896) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 9150638997438796218412) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584096) (lf 9372063014101892137072) (lf 4362584096) (lf 4362584096)) (node (lf 127008828350631) (lf 7969714097152671875092) (lf 127008828350631) (lf 127008828350631)) (node (lf 136348502523932) (lf 7010555475006696325162) (lf 136348502523932) (lf 136348502523932))) (node (node (lf 125905692565667) (lf 9372062981116543303732) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 7305631303900850290696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735727) (lf 6493992586751244533782) (lf 140203907735727) (lf 140203907735727)) (node (lf 109960223178824) (lf 972891881070067792) (lf 109960223178824) (lf 109960223178824)))))))
set_option maxRecDepth 524288 in
private def p35690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c05d91ab09023964726908d1c8a00fc03a84211cbd0ffe32385ce876b0ed41ff8f431e7630947448e0d1a060a2c042832f01ce065c01c826504921bd437d87550e761b2c362809b02fa3af48e591cd9eda14a47b5c1551ed5472e030828b23563da40aa91c98a663daa1ffc315239237a21eec06f07fd0ed67ac8fb51d4e3e4c6308e3b1a520194144808303a6039c0ca810b0072099412391130dee1bd437d85690ea21d5439d86ab0d6e1b2c37f86c5002a01d405d82bb013e0ed41ee849f201a405c8469020a2af092c36cd1570db147260cb808300ca0a5418a8e1f17a6386466480e7065e074c01c826504961bdc37a86fb0ea21d5439d86b70d961bfc362807501760aec15c809b037a1004238861b093e37d472c81010971471e7a591c5862a38b2395c70b0e55470e04080e104d2010c04d51c18ea21d5437286ed0dfe07cc10991bf8b2a0aea8dec03107ad46ee04581ad234146e60d18142a36f068c06c5129881a44a289bd137049510e60298438a36b198c32251b3854e186287cc0bb0c4243e28d8c5070c8946be13480e121f946b60328212a35703bc23b80baa35308ac13d46cf8d9e02ea8d3c103234b122406c51a38982421a8d0c103233f122c06c48bb86ae22ea8cec2c501b1466e16380d8a3330a7c1bb51978c4212928cac7150d65464e36a8716a323098415c518f8b6e19128b6c39b22d946360819188a3171c5c391c7550e454626046829b01b11176047845ca30f03d406c46c980c202ec36487530d6601d400390fe85ab0b5406c51858712071a230c08f08c1460e036829d01b1231e1bd88c6a303122c28f517f8cd219128b8d17108c145f601c809ea2f744c437b517981ce11ec18b517788e601841cd840f07cd45d607384810aea0c5a8b9c72d094945c601380d88da71b4c05d516f81761b243a986b300e945b62da84568d5b030406380a4862f105403086ac86230c5c1888644a2d70cc4322494b8d9202ea49fc93f06b6252a87cd0f9057943fe87f8212a15f016c857516986f60af2384c74b0e11442600a80bb22121aa28b3c73b0df545960869160a2c70a8430c516180d606c40a247118ea21c428afc10d227d1c7e385871ea2bb1b2c05d510b865e02ec8858168a12b02ec25390950d91456e150862e848b0cbc1225159810a09128abc74b0df1455639a870b0d8d454e04d91518df61cec3624279811203d413c912aa29f453c4e581271165453e092812911ed453625f84fb09991b4636880baa1770b9417d46f38de642ec15c514b8b2e19e28a4d1450725451e174835b066945160799110a1eb43d44ba5143891a03628a0c0f10d5d43de06080c721ed44fe03581af028544f61c280f9038d44ee17282f8a273091c89bc0bb22121bd289ac7530de544ce3a886eca2631d4435b512f81aa0dda88bc6f5222e0aea896c04f216d1afe3aa86bea1f743ec15d512b80ae028a889c08500ca074c89182470dd61c663aa86f48ddf019489146e9831a05f405d809d0d921d4c35e46af8112013405146a78dd21bbc35386af0d661c7488946cd8d9a02ea356c0bb0d921b3435386ad0d661c64889d11300e944a605d83e70d9a449e3a88718a24b1bbc39d871ca247074c1095121835e447e0358148a23b0e6c27083eca23703640148144a233026c15c86bf222f1d5437f5115811e121c06c47038d5e1c0a889c00907cd444604490f6a21f1d2c36c5105a20a1ba2886c7530dd11b563aa86d48e2b1d4c38a510b8daa44263aa86ca82eb022c0ba5107821a050a882c7530d65440e35786eea20314ec2dc50ff8dde02ec35786d082f3022c08a8178a1fb0ae487dc0bb21f31bf43a986c8a1ef015405150f58a2625ba879c65f0d1d43c61048af6a1df022c0bc43718cae19e21b7c37101a60dba0f0c5f70d39077e0ef81e10ca5382e72b8e0b0ae23952876c66b21d70ca434150e982ce060a873c6570d214396157837ca1c712f426650e18cc61a4286fc14106394376335869ca1b7047408d8652a1b30d141a382f104b10b2616e82c901b1153e01780310a9d435e0f282a704b143560a084e2a1a70a9412b50d185460962867c66306ae0c6a866c4eb219712f426550c9803600c41e850c7868a0d2404681d7054a0962862c363068942461d39090a187023c24783a708c12bde191830695e72bcc57b85950b422be257bcafd0b2e2bda579caf515e6166c57850c1a182323c2068c7ca18342e4648841118f542fe15d90bd8dd242ee3a986fca173108c2058c8087ef01bc1fb50b780d203e403e50b585d60c1a859c0cb01a200d20edc1d903b6194a858c06f091e0fda857c305025942b603786810cda0ffa855c069020210f403e50a981f2068c0e350a78c5e18dc15090a589320362851c1130985428607c8069087601f284fc10d025d427627f8686a13719ac342509981fe0b7a84bc4a30e2a42563a9872ca1270a8430b5091811e123c22d508f8412159a844c08f07424222846c48900de10ac1cf83f8a11701a4244843307f110e603480fd087201f2844c48708b5421e2268508a10b077412b5083889a16f2840c44d0a1d41fe2c29072a0fb12ac25980d8a0f7196c83cc4f50cf541de08e8172a0eb197433d5031856a18aa80dc2e9069e0cca7aed031203615dc7ae507383ba0a8c10c507189821422837c2b504d5) (ReplayFast.packedGroup 6 0xff2379c66d0d011bb61d390b08d97014c85043b580da41ca109c04d232105261569142817701a423880d9055a3dc423c8483239d02961da80a51eb23ed47538f930512020c0e991cd1dba03ac05d8d2904ca05f412386fb0e761b1404d80390086476463040bba39a3b7405d8c6102ae1adc6d841478de6091a05dc04d01e23ed48e68edd01d63a9c0c68f9303a6020c144806500d601f488f81b1204a02ec36587550dea091c8eb8fd4817702ec8d58481204210cc80b40a5876a02940a481471d2a3d0c7c08d150106065c14a832f03a6092c37d873b0db6084c88c9122828f0a2c8e681471d1233747488e77010209940e991ea828f454c0a386ed1871051e145806b03a6479c0a3515381060a2c79d8c251d7a340c19780e702fa00e41329152a353068c883c06b220d05261da81491d2a3d0c7c08083032e0cbc14a81d304961bec39d86db0286448e76287070d6e367a383c083021205ec0b4414380d6068c0a1801b2321052605283b5029230e48e686ed9d82055c6cc86b7821a17760358146829302941da91a900d646e40a48bef1cee055c8d78d66829301ac2ee91af02911776145808503a60cbc12586f50eaa1b2c37b87510dda1adc355819700ca04248ab817b1802039c01d80bb2246005403a84710ad20e541ef840107f23bb20a4c28b010a074c197824b0dea1d5438386ff0d961bdc3a886ed032e01940358bb31af6039c1bd80bb224645a41ae84710ad2186c2ee86891baa185c06180d30292050a8dcc06b184a3af40ab8d91235f04340a351a9a39a0ed28c8c0f30bc1052600d832f010a0a2c044824b0dea1d5405186ff232102961da80a51d2a3d0c7c08083032e0cbc14a81d304961bec39d86db0292345410991191d8a037c0be91e104ce3c5c1158faaa23301ac8dc42138106041c086816902fe367a0a4cf81052a020c0e9832f04961bd43aa86cb0dee1d44376819723523b1402680f100ca01ac03e91231f8e15d47de84331f8203b405d84771f8a06c40a440a5876a0a2c05282131d22020c0cb91cd1d8203ac1bd91ed1a1605f488c91af1f11446601b80511e1a09a488c51af9a163a44041806500d647bc0868143018206c403e822b1f4a3c348ef91aea3df342c6cc80411d823a440be80eb01064464134822b1e1947b68e58f88a3bf11dc2408fa108663e72357c27b0d5d470603286f723821bd2109c28b010a074c8e6821323be337473b826523d7091c37a87550dfe47528efc1d30516477c68f8ed101c209940be91e0a3d3099468f51e7820e04348ab91e5a3ca05f40bd8caea3cb33b40bf8d7aa3bf074c8ef826504c6478e1158cf8a3bf0a2c042832f04961bd43aa86ff0dee1d4437291d519da03848f0817f23be013c6bd51e1810a0cbc12586fb0e761b148ab80050135475614591d4a3bf33b40bf8d7b021a04b417b83051d72010c0f84213a3be3a6c0e98085051608ac74082630426091a8efc1d3010a0a2c197824b01e2074c357826104254776768817b1b4d4756075837b0571084e37a87550dfe1bdc3a886ed009a03c4032828b00d601f410991d501de03ac77991db9df210cc2ba8eeca3ab0a2c15c82bb06f63be42ba86231dda10cc77951d3848e1bd43aa86ff23a60ae28e8c26504c633e28e6c06b034605228abc085032e0cbc8ab8168a35303e485486af23520e2a052c28b1e763a2419780a51d7a0dec075832f05163d2c042822b1e0e073413186f304950296042806b0346050c014801b021a36440528d0301c20994020817f22a7454c12440a581f202921dac3b5239a3d647da8ea71f2638ec144808303a6474476e80eb23aa34a4132817d048e1bec39d86c50136010c8ec51d59faa3a9c8e88edd23ae0134078828900d2444c0a9807d204610d48ea9026a3af098c1158f24a3a3020c8e88d2923ae4766792822b1fa9475e144808303a6099412386f50eaa1bfc37b87510dca03840219113057607cc2ca9026a3a303e41448069009a3f5411591d11e4a01f481380ef04c64084889843323ab15d480b51d1809a03e40e9828900d208ac792807d204e098c8898575048e405c37a84330eaa408437f8623057547368e68f43062a387a8e6d11123a24734145808503a60c546f48cc9065e092c37b86f50ea21d5437286ed0dfe38b413280e103a601941158e030086448c15d81f30b2a397a8e8c28b1e763a247068d03010a065c19780630216038413282490dea1bec3aa873b0d961bfc36d80bb02d205f40bf8ebd1b2203e489682b906f2071c0d38f6d235612048e7cf6908663d928e6c3151c31472e07891a90d5d44ae783822b1e95444602680f10bc3022405243b5876a17847ac8fb51d4e3e4c6308e3b00ca0a2404181d3032a05440aa814d1dba408c6d880f3222214a41309025048e1bd43aa86cb235614cc81045e1876a17847a18f3b184a3a24706832f032e473c042828b01e644ac8e686f50eaa1b2c8e5512b810a02241258249039a09848958f06a39f054475e45e1876a02240328295062a37a470f8bd31c32020c0cb80e7065e074c12586f70dea1d443aa86b70dda1b2c37f8707042602ec2b48471239e39748e88df506f645a41ae82b90c361784344826104c63984701861700ae030c05151d181e6069c8e891d386f2071a8e8c0e7052a0ae413091450a5235340ad8e5aa39f)) (q (ReplayFast.packedGroup 6 0xa1c109824704c61c1c67c4c8b99160db2383c22b0e0d084e1098cf99766052c8908bd284270d34026807d0456084c383cd8b029644847014213850e1bdc89986ef03a6199c37c910f01d6098c88b821302961c1c198831c8d7b0e7c1ee4149808e074c04280a5069a052407390ff23be43fc0a48047014a33e4061810101ce074c14386bd1fea347c1328039048e445c37b916722621b1403a84a10e9d1af635e80e703a60a1c042834d070a457c8ec81a503a601946988cc9032a055469991ab010a092c38c915d08ee14a469a46bd83a60a1c8f48d1f04ca1af489a8246a3d306940e98287070a476c35e8caf029a447c66446bd8d661af4073826500721d3c04d911700ea05fc2508dcca3b7074c89a91d3849646ae196836c99f3011c0e98149014a06948b490ff19f2347a8b4c0e7050e021413291d2a1ff05240738047014a43fc8ed8d7b1da246ac06180c101ee3bcc8af8df5032a45a41318eb922570c14895516983a601941438085048e051c88b871906f218848ae916906e946ae87f80a5008e05248ed8d7b00aa039c0e98287014646441308eb9048e00f48d551db829a44846fa51d18ad20f728d7c6990a3d1b660b486d90495464602b85e0a2fb3bcc23c916988ee3bec34c8ef6a1ff0524052917d01ce0d348f78f2100ae4642797d13100e934be24b839f07f133e60d28385038d052602381d3010a02941a6814919f233b413280e122d133e679780ef01c22e6469884391a5e347c0e982870456474467c824700961bdc37281f30aae34da797c1d3010a0d3479791d917313cbe1a680f9214246bc028807d1e5e3fd421991e920c3417c3a64f2fa3d2074c88b86231ff51abe797807c8293011c1438149180203c4026807d08021abc05680ef1de610e42198ee71df23bb41cb857521fe1bba357ced101e2074c1158eb91df2098c3a6911723b6188c7794149808e02940a480ef0d5e321488e8bb3034a14cc643814f23e9322e156869a8d5f03bc07980a501120134357822b22f201f403481a50e9a322c219905f9ff615d47f546af81e61aba645d05f0aea15c482491cf20c1052607980a5008e0d340a491ef182a015c64591f784c2028a8fad11f17a5322e0e99117191614c464251ef86fe09220a4c0f3014a0694044804700d247bc1159179029147ce0e980851fea369c7fd8e2d032a053c7fb84351fd615d48f8c47521ad05260e98149222d47be850822ea3db15d48f5c39707cd476e02691db00f9478624483dca3bf33b48ecc26522d13cbe0e991d1222e0a1c123874d1e5e3d8469b91c10c46012c69884391a5d475e2588636a39f0ab48dcc49701b146be0e9837f010a09240a3826519f1445e1439117048d46ae8e08ef89917188c645517d870a45f28d3c699055a0dd28bec0f322f706940e3517984c24502799c02f022e0c241074f31855a03620a4cffb0c46187c7fa81491ff93cbe79986230aea3cc42198f2e8427374c31185751b9a10cc6e2404784263af40528047184a055c6c8915f02a238328bac39f07a944ae02a8136808f084c75e80eb050e02940238d0304ca05f48958f618086073405dc09b22a2091a023cebd009a03c4075818d00fa011c6c880bb1e9509260428263039a051a05dc0f101120a1c042822b22be3c1c7b78e0d04c6073403182470e321bfc8ae82bb0176188c0d98f691eda10cc2408f64808f03ac7a5828704563c1c7b78263039a011c12386f70e321b9437f81f30576155c7b04213814a084c1248f4a9ec3188c7b0516d81920db2124c34d1a0645b478380e104ca069414383850456309401c81c7018604047b48f6f06da0cb4213824922f601d28b6c0e104ca06dc04281cd22d30dfc0a343a3874a0e8c329515783321d1a109c213184a02948ab911d1b21455e0d2814d223e38328a9c6e50ded3d867b084391ed144f60bf9112a24710041fe4fa58a5214cc7d284771f41447602a9190a227042485c50ffa24a0f9a0a3c287028d435e03290fe8dd3037c37450d3810e45e2868c28922e91a9e03386a6a1730a448ab4245810a0912858c477094d252e14591688eab021c8b6475388fa44723a8c06f234d1d3e040917c8e9b0a3c889474b884a42e203ac06100e905a60418168813f020404f4247810a091a0b5c08302d505be041816e87d3019c1f443e780ce0f9a04dc0810135114e043845287cb019c1f243ed80ce0fb21f5c06707d505b6041816c88a3021c2284455810e115204ec0810139028604080a0849702141254457810e115a124c08504911aae3a886aa8e831d443a046e58ea21b923a3c75312951a963a986a48e8b1d4c3a347218ea61c82385c70b0e9d1d0e38587448e7b1c2c39e47358e161cd2389c70b0e251cee39d874c8e731cec3a146e78e761b9a387c74b0e711b7e3a586de8d531d5435446e38eaa1c3a358c7550dc5005635880148d571aac00a46a98d520052352c6a500291c1e0c687068d5b016435650a1834a44f2842c08d21ad41fe04690d0a0ef0234869445b811e116a054c089015141ce036907e88bf023c22f421980da086212fc08d04bd095e046825684b3023412c425b811a096a37dc08d21090976046825c87f301bc1fc407d80d201f2051c0890145029e04480a6828b01ac0a246f5811641da0b9c08b02e505de045817687f701bc1fd43fd80de) (q (ReplayFast.packedGroup 6 0x450406c826108e244e27e2cfc117dd3f0e1c48e9a9f8308b474d4fbd9faa074c85c81091b4d3eae16591409f4f01ac8db4fa5832e063476e4fa381a6071a7cdc3892352471a7c0c1b306d93c1e1138f069ec30e1c8bd421384263d2a7a1c36101b13c5e14f81b323410fa60d983e89e1b0734123915303e53b16097813702220c1a74ac6170c2a3a462a485ce9c3f0e5c1f24213845a011e10980471f55367e24090d69b17051401883f6808f084c0238f889a2b0e8c1ea4707892a0f7224ec2890ae2187c2f343e9855a42920a4c49507f902ee2a185ce814b15242c7404784263a6c02381d305120294132824722ce1b14070808500ca084c0a4818d02fa362c36880bb014201146288fe308723fd424e9116814b084c74d82131a3e052410980a50e0e31440ab815107d2369a383c149031a03ac023828904260294078804d00fa1c1c357c3df07d3457c71643df83a602140a98ff7086a10f482f8feb23e23fd2109c0a504260fa47a18f8107be3b143578f9b18891abe68a8f43051e3a54762817d01be12841158f168943099c7b043df9f023a540418d15070a428462280dd007212846cf915f1c3e065408581551f8606940e9828f00ca071c2998529018603147e08fc523b611dc35986cd21ae01d4355856908020f7c1ca83f91f7912860d2814d223e387a05dc03901ba02ea1f4c213014a011c14483e90d5e3a4466e81d30942359c8af8de91e1a05445f74f0d81d63a440e9828919ba0994123822b1d02010c8e08eb6894303ac0c0804109411abe3578f0d02ae05446cc915f1c313e8617283329e1b0a240e98f0d0072362a786c157195e457c0a88cc89a6b122489546af81d61abc6858c3902fa08ac69a80431e193cc6234809c9a6b0a241158fa71e1a072c134809b0d821b1437291330e0607cc8df91ac8d5f063404180eb051201940e98fa1006e001469a86af1e6134d67d0803703a6063404180eb036e0a24032814b02a63e8c5cc8bb3190e09940be8f61008a091c60a8c6f0e320c148ae8133005200c41e88437020a34d46424fa3800a00dc0e9818d010603ac14480650d5f1abc132817d008a091c38c915d01d609940e98289048e459c36280a1222e12742354fa183a60a246c58b991f4244846644fa18512074c6c5814b195e013c08586afa3c6074c0c680eb0512079c1248379037a1b64357832d018603041b64f3197322f4c020915f1765362e075817d0943099405d43e9808e0a2410980a507d23a4466e8e7703a6099407081a5048e1bdc8b391310d8a42845f7803900ea1d3c88b84a122d2040475a43e9808e0a240328213014a05246858ec101c206948508c3907d2020c0ca81551f4614cc68580391f423e943a386b31e6201d21f4d11f1c31011e74480471e75084e05283e9042631146c58f9b1d8942fe24483f69f37055c0a88d9f22be387a6c5ccf9223a387c0a68d9e84270fa405282131872362c6cc911d1f363b027e3c055093d3e6e8af81511c313cc62138fa69b17362c0ab8ec09b1733e40a68e1899f3069488f449f81ee1782109c3e9014a33e47e3849f19f203ac79880a50426362c8af81511cbe457c02a80f723ee074c14382470e9a445c37b85690aea16748988e4d00ea423401f8e44893f3e6c07983e9014a42fc24f8fc6a3970ba419a449f9f3603cc85f8f31014a127c109512b873e0fda24fc18d01b6074c03291cb22be054472c849f2256380a8ecc39f07a1472e060815702a2447c6a650bf829239da7cdc3e9014a33e47cd8fc797de055c6b3915f02a237a27cdccf91e6202941098f9b0036015489f815702a2353224fc287010a098c01e8247222e1bdc38c913122ba127c03a4f9d80120f927cdcd8b22be3e6c0a88e5e9f37457c07581d302a2396431191f7222d362e0ab81512242353267cc3e9014a05245f78e77034a44746b3911f029a37a21f4ccf907d23d0c7c0804d01e201f42198fc71f7a15d48fb874c87d333e402680f11b163cec14483e88b5b0a242b8861f217e46b21f4c07d087208ac200843d08663e6c7d38f0d1f463e740258557039615d41cb91ad0dd61bc4371871f0e860f1c1f484ed0b59362e67c804d01e23cc46c5807d045610cc75b8e811d66098c7e4c5750e993cc60238e8899f3029467c8f431f82022403480f11d2a020c7c0804d1f8e4284762818d01da47dc14781d300ca091c3a687191e6245740d984771f893cc62b885751f92473c7de4cf999f23cec7d080ef009a03c403e822b1f4e3c3431191f71e6145ce3a391729e63072c14482bb0e021b9489991ad0aea3e742178f9b0096155c0f94cf99b163a2475a81d301de08ac75b8e810c4633e26c5c0710425323615686168e0f011c026807d0e0e10cc8fb90608e0f01340a480eb031a011c0e98065050e02146c5804d00fa01a40448149014a1c1c0ac8ff51fee11d421a8fea8427052402380a504263cc406180c101e203dc642805501d606340e98065050e021464686d122ce091c131912b1829323623b84791912323434c8377069243fe17582f30259412669a8d8a9e63472c8c882309b171b448b391f7048d34d6238847708ea11e46448c79191a06cc0378f309a6711dc2408e592092054c21a905c99f3098c88b470788e2373423b84791ba237540d98f308427084c06080f11766052c8fa421383a6) (ReplayFast.packedGroup 6 0x45f428f4cf98d5a1adc3568cf901aa3e9414781d300ca34cc197913704961bdc89891331b16054472c84751c9a1bbc7018569007e0f741cf8e449c070a3c37780750ad2448a6e2c0310222044c1ee8db18af616043294cf9a20e3e940e980651a6644dc7b58cf91a65362e18a8df49a673b740a88e3a99f30c546fa815d0a42396a356cd4d1a6644846a6828f03a601946d8832f04961bdc8988d8b01a606c467c8157007644f477c8ced0d5a01d267cc1d3051e36c4197824b0dee44cc7d28065226e11c46bd8cf902ba373c37784310ad20ff26c5cfa51b6244dc23881031a9a01ac6c5815702b644f477a8ced0a4e022477b80d9090a0a8477d4d8b9f4a36c489b84711a9a35ec0ae8dcf0a4e33e42188d8a9a6701940e9828f1a9a44846a68fa51b6244dc6e281b11a66055c6eacef308ee3bda6e2c4711a9a01ac6e28157227a3bcc6768479011203d477d82a101b137162388d4d00d6373469984791baa45841508029230e479a699cd331b9936c66d881571db935366e28df502ae35326e2c14d02a235ea36cc213008e1b647e18e031b8a3a9a701cfc31e420c540d18de88db3011c7b686d89b8b03fc8bd46d9808e084c1ef86d91b8a3c947018f2103463b9a701c0ff1e42034c0c581a3034e380c71d81550a66408a701c28f03a60194197913704961bdc89983151cba397c24284811cc23934377862d0ad20b7c8468261044e3914701803f241137161c38dc49e4b011c10983df0db23c947b6c1a5070e3c82792c0ff1b8a3c940e3818b0346069c7b68fd49e4b0a3c0e98065010a3c840c581a3034e3db4810902508ee1b448b3824704c24514694822704ce3c927b6c1d300ca44dc7b5c31509413c8607f81c69ba3396423c8e609b8b0e247cd8fd49b2301542f046d98a621b6267ccdb11ba237140cb8481226d1b6607f828f0db2364414f8387034a0dd467c8d1f0072476c35980751fea109c7fd4cf999f20a7c04491ef08e2146c852829f223933e667c8e2c9b231b640e98fd523a61b647ea8143238933e60a68da68db30e2436c81a5053e0a3c67c8d911cb2353401d91db0d6647a403a4d91834a06540a681551b9a373c294911d1a6711dc6e846d9871203fc36c8db1029a478c71d46d983a601940cb9137062a071c0d181a70943396423b8e5c87bf084c14781d3008e36441ef8bef18021abc6288bef0db20a3c250849f1e411b666288c850db231841478d3301ea3c82699c28f094206346998f21a37e2e62699c28f03a6019404280892091128602a805b1732128460a46d9831a074c032913708ee322418a916517a51abe600818d176647f40a586d922250f7e109804707be3f0407d8d33009e08b403e84330d5e3ab2786cced1d723be477682671f911abe07d822d0d5d367e0cc8d9e9d5b0a3c0e9905f1faa1bbc19792130dd534ce114828f045a34cc07d804d00fa10cc8bc90609c1b369c76881591fed0f7e023822d1d36011c1ef82128d5f013c03e828f1da2063435743df87be08b41149211051e347c7688f21094305f425043df9f8208a407d828f045a383414f83df1a6747947b543df9c1a0a3c0e98065010a01348a0807d04c2091c38c8ed1031a0f7c7f5915d035e06cc6998e5c9c1b47747de4d918426011c07f8d911c1a3a047868ead038d3ade14f82de9d5b06940d18c61062a2f4a740c213008e10e4114828f24223da466e8e811d5a3adc0218267241138367068bb318a203fc8f18bd30a663ace0a78c869c1b3f0407f822d1c1a071c0d291ff009a1782706c3871f5647fa6c8c04701fe084c0e980651c1a3acc5f78c851b22071c786c3871f363182759c213051e011c114912d1eda3a0475b921119ba010c1338f0d0e9a155c2ba8ead085e3aca7b6c0471ed2084a7b5cd1f09423c827b4d12d045a08a407f92111ed23d841478d291e4a409c02182671e1a1d342ab8575201a10bc80b4f69a3be471a706c0470426383462880470426383474d80470426383407f8f691ec247fa7b4c0ff051e01347d5807d215247ca706ce0d1d7b08b45f74e0d8712340c07f81d300ca08b40e38d91831606940d38c61242a3222681cc85045a3fd2109c213184a340c75e815702a2364435b8e0c9d130eac1d486529a07084c6128e8901d203747b48d031ed63f1c6c84f6b82b64722744ce891e953c1e0428291226e1b4c009871f07c93a260238213184a3a247b480ff23c614cc7b58e0c9d13084c61280471d1201841c480ff22f60e2407f8f591e0e065c0e6913708ee071c0d38f6ca42b11dc89b510b810a0a448855137810a0a441979136a4271c64125521181f6013c2f0520fa20a46b2773d1c71fa91ab60448421082a3b9c77686ad0ea148361d183d0a41712241fc52098aae3c32903c43107f9481606f8d1ea407347c06f8ed0a4033b440768ff4a3ff3f540e991d2a22731848898bb2a3fb2ecc0bd8c00a3f717f434d51f9897e14228fbc43500f947d61168f88a3e311dc3a351ef80d606bc06c51e9884e397a8e9d1d31a3d478e0d19184a3bf074c68f91a923a744f46d351c18c0e1a6a36ccbd318a2457c8d08bb3065a042436c51bf82fa12841138c14a36f150c2af51a1835e0a7c1c1836ca2d317c42e65153831a06546fa5139822e0d2288ec28f03a6021403286d122ce474a852c1991ff13fae03480850112)))) (q (q (ReplayFast.packedGroup 6 0x326c6ae82651ab547fe3ce8089011a47fc3ce8089011a089c13f51ff859609f274bc1671d2d39ae044808d0116334473581811ab547f61a7835b0fed218e1ad8862a3eb00e4698c47b1a6139c604680891ce147ce0b3885aa3bf023c04691689ce30b2c13f4ce784020a0266bccd723be35d40bf8ce699af335c7384e6f8112022c7378cd50302357a8f7c229072547a61a7837ea3cf00a4063814499bf06040bd8cdea3c70abc3144d61897e133266bcd610302335a8efc17b02fa32a2678c17f19e1477629b8644a3b7016405151d38bc643ca8e4c23f0665078e0f181e50ca5471e32981e50691471604282870da146fe23d839b07da462c22b51a988fe0e6c2bb83eca34315dc1f5519f810e11f43a35195852a067c366518781c203ac5c34d2988c611a4694518581ea09d4051517d81fe45860d280d8a2a703fc0d380d8a2a3125c1fe5145853609cc89ec1d704ad44e6028807ca26f16942d08acea247166c2cf8597158d3dce8358f730aee414a88bc53b0ab9444e81180d901160d2285cc46508c632aa854c2b506f918f6659815519310c8608080f319610c6618c863d064142962da8072a0c31414228505f84ca026c8a89158a0bb161410c5049832a042c0b450258b6a17a2811c08d054a0362810c5cb2185405e08d90eea01b1aa435a4ffb97ba16d45e94ff9839a099c8ac4ff7850e073413182469fd7120c2b783e69fab06a47e4c11502890f6624783d89f8b06ac19f8fc3854a0db27e0c33f20ed3ef62dd834d04720d0a7d5c0f501453e9611f85d71f313e6e29c855a9edb0ca4343413784020c1a098c137003604c27b5c5d70d1d3da6152837487b30e9c1fc43cf879e007c1ec4f6187420f42792c6810c8e1582790c2e305f13c3632785649df70bac1a44ef985b218c277bc20906193bd627d867a9de70b8c1ab831c9dbb13b42664ed18a861722760c083010e374275ec6570cf53ae616c83929d6b1b8c3974eb3899a18ec33d4ead8c721562754c5470a8a00d216ac2c305a93a9e2ff80d89d030ad41364e778256061a730c1b70309397e1048306905f020c043882e9cb7094c2e54e3b8a86158242bc253068520be4178dd110ad38b617283389c1b075c12c4e03810e02146ea4deb8caa19ea6f4c2cb0715379e24584b701b1375629d85be9ba312fc2874d9980ca1c7489391030d9a00348d64d8b810e11fc3a34d7b811203cc06c4d67873e10b41fb4d4d80b21782699cd4d032a34ca6a6cd4d1bce06747544d4d8336065c0cf8dea9a6706640cb8e3e9a630e6c20a8d0387ce465403a4ced83421bd266ec1a70202467a643c03f01ce108403a46d98a921722357cff709b23fe2356c6ad1802037467646ad81ca037c5cc44a1822a44621efc08b0a36036401181728427152430a41b58c3a15bc2f3414382360bac877407384c6073488b4047808e01cc79d91f51872050c760815702a2366435b8e1882873e240a181b5235238620dac38901fe0c548bd8f92828747d461c8d99029a386407f91e280e7011c10981b501b60f7c07280e900e603740a18ef319da3b4414781d31f8e39dc6a68d7b09423b7489f913923411286084832f2172092c09286f704f21b9475c81f104c2028c00d85dc828714c469881431cb20554297905c87bf011c7e283df036a084c02384a10d5a1abc62881b501b6084c0238229009e01f421986d9240a3c3236cc04f093d1abe1168c0101be3f1c5cc46ad851e074c357822d0d5a10f470646ad81b601f4026920289430f7c0da804724021ab411680ed19090f7e0da804707be12845f792111d0233740718eb48943011c10983df0942362a1efc4a11d3612840da80db0426011c36c853307be068c6438cf9870e071a643cc5123fe013403e84331d591b660da84a11ba2011c2508c51190e3eac85444a1808e3af402381b50db2068c25046d9990e06d406d8213008e0e2436c8e811a651b6667c8533045a3acc36c4c87836a011c64380ed1a05321e64380471bd206d406d8213008e359c7b08c5101b63744026807d086a3ab2643c1b50426011c6438dd51bd31ab47684dd59ace362a6e8cff501c6347a6c5cf6918a1359e06d822d071234ce5e9917b062a3182643c3df0db233e40a7822d190d33e61168bd28db308b45d946ad845a3002250c0db23090f7e7fb8da7029e38b20dac3df0db206d473b81571ace054435b8de8836b1b641ef8213008e1ab425081b522be33e40ae81510a5a396a67ccdf502aa14b477a41b5808e084c1ef86d909421ab467c8d330d6e06d2699d1071f4a040c0e980651a6644dc2388d8b02ba054472d8e5d090a12047308e4d0c5a10c425c4cf98db2011c10983df09421ab467c81b11a6637446c540a58c2e029430a4dd182a206c40ae8e5b03a60a3c197824b0dee44cc2458e5f0dde15a42ba92071c9933e68838d331b1605740a885271cb5128614781d300ca021467c829f1ba203040c581af036637540a88e591c5a128472e83830da21d1c8b3872d048e098416f861b1cbe109c8584dd5810a3bcc6ea8ed10d9a44c41138eb91df200f421380749ba333e43568dd1220e0a7c8a98e3b02a238b42508e029c770a7c6ea8e3a9ba31ab48b28cf9053e454c6e88ea702a2380c7164ea7853e38ee7688e03870644726e8c29f1c0605447168dd107061a641ba4e0388e2) (ReplayFast.packedGroup 6 0x459c3618245000e026a7efc50502dd3e26143905e9f0f018c0ce86d09ec30ebc3294ea382320512666cccd0bcd170624985c1075e118274fce9f024a04a44794e9f915e049c4e34e9980d6446a285c1670a153a4604c81889d1b19ac3404e8b8bee39f6337869a9ce3196433b4e6f888a47842244e6b8c7e157272fc3bd1c2f14ec2ac4d078c761332682c1a52045218e31f84c70ab921262a0855e907b15842af805f1ec1205e04c846e8f9b175429f85b88f930f2c1e680348f43006c8de477d86ae0dfa3b2c05901511d76047808d1d211abe73883108a07140c188420d8112023410682808a07022404682cb09ab080413e433984020c32188c31106721d943ec877d0fae0e2432e87890a0619e433d859b0b421f4c3e886af011e023405d87d50a820d3432e80890eba0c7418d84d51a0e02643e446af85c20b8c72f87a089ab19bc274808f04220c4c2c586990f9a13548c786ae8a070c4419c87650fb21df43eb865d0a061f4c3e5c59b0cf1140e337869d0d3e18043ea85110f9a1f3c26090870f910c4619c87650fb21df41c491e70fb61f5c32e80cb0192023c046808b0cf216843e880bb0faa18542eb8e371f1e3ff4751868f0d1a16dc18885030f9d1e4690780748efb00ac064877d04320b641c480c9018e0e2c3c883768efb0b641c48339045e079c3be82091e421e823bec2d907120ce43b287d90f120324063838b06ee1df43e987918bee3be23bec7d105b2022404685970edb3e3469282651f5d1d9619c87648ed3178c71b4765a3ce0224014801901161d743e687650f9604bc3b6476587121a1a19cc38923ce0ce43b287930efa1a141ff87690f311df63ac808900520064045812f0f221db609381410a5e48623b4c5b301960324063866d0cd61e5c30c83770f3e178c1ad8fde8ecb0e248f387690ee21d943be823f011a050470b47658ee2023c0168019011a02ec1ff87770d0a13fc3b6876507aa05041de8e288ed30e2406580c701161da40b388170d0a19ac1ff851f1d3e20f411f88490a26221241ec08d01163a3240bc029003204bc2978e6e8ed30e243b4808f011a022c4318d05047e011c42d83ff0d0a13fc047808d0176479c044802d00320f54296883d102e05043c343ff811e02341ff4d058192031c0148019011a3e1c1bb866b0d0a14bc0978ce490c70d34431866b071a1a14294869e99ab049c90a433986720e243ce87810112022c412809910c2059c66a4cc78cce14fc32241e18cde0782416c2e906b6472240ec2691a0d205629c86448f0f1e1c6658463198d1e1e23284671c8d1dd633586828ed3032401582190a0f19b4341433987123414047808d0a0e08fc19c87751f121da219cc2e9047e472419c834d1d3239aa283cd0507120ba432e88150a0e39f440e91f30f0d2056047808d0eda1dd43be84bf23b9141e17480890116141c40e91f31d15141e32e80c9011e0224046802b011602ec2e785370a92086402388150132191466a8507105a217442a85a1243b0efc2ac4815902a191425f8816a3bb47742e74f89889a3e2290bc4fb20e93a7616c86369d330e2c04c82af04d93a2e04c8cd49d07174c3474e7d8712032406382d90716477c1bb4e6d8bde18c26cbc2090ac134166cb87908f0f023c044802d0032022c66a8e9b08ce119474c8e9d09620f421c4c3891a0a39c4191878705d21e44734c12905f5386e0a087929b2f197433d84ed0f25363631385d30d393576102827c9ab7022404682d304fd355e1718cd29a830b8c17d43898712341619187a105c61d74669c12505f5333e2f58ccd8e761b421c4c3230652356c8f38029003204b46668389070a333c6698d050f5a355a682c029003204b4044832f0f5a32a41328d9c99a70e141c48029003204b4044808d0116334c68287ad194609a490b8d971b0a0c5410e8d8c99a733446f28e8b1d1e0c541348e83043a39f2667c2e91a820ce4130808f00320234015823f19a61df466780bb041d3506047808d0ee213d40a08d5d047e0cbc3be80bb1a813576046852f1c3535063ad826101120064046802b041e1ddc0f68cf51e15333619191e7011e0234666875b1a8208fc3be80bb0eee07b489d4d4180520064096808d0f5a35040a08770999b0ca46ad8323005200640968ce5047e479c047808d199a47cc0b380bb0b9e152432e885922962152666c029003204b467280890116355c6ae8cbb029633326aec26504ce060473682271cd1355e044808b193609941338d5d044e355a682c089011a34140bf8d949e2b099c1318d129cd71da40b3881699a70224045826704c6334a67accf504ca3c526b7c53b0ab533960468e6b19ca05f40bf8d6e99cb39ac044808d194605ec67251f3a3e61df290dc44d0b71485e90b9219070a351a3d6d21b024e04943d6521b8eb604a43b652199a7232640be8d3aa42f35041978d38a1bf19a486f5215897a484e27784cc9ab71f646ad878102ce2182908c2e9241304ac17d4f3b8cd2050427784e29c3308fc2268f931c320c5479d52078a7608fc902c44d0b7d39fe09484cc9ab7356c3c04ccf811202340458ccf1cfa099473f520383ce44ea900c089011a09fa8ffc089011a0a026add1ff240202240148019011a022c191812d0f86049464d8d5704ce356a900c08900520064046808b044e0c8c09687c3024a)) (q (ReplayFast.packedGroup 6 0x168446f52e1840a158296fc20505054b7609584d2a5b72ff43fd52d98b46397a96bc2a70c614b560ee82a304bd4b4e350869f0cde340a968c4310b194b3e335869e826b043c09a52cd859e18da965c4cd2593190c17d511b81d2446a002c28b0009442e0cb910a9e6704347994147810a051a7c4c5972471026e075809a9e2b03847c44cf59e2a33d28cac06523294b1e23b8516836b120c0da43df835a0f7a6e2c4971b894a663278344a4ef126c94c5275808649d2931c06524ed490e20a9242a48f498c9234fdf83323f7a8d0c483234144de2cb91369e63038c798517d853e45f279dc4bd1e7509161488244a16303b4858494b81d6252a3aac47b0ea91d4e0338752a51711cc94552c5835a05ca938c04124e1461e0739186a58716547cd505d855641728d3c1b3234d3bde1918ef68e9f03743a752c185d60d0a947c1ad251d4afe0d686f4a10b170c84246fb85461bea95ec057041d4aee12c82a7053618d295cc22d0c694ade2bb86a6a56b126415380d8a56714fc2df52b1892a359a957c64b0685478e2e991e2a55b04a490a52ab8cc21a32954c66d21d54a9e327858ea54b039c35352a385d60d12950c0f7014d475613191d49a07124c15385c50c251a9e68186a6a53f016c09a4e7b877e445a678c3bf102d33866708cf11cf54a7608180ff0a694a6e2d1859d0b4e2d9294cc40f24954a5e94a8ad30baa2b6294ac5db0bae2b32922c5410b11430692290c0a4bb0d2413990c68e974914648874b1925491692e9244a5272c941df8af8a52316542d185a115a1448e564912315854a3e08e90eea51b013c84f48939126226c1df8894a5170e642318450a5130d241bb507f83ba41fa943c04b0832155c1e25285835e0dd2308c1d50431183e30780d70c214a06129827a9b37176c3474d899b362eac1148d88a4af0a2c077862321293ad620b846901c611d41cb8eb5212e4772924c73109453ad620b8469008a038c27783c31d6a128a920c0830216065488452398cb219e28c7c2e30c8937262bb918e97fb01ac9208bfd1b9248e420984151cc948e6035806917ae10445ed409b8302026a6e4c52d00d601a45fe8dc924722f52918c6c10dca07ca6e4d24117fa01ac20784151cc52ff66e4814d24ae49246e49241029601a4918849b0a664a042038bfca50712fc265528180d232442998c06a4fb1bac8d65267a2b2459c8e24ce1830205ec67052499b9205346e4814f00d249046e4814b180a495c63984030a62323a920d2411b9249240a6806f00d6499a920cdc924924904299927c813709a404d527d829a01bc035927ca4ff0ad41c0524ba496106c2109050a4f7089c2b052419b9249ec0909241249149f672784271ca949ee92481571b91492603780691b9249245ff806900de01ac93cc14b17a149c60c09270a4ef02140e986a8a4e3037c04e524980d201bc924852f18f94926034806f00d6053c5e85231a48631dc2018c909dcb49246274dc99dca495c6e48023002e14b40979230a4871034921523180d248c45da4ee59b9214b47728421083649c40379050a4eb09a404f4ee5a4e2495c0378ee52497492c81a4ee580de495c9388dc900d6390c2998ee4a4e31054207840924ae41046e48533082a102492b927102a23baa939c1511c9549c60358e4aa4af100492b526f847e406a936c5db24d30d5c8794fe1a4d2313c20f8fe0a4d3104c2028c4c9b9310040138023002e0f44934812f1b9149ae32d867aa4d3008c00b812f00de01a49348bb1083e36e2934c413080a2eba6e4c06f00d22edc6e484091b7d499e72884291ca94996208841d18d9491e9239037085240e2923c41f248d498e20484150826410a930c1d321ad497e1478ff8a4bb104c20a840f20c91bbe14786eea4b71f8415a8830a4b3221c15a87f0a4af009c00b83d08dff1ac437f52559902101463b525398fa31cc2038c92a4a30db462f524f8c021a72926cc8508ce2e6a925c4272071492662c84071899491e2109052a48b4914212842720a54916827842920a1490e2038c708dd315042b0459181061ba22c6c5910c8e1632766ce2902a23b3273ac42108123fc2675c00f07d9336e66d8e7502fe33aa66dc18102f6336a772c1511dc94906037806b1be605346bc523f83964782910c66f244148f61cd845097bf48f45c3817f17bd48f60c0817b170948ee00a871f07d9340e00980071a0548e6037806b00d22f6c2068bd0a46f0b8c66352358a721562919c2d3072548c60379231081e106c6dc523180de01a45d88403175d4166035806920b148be09e813b221148b609484d2a45701bc0348446992b01bc0348c950aee31f2109c58f04261642914c65f0bb61a32913cc5502a62f2a82ccf7920b22eac035806920db052c5e5505980d63de40348bfa9ef33de40a881571a893de66b9814d1bdd3dde5ea814b17693b5e0a88ed69ecf41647bb8f670ade3de282cd06d20ae15c482c506d8aea15dc836522586ae4382911c15102ae353a910c06f00da17dc2c8521f86c60e3a907c06f00da47ce2a0858ea3c30a2486b46a78d4e46b28eec397080a0f928dec1cb231f0a5c8d6511b89463cbe7978730809b0134078807ca0bf125c1fc4ffd8a92174236dc6030a921622361c0c501861a6430c41698742116a002c32f04ca1b0c0b4800500223e22361c6db221e) (q (ReplayFast.packedGroup 6 0x44c3294fdb86b63f6aa47c54325c152361aa92ee9e870d7c7a15489a912297252ac4fb14a9009e00b802700d201bc1eb8444a90b12542234b0789f62c1a52ac4f514a9520ea429482a903520427c84ef1565522e59684ef169d52262778a6692cb13ec27a8964960f13d4583531da63a2a842788b06a90f29042788a54a90b13e42778aaea9072c1c2798aa0a9032c2c2798aa4a8ff25ac277896ea1ab19a486a547d8b2e16844f9547b818603041ba5479873e0fea889c4af096e444a8b8c49322e151de11a9139045d51d62cc8b74a8e712c42235471889a2bb286ac51321a951be1918eb8a8db0504718546b853e0dd29bdce8b03c24dec1b48de6a6f73a2c2fb81e10a3618d41b4937aa8d3512433b50d589824352a2ec3bf28b9519e4c18a8521522dfaa32c3250719518e336936ea8c3031428f545f86ae42a2a2ec3bd1529516e1df83bd1515516615386a0a8af2c4c9568b36a74312fc9d054558b2a17546b753d586d24f541a1545383f6081c01a545186ea0ab4154858c88db0244236544f8632052c0a984cca89b4554251544b8bee3a2c3188f170c5d512631c855a9adf35bc31382632861499e1439266a88f0b6c25a8634a88b2d7473d8aeea8870ee47245441897a13bc99e5171811e45c2a1fc1ed25854c3e1a6930ea87b0d34854543b82520bf2a1cc53b0c8950de0268230a38f471c9db5435a82e2a6aa19c3bd250550c629d85baa85f437424c92cea37301bc8dc44c38066130aa16c44d08d545fe17184c122fd50ae1938774a853050458154278c6e08a422154259d120f72a11c3bf1c2d50861a692c0a83f19bc34e541d864a1dd222ec49108b9506e1048562a82719b442486e928261a0aa0cc5d7164d2b86570941785c639a2a0ac5d72655504e02f854107a20e7c10e858ea823192c3414f6986923da41a2540f8baa503615a8626a8170ecc2655409879a158aa03c2e126954dfe9bf906ea80b175c331868ca1b30d8c86c54038bfa12b43175401839a1aac37b91589d6713ec75953ff8a221a7a9eec50927ba143a9fec5110a114fee25f9080a7f3007401983d0a7ef014c11853f58416159a9f9c6630d1d4fc6171865d06354fbe2bb91e0a7db022c01093dea7d70bc41a153b38cae4eca9f4c45d27cf12442499372a7bb05949ee53e58b1e162410b8614a7c7113499c53e1871a089c1c753df868a0d1c04682f0a7bb14449a353db811602341a342f185e20bcc01a50d9868e0d14046864b21b14d1e9a393cea7b30d8c1c65259a4b21e6a9ebc29b04b143661b190d9068e4f56153869ca7a7126434e53d18686421432953cf86c61a7a9e6c3a108c14f2e10e86829f7b14fc2f18fbd21e54aae28992aaa793163c2c593c7892e0fda9e2c21f0b194f0e289868ca673130499c53c18bae16e431c868ea77f15042b153bd84d20bf29c8c3a108bd2da65b485a10b4e2b125b4cb690b4a2b52969d2d327214ba6974932aa62b121c98a53bb94da0d5c5b04fab80aa3eaa9dcc5970ced4ede1a48345054a09629dac4e90cf54ece32c865b16951046211841d082240d29d8c64f0685061e0928186a75f151c0fe856083ff151c0ff8560a75b1bb42c653ab81d648fa9d4c2af274f0d5c1be53a58c96163a9d1c37506854e862608b0aa73f12fc9cec4bd166d4e6e39d871ca7330efc1de8a908aa7154c3224eb382523aca9cbc3bf09a14e5612c8342a727192c3278588a7230d8c957538f8e721c729c6c12b077e4b229c5c4e91d194e262e98634a70f0d34872538585b20e2a9c1c7410d99456e8ad8636a2c718bc8b18636a70349ec341537f83ce15829bec1e705f94dee16d80d8a6f30abc31b5377812206229bac2a70685466e16d919aa6e719ac34d534fa69e0df29b8c66b26df13fc340536d8ba616e29b5c057015146d617191b4a6d3174c995536783da3c829b2c3bf1baa11b41338e7a9ec30eb47b053638dd2163410d8634a6c31a0c9afc2210c614d76258862ea6b7174c2c6535983da0bf296bd2d704b14d5e04c826ea6ab0264236535385c64d2a9a8c5d3269f0abc318534d83ce39c6157827a893f165c738420384f609fc31b8203093d4d2e0f382f8a69344441415315a62a11829a3c64b21894d1624d8636a5934b242685343877e134a9a0c35716e14cfe25e933d877e132a957d2af0d3d4cee2e99100a673144c28453378cc2144c348533581aa0dd2999c5a10b462b5a998cbfd101d1f765fe87dca65f00bc877532d855e0e02995c66326530d5c34753278062007c099532585aa18ca991c1671c594c8624982a72641164e3378592a62b0ebc98a52d785364b5a990c25f0066118298fc4f116114c7627684f7155d4c6e2cd8370a61f0b8498753198b3639c298bc34d0d1d4c561d0855ea5a70d8c96953138b4219f2988c539231d4c3e0b28344a61b150497f530b8a7216542ac530982564c1e25f84d0a60b0b2c96f5303843208ca980c23504e608ca97fc66d0b114bf61ab8990a5f7175c2f18acea5f3175c2f18b22a183175c2f189f28e9743043a5517381de45ca76ec4bd1db92c9e2ea8b26945b0d545165295a52a2b5276ec12b1db94bde276926aa5eb04ac6a052f382561332978c92702562cb2977c5db21e54bb60d080d8a5d716841b852e98ba618c2973c12b05f91e9e5fe87a6a5cb08142b352e391c2) (ReplayFast.packedGroup 6 0x569e55289b102562382ad2c65d0cf1568e54e85a11545568647d8129116d567e58e8b2d0b2a2c922ffc5ff0c6156762cd85a1162d2c6e58d85971645566e48e8595124d5666a72862eab2f12d431b559581ee03c422355258092549287cc0ef21f1564e331835b0d1d56462a485caab1f3d4c71a83151fb956361919384a68f069c0d09346a9cf0d8ca1792cf29ce43721a0c341257e4f42ac5c3291bd1539ea7393d8ab130d3c80d837d1ce308e473855878a76463aac2c2b51e25560ea488034ab0318042a4866f0b1555fe1b1838aaafb07b44b0557b8c021622abcc0550151539624c94e4aaef18049b95575865608ba686c1ad1a1955ce030806300ce2f42ab8c5a1121d55be1ad82e9066555b62eb85baa58b094c1a3834302364b127d6c5491f5914f6134801300121bac35f86b124ea07cc29e83b70ab155ae2f786d8aad3023415394f0aacf3f4c2ba8f44aacb2d242778b24a56f15d4a9f5125a24a1bba831ca7d06b62822826c483256d412e06e80749ee3183c30984990d3d3dbe153825e9ecb12241fe4e73a9c61a7a6bbc3bb0ab12d4618e864309c929962d08e16945b29945168b5099d333a47b7904b0aee418a674cce91eca15bc7b84ce98aea15c48264cd999b205fc0bd8ce899b333640c08e729acb35946564d599ab232826b5ccb31ad605f46bf4d639ac605f46bb4d659af205f46b24d599ab205f46b6523190de1e740f687c28dcf010c134923124e91b1637386c4a44f0ab430a4e23a44e05740a88e30989331240ae81511c4531265e481531891558e0f18256aac3141462b4c7f98fe141463c555f892205a2aaec1511aa5377e6ef84e11b95556e0f19076aab3040c25c5557864a1a1a215c42b1a69555606080d50971534624393cc9a8706c488f4ba99a8653445d44d399a7205445d150f9851a43e2aa9c14115d955460a0896eaa9f32a464c954d862a3282aa5c14b194d5526042828704c643f2aa3c8dd0b46246aaa2c04f0265550e88f85dd0182006c03e5541891e0e9c1ee51bd8ae246f437887430b5554fe6cc83e72a7b003ca24c01321ad49f620584a2a4c7498c93e53ff9e864b048c4838a92c3512433c495f89d241d24adc473094925364a689319262505c4ad495d8cd60c749ff84e2929b25744b1953b12be0c9c341866d12c2166484e894caa770c9c1049411060d25764ad92f712b954e6a6b836ca8d31684a34547f8922116a4b2c96528fd54de2a4858a83d707ac89d553581de11dc87e553385a60e3aa98c05f1bf154be2768ebca54b15dc2b88ff0a4770a2495250ef834243ba8cbc39b08f6019c04381950da6457439587190d7e11448ac8167014102ce0779196815f02e405980af247545be030916eaa5b340c24985c505aa0962a95c463250d477623a84db23b940861d390c3204215241ee5529811a0a8c06c552788f60e6c1f241e584b6095c0f285c8aa4b0e5c20284c90785350e0ab81511a85548e2a185caaa4317c4318551f8be2172aa8ecf4f062a3f629ffc34d27fd546e38883c4aa33152472d551783ce08c276bc3570fc938ce7198ed718ad54565fe87feaa271714230433585ca0cd2a88c5751cc9543e2049040aa1b05340a58c069caf176c72b500da01a01d2a85c2e9069e0c6aa84c2d30c61541e2f08282aa0b396c12993b08137010404d53218b8a4c8293ac0e124e948be031922e9e0f065c78353bda77a0e02160c2d105820362a81c05d219204baa80c66b0d360ab496754ff840a1ba2a7ec04f00f953ee32d84f50ced53e6337860d0d3953dea2581e0a9eb157c9d787c8a9e701741e854f18202450aa77c69d054e4f541a3811b02e553b60e294e29d4f17f475354eb897e53a609384cca9cf0e2ca72c2a122a5538e1b3836501b153860e2838e9b2f15046cb54df8186031430a54dd81a6035430a5253a48e494aa6dc34f06f95366116874aa9af0b1c2fd8634a9ab1924325811ea7db031c064837527d900160708004a9a7159c2b0854507a147d606e91f4a9a3055c0a58bc8a99f13b455a54cd8b06194aa65ce311b56053462a54c980ba04caa5cd4b91509531e2a38560a90f521c27684f7148553167918d2504ce3e32836cf7917f641b45d5532f84c60df27d6c5ef0b953df637d93ac903b3df440e8f089f074cbc12b4f199f163eb41328d229e1733d47bf8d0904d23c2a787c83d1da137e60478df89a2f12f45544d0d83660d1267dccfb1f06345c1338f1899f733ec13182691a1933ee67d82651e1d530e14d825aa9830a6c12b54bf80be157a5b0cb3125062d82798c0451e6152f60eb825ca8e30bac1844b37966e51c45a64df9874200d26a8c45f0a8a0e842b24bd797ae35fc5db81511aa12f5e6028bd702ae37e2602c14b029a30124fcc9f912790eb61d6845aa8c30304a3054bb855a1862a57d4af13053bce3318ef2a9730d3c51f54b786aa0dfa9ced3a1273a2c4aa4cd4991b6952761ab949ca96b0b948e454b39f6e3c9c1318f94a963046432949f9931a08fc4fc54af96fa08fc51f54ad881a109c62754ab8ac2193c18354a98b9e17d412b54a785da0bbc01a54a5a76619eaa51c0c3018a1862a50c2ab0431527e31d84caa93b0d6c505549b9476178c51b548994aa5222a4cd4951c79525e6258da102ae3b2aa4ac14d18c9280e1ad8a02a9270d5419954918222))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c21b83d280230a44282832f0e521c9c3959167221e1b4c7ef816d012600441224b9f80ce038c89440958a0e479c3fc8569011200a4046808b012a2e7c5f98c3d065e0a445e187170e321b547fc9049182e05fc8578bb89787023c644839b08f600b400c83e70802101c1e98c74812b066c3368569011e00b400c808d01161204270809517de30e4197829117860fb41f5839708020f546374bc3811e023461c808917321204033807f0e2e449c38c86cd1ff2038460a8227188902562b4808901161d4c38b86d5178602545c2832f02163f7a5e1c7530e361c3c2708481033602340458be5021614148c3835b0a3102562b48753224e12040cd80670196032403f808b0522025436680e101c62f9c5f882210b1a18b405247f98ad2023c044807f011a022c5c98c6117d630d43fc8bcd012a319a3fcc08f18c202245c9866d005a0064a31868107aa149c9218c5d08ce1fe204ac19502160e6c23d84e10a0a1d4c8df87170daa1c8c7ef816b08a209041218095012e48ba406c80d015e223c2b48bc310992fa69ed95b497871f1c3f983570656023c630839b08f6023461a808917260bdc8f38bcd02820fb438b871d0d62440c3778c1f043a08846088cf5008607340f8480d815e223c3e881bb0fe51f461ab8c4a83774f6c6f48310815f15a4426808d011631fc05781e1037621bc44188890b4620343e88de9068e0c423e8c7d110dd203663f888310de15a43e387d18fe64f6c3ec8067011e022403f808d0116479c1a78b9318c22fac5e68c3508f60e6c085824307ce1c5c35480450086445a3e3c08d01161f1a0ddc08d01161dd40dd87c7868e0e220ddd2cf0eea3a340f0808d01160d1c0638029028a15a4047807f011a022c4068221044e1f1c3e88be5187230d40dd8c19181a065c23d81cb052a435a3e8c08f0112022c3e88b9318c22fac5e68c1f18220e6c08587d7851e074c02192628fa3022c1978be3062a2efa3e3c7d10fae168ca3187c6901b031c01481450ad2019c047807f01162e6c5e1880d188231145f38bc90522065c23d839b0d9a449c5f0c14107d920365f09463101a1f1c3ef8623069e149c6314be1805a0064200852707aa490a5e1c067011e01fc046808b17ca30e461a8c3108f60e6c0cb828b0d9a449c1f3840d0a4e30ea057cc7f015e1dd4441808f011a30cc6288bc30b6a316a5e1c0af011e31440458be90eea1a64ab08860907302340458efa815f213441c80af06c60e22057cc8518fe19bc2b480c9018e0224014808d011630fc057836d17ee0cb410e822104fa05145e1869925fe193432791c6978700440459187039a2f8460b8c471785461e046808b17ca2f1c61e8c478ea6464c7ef4c3f9d1a2fdc1108b9b811230fc5c7918701de14cc5cd4c3f81c2038c06f8c470a662fe25fbc66f24a106ee044808d171a038c06f8c3b0a662fda057cc85073611ec03380c7011200a4046808b03762f945c680af0d32163461f821d181a0884021814518622f1c1469240815f023464281bb01162f940448b8d073611ec337856900ce031c0148c3d24a208746068043028a2f1c08584e1015e49020ddcc85073611ec3378569037649462c7864f1e2b0324063808d0116367e1a4836c8377019c06480c7011200a4046808b043a0db4110814504fa06ec5f38b8f181e2f24021810b2482050405741bb811206ec1328263171106ee0638029028a0cb405e878b24ce06ec09e81c71781321674680c9018e02f40478089011a2e6461c8c851b3e087460a92a90442010c0e6826706da09f4622832d0f163c540de81c71801367e046808f1872022c5f7856900fe30942c6828f03a61a646cf8c88990b023c0448b9901c61ab42998c849c372e346068269186131fe33785492af520e63ae888310c220e4437808f005a006441283d7077e1134637484d811e02340458c79186e2fb44268e1b0eba572444185b524a2320c34c8c7f10c1573e06580c70a3d572e1978c5eab93022c5f6808d186e0084016801918be4f7c19787d8a4bf21842268824a4a3023461b808f18f216d4641886f0196032474a95d1104a574c40883bb18d9386e33686830cda4aa41938e1b0ad2022c5f6808d186e032406380190056308c2c781d30dde193c375871924be304c107826106920914928525f811a30dc0e9808b17da02245cb80c9018e099c92f8245065a494270dc0c7005205145e8808d186e0224110821d188609f460982631c35213601680192b965754ae795d7109a57441e9484d818e00a4ae480c7005216540a28bd102822132aebc089003202340158c6d2bae155c6098327044e576613f820eabaf031c01495c9828a572442155d590de16642ca88112ba22222ae9c02d00320f5aae8c02d003212c41eb8442ab9f1dd434180cb019200ac1ff86190432573664185711845572e0638029028a211cae4c14117a1571e06580c91d1a1bcc30c530dab86023461b808f18f2320c2da8883261a21ca17ac03300620bd2ae2c49308b5570e046808f0175570612992812b7f0a04adec0f50bc156ee100827a85cf0b9c09182fa84eb09d48a055b989263232ad8d5b1139d56de07c9138ab6b356c18855b3a8fa27ac2cd89ecab630efc4e042f98c820be2ad7c7150e19425e84b9526ab2b1114aca8d4cab5b075ca9855ab805a0f72ad4c4652235) (ReplayFast.packedGroup 6 0x3a3c29f91b08ee302240468f0a8eab025439b874906aa479c09d95cf0f2a1e4c0a085131c7d1d263a4813b0f3d1d26ae1926f11091cde04a93db019200ac38d87750d061f6c33683570432559c3e9471b817a006438d4095a7b617b43e285ed02760252394c2250b1d0256ae187ed0f1608fc05e8019012a1c6e115807d1e4a10ec2b340958fda032c064808d0eea1a0c3fb866d06b602543f545ed811202349ed827f06210f4e064802b07a60864228c21f0dd10f4e09d879d01be1fccae188830bda21ec2a083d30b1e1f6433782e9047e524c447416d868e1f6209dc089011a357206fc7c70375004606480bd003200ac00880df10de01f409d887b04321654444845102da2fa42f6c7f30bda0d3c9ed87d88bdb02240469567045617b20b6c8890192031c0b6836d1ab61c220b6c0890032023401588392bb220e43e18401005200641179575070a1e04096812502d9114606f886f027621ec2ca8889019200ac10c80c70052051411482d9059e08b43f984512ace0db441c92311e3e15d47814451869e1f6441c92311c020c54781413b818e00a40a280df011e0224046808b0ad21c6c2288229044608b421b8ee703760d2c3f987d9069e406c7e98e271a363d1478e839b02761f5a228c0df0e3611444448089011a1ca49ed827d0fb2079c100913b0f851ca6044808d0f3a4f6c3ec83110fe60d3c15a8f7f1f5208ac67a471b8192031c044808d01161c6c9448377086e20e41128223043e09f43ce92311e123c4c1328cf28e37031c064808d01161c6c11184371b3e1c9e1b182cb06211c6e38d88890e4e10dc78a83630d5d1c9e044808d044a087c13e879d0e1220e41b192312b0a1fca384c0c9018e1c2238dc5f70b1a088c318470986220db2228c08d01122fa40f087f3111e0d5c2288223043e17b613e8f0b0f3911469b4858c886f192c95343d3811a022c1a592992749037e06f80cb019202f400c807d07a60c9ca1586830d0e192c33683ff087a186431a8229060d0f4e06f8019017a01f406583d30eea1a0c343866d07fe10f48b143d3811a08b4044822b04fa0ca411280df003202f403e84010c36031c0e387ad003200a409680c7028a05b43bb875b0eb21dc40f681411a7905b6044808b19ca35646b285750dde16bc3a186f081bf02f400c80df0cd605b21aec2631949091664f85571955037e01480c7048a0514064802b0cda08641ff860f0116023432592890696023c044835d0d0e08b4115827d07a633a406f8437089a21542ca885c886f21a42ca888087a703240158219011e023442c87d3103621cc70c879686bb02f400c867f213a01f2122c0bd003205b69b7807c81bf20642ca881e812b18642f18f98808f02340458c19065e2f8a008c011109a03240638095048a02bc2ba887b008e037c439816d27b643ac1ba416d8192031c1bb809281bf023c04685cc808f21fc064802b0432032c063808f011201fc046808b0c2e18642d9816d008e193c23d928917d20d2c3f587d306ae52dc5c98beb186a063406f828f24c102be064802b0432032c063808d011630645f180af0c2e18640b6864f2512307c5f4834b065e1f141ab87da815f03240158219011e309404680af185e15bc2e68872848b03240158219011e0234344824506ba306461280af185e11ec1cd856f052617b443388730e9245a489388770b460f9a1aec689018e023c014808d0aea219c1ae814507a605045e38bd317ba0a3c23d839b0b6a17b49cd8fea87a7023c04685a310ee477c43981411ff62f1a1aec575108d0916122857510ce211c2ba80c900560864063808f005202340a2835d02822f1c5e9847b073644941f3435d880e10342d1887723be21cc0a08bd5222e18b4a8b4245819200ac10c80c700520914423814502822f12122c029018e03240158219048a05145e24245819200ac10c808f184a11ec0448b8b01162f8c0468c190d12019c085824518561a6460f835d09b630a42938529184e2fd4071817d22150d760468c1901162f8c60f832f052206540478c2508f602245c5868900ce031c05e807f07a61004a93871b224e1c24366835d01be0de40e38bf487a720042cc8842848b022c5f18195011e30941cd847b005a006427085050a321cdc89383e50802101c1e98c20812b03240158219018e00a404a866b10f6051442885750ade2f1461784e10d2630aa04ac6470c9603240158219018e023404592890696024c04a816d811e02342e7409590e622143ea857506b6307a049d1e7019200ac10c80cb011a16cc30c8093012a02bc2ba887f06b61f4a057cc190b6a30ba04acc350b6a31aa049c0c9005608640478c6117a60c5461240118192031c046808b015e0044049864b2511024e00880af0192031c046808b012602542c44093815e024c06580c9011e023474a40958c9e4a22049c09501260044057884d0192031c00c802b28a20ddc6ad8839255248c4107885109c2305a049c093012b02bcae74093a3ce15a4426808f005a00640458bbf17b22f4c28284810736024c2288725224e0f9c200840707aa2f3a049c08f17a602245c1802d0032119c1eb8bce802302bc2b4884d00ce023c044807f005a0064046808b101a479c3fc95cf1a6602545df8b83178e2f645e98505052212041cd8b9f17aa00443aa845708a22f742d984672b8e)) (q (ReplayFast.packedGroup 6 0x1c243f9834f0eae220c11f87558eaa34223abc08f011a3ff23aac03901ba023c0468f931a623e4211ec089011a080409b822104f908ee008816b107202240468ce723ce1f6403080c9017a023c044808d01160c443ce87090fe60d3c3aa888905be0ad47498f7f1f66344c7da8e1d047a08ec23d839b01ba00e49204755811a3eb42fb8883105a223a3a4c0390b62412c39bc7430d751c9e3e1871b811202341be913b055e079c13e46f99d2a17320b5c01102d61f0c6ab878088a33b2c0a88e2687a705346d0416d828221420b5c16d02d6031c0148145017a0064045812d038e01c41e9814d02ae378a1e9cd391aa9090e75285751d0d06ee20a924a82d705b406380bd038e05aa0b6c0c9018e023404590eb01be192c335928882d71eb400c8029025a032406381bb1d1a05b412187830ec205141ba835702d5090e06380890052022c6b58155028a48620ddc019005204b40478089011606ec2f691e502da105412184ff0fbd090e0648089005606f464e80dd007234c42b48575043235b20ddcd410eb505b60638029065205147bc416b9aea05446a340af8a5a18da03fc061011e022403f808d01163cdc7438d011eb238247ab8f05039a037401c810b082a0e6c80640958f9e08fc42d4093812615c42b78f3881273e7c2ba8f3c808f15d464140118022011c049809504521ba204ac54125c202bc0b580950dd2086c121416b8a82570c06580c9018e023404593db06c64a2432582d927c902be2a080af25c20c42057c5410192031c1b692e1012b032405e82df0dd2078411387370fe61f444474093808e0044ae180c9011202340158219012a06ec0b5816d0e12024c2288227015e1e6437c871b04ce1e241e9878a8e37304c2ba8c0a8df330dc2ba8c18815f1c2404687d30fd621cc3cb823f069e30d2049c1bb02da1c240088047012a570c06580c90c3202bc049930c82db0044023816b012a023404586f902da0d2c325864f27011be600880bd019206ec023816b107202540158219018e0224014801901160dd42288227025a071c37c87eb0ef62f7c0de8ba48df30224046808b0f321c6c2ba8c3718261be45d8471b811202340458c1918162e9c37cc26717be1d62228c011008e0254064802b04321dd443d8c1d0aea313a0b5c011008e06ec04a808d0116037c188872702d60d220ddc011008e0254ae180cb0192031c044808d01164c1497082cf0c9e191c309834906da1a7405787550fd50256044808d0116025498292e1045a193c323834908a10256114822d055e02542b0864f0c8e06ec228c6830192031c1b6802b04321fcc3ec887b069e559a0ddc0c9018e0234045834b069a0dd43ba837d0fe50256046808b03761c9c16c8311069a0d24a08888f10f64bbc44440478022570c06480c7011a022c023834d012a1d2422886f906c64a2432590eb1106223c8e9887a8df31d2441c80c9018e0dd438d80c9005608643e193532ae917b666d8d6488a3004402380950e9220e4064802b043208c40f384511e421f0a228c0110276011c04a874908a217b419680c900560864ae180c7011e01fc014808d01163a340a28b9b0eae1e5c3c986f9188631146188be718362f2423d828f03a6065486b46f9aae60044ae18551011e01fc046808b0562099415a86f917ca30e45e385a9032a11ec9c14793811e022403f808d01162e345cc8b97170a2e3c5c58b8303a611ec0ca91e08eaf02243c987570f332e5c2ba8b8a8f27310c2ba8c1a8eaf55cc06580c9011e01fc046808b0df215bc2ba8c19184a2f8c5e28c2f04ca0a1c23d81950c26186c87d46f9aae6023c046808b18f230dc5f68c2317a20a3c0e98265032a042c3cc915924ce1be4227910f02dd1d2604492df0e1117b6064802b012a0864023883908a20d8c3d282e3269608c2228c095008e0324063808d01160dd4944816b815e192c875887a812b011c00895c301960324063808d0116150404a8243027611440b592890e6e192c3ce93e510920ecc31b87810936205c412416b8e120d8c3f9878b0eea08740b542438192031c046808b23e610dc3379288812b00442a08047069a0324063837906ea19bc2c4858f0bee04ec04a82250eea2224120d0a90f39025600880470192031c1bc83750a8219bc2c485f702760db441c8737012905ae044808d012f386c04b8b8904c62e3a04bc26504ce303a04ac089011a1f0c444879d056a30c45c782671e41011e00895c3011e022403f808d011617b404a80470eae220c3f993db23ce1f643a4834f17d630d45c98c6118822f34120823f0486038423d839b032a042c8cb86cf22121134887809702d505b63f980c9011a00ac045887b04320f4c0b64771a6a615821e9c749069e15d460f4047802202542f680c900560f4c39b82190fd64f6c3e287490aea011c60f43d380221dc439b92cf1d1a4374ae180cb01920f4a3b8c011012a570c06580c90e6e186405786310ea902be06480112b86032c30c802b043202bcae647558192032c30c887710fe21cc2eb835718d5024e00895c3012602bc4394749811a022c61b95cb17d902be2ba80ae8e6f1504336858f27961ba21e9c6130a4e18da04ac3d3012a1c6e38d8774812b025439b91e72b86023c046808b0e920d543aa82e90cc654ec3b8822b043e480c3418ee70f7a19b411f87b30f76) (q (ReplayFast.packedGroup 6 0x32a492b8b96978703e45c5806908ea0fac26d84d7193232d40d18fd51d3253941f48c9b055632946548197194203bc8f04b9f973e2efe65c81b5172d2e7e07c8b8b08ea2e6c1f383e50aea136c26b8ca1193232d415581a309323a625cdd1270e622e2c23a8b8f172f32945c9c22d194d2e3e0778623094d2e360da8cb69717103c2058403170232cc3658caa8577098c15d4b898ade32ac12284071fd616ae9c785aa970b1bb465645e586761a2406282a504e6497416f85b30c0e186c2f28cb8970702149304ac199463f1464d4a31946229a60778297081e4132522c011196d290e30f8571051228e40428083001a328c64d85ad235a0cfc15282610de2096c38585b30bcd28e6144806521ae1b4487d81c903a61cec1308ca30bce3f0483b85b306764eda3e3c5710f221f1a51ac48f00de187c2b882892046328c37786f10e16179c2d990c294632e04515c22b194d24fe88f8c9890df32c42b482890f221b2423a847908ee32b465c8cb510fe32740a88c99036221ba3c8c003001a1e4243fc569034e12540378585194232dc144801110fe337406c8cb101f22e04213895b195e24fc376495b810e11cc3644943862a326249fc0f90a52557c224487f8b0a32841448569054e1814651808503a621fc86b488588e622063768cae90ff14ac6588473218632ba437c1451d46045c6d84705828a32620dac56f081a18840778475036a0f9c8938704836b1884077840d08ea06d4382c731094d06d600980090c420a340778705057609842b7840d08ea44c48998075235a2e04650821f193e098c651907f0b6606d43a2872d094d1c16206862101de11d4437870490ef329414680ef081e4134650887710f708746534877994a103c310847501de327c01e887380ea1aec437c735094d21a60c5911e90cf3f5464d485d8022187430f8cb1194a0a7c3a8485b8aee0e5c24183ec90b32164639840f207d21662018409191d215617491c8909b0b3cadd4847a0c60d3c51c484394f20d3c51a482986ae0d6c503481f86ae418a40dc93f06ae0d3c4a148198c2208da406ced517f605546f74801a93a52e23fcc15502b6057469d47f78fee099c1318cc28fef32fc1328dfe8fdb2974469812b133d1fae3f58895025222423f5c125024e24ca3efd0b91b791f6e3ed8dcd08ce32c23edc46908c632ba3ebc0e91e5e1f3a3eac3971fd51f4e9498b648fa3146c8fd47cf88c6256a3e3c2970d911f1614990248f7b19b42f795368f770d240d583428f6723d409488b08487148c12147a5882a1d223cfc129024e22e23ccc0fd29f91e5e515834f14bd1e2e518834f14d1090e2908f6d0c6e18bc2f785210d0e1a0411086550c961e2c0a485f30ba614443bd91a70a3e06b468687970d1a2b4c50f88e315820d3c0b382431d551e5e5278a43255629123cac05300f91e2e31785ef029218dc290878a8f27103c2018c768f17536434347898832413a3c1c83d079d1dee74685f126e6149c317476182564b223adc53f2435024e2a085f70cde024c2c4475985b208da393c099047e3a0238dc1bd23d10ffe11f83fe8b6f02240468ce687ff023c044808d011602646858cd1089a059c3ea416d99c235aa008c3ff02da0042281c3dd087d0ffe83a80108713174c1b9c6570d1d0c4e2988636848312fc9cb423d8192031c1bb80de84770e143e3416d89ea13ec414416b859e083a03fc427084236f2010c26704ca361a008c011019600b401083f728c60f72010c01102d6008403f879d02da08ec11e802d0032024c9f6423d904a02347d688830fb208fc430844d01261f643f980c9018e023c046888f06e60d547c9423b805a0b6431a84b1217d05b6010816b0bee20940468fad1106223c42893e310c101fe0108825011a05ac7d688830022356c049816d111e1fcc016801910c2113403f93ed0fb101fe1aa807e82db008409dc2cf0c61024e065802d0bee18bc25883f680ff174c03f910110dd01fe1068726804305ac01087570ba61804447807f0cc64c5c06f402182d600440638029110621440a280210f022184049834d27b6497c09d40938f02024c0b687d902ce472a0b6c363266e223a09dc08f01161f641c481671d35024e04593db0fb20e2474b402191062224010888f0bae024a010c7f30cd22224010802d0032022c3378861098204ec34e858502da0d3c9ef87d882db22243f980c9017a023c046808b02da1e7416f82b51c3a3dfc7498fb51e820c4c2db91b082db4f6c3ec82e90e361f0c106943910dd04ee3f980c9018e0d341b688390f8609041be9587055e04ec437416b8022032cad54093911e01fe99587f2802308ec0b588390192031c0158219012a0db400887d90f8a1f4c19387750fb60d5cab3401182d6025411d801100e201fc3f980930fd5025641c850280ff08ec064802b043205ac41c91e7002201c4063837906da08f4049834f012a01fc2ba816d1c7102560b5801100e20824aea40938192031c41c836d00560864065808f011a022c1938775046647f410082430d060ffc28f861919d2024c7ae8505012a1e5211ec0c9018e05ac41c837906da08ec0158219002201c443d8327069e08cc11e82010f2e08fc43983ff0d0508ee0b5823b0eab0c9c283423d811202343aa423b8ad205ac41c8011011202343ec823b0b1a4e4c11e83110f3a) (ReplayFast.packedGroup 6 0x72c157822f18422e042508c9d01d60a2465b80c11956012c2038cad00fa007c8458569235a1bac37891330d621d0c38081f50b520af417b867306f20caa610ccb701ce328461080e5193a068c6198c98984330fc0738ca1031630846568575082a54fc60fc295183e32a2610c0e7194231846108cb9183e32a418a8c99278e00c42ee4c618862309a3e3c2970f8d31460f1825e987f304465a8481195a11f46578c3f184d31160738ca1090232d40d881b3186f302c64c4c118362069c6084c25aa8232ba073c18b184a327425081a30342069c0d28b810c7a326c65a8ca91842020c65c8ca70442087465b8ca5193e039c145803d188a0e76213839c984b30dc0c581511842309c0728c991972329c0d781a9036208741108ca9193632d465b8c9f194a0a2c041803d184a31166588c45195a1054240916e988b16142188f64984b0184213847724ad2f7e07580e70ae732742508b808ad70a34612446f9ace32b21cec47722dd0c3e6598c271702062c06a80d3094232740a98c99194e06a4112822d0456326c6508cb7194a327c0418065052a072c1bd80eb17be435caa4915d0dc21bf42b485730ad60c3c65187231296186c311859505f6184c681864503ea16cc657839d009611bc2294c3d83463274653815d170206a464d8083036232d40c58485196e0894116822b1942329464f85712755309e659863d02ba068c64e4c21984e308465b4c27890a310c65a81b10c7930866108ca1184e32640a88c9d186706946054c27852e062c0d18c9d01ca30f43e34c2180c201c40c58c331842307c64c8ca90352068c64d8c9d010603943a38ca70dfa309a621c48308f211fc6568cb1195e30fe21886ec987b100420a8421084e32b46558d35196130ee27083ea986730cc0d28c39993a054461bc35d170130ce1ae8b811866020c64d81a1186b054464e4c33970232a414c818b02a2329c64e8221043a069c6528cb7193e32d4073861f007a12143458f8722de1cec20a8421084e17ac6568cab196215a48464c31994a30ae1108ca6984f0884652837b184b187c15e4c1f834a307a610c0d5018203345c082930532328c6548d05183f06bc608cbfb193928d66598d6719551276037801101b2408c14282a9053e328c6508ca503a630448d686f10e1612742da8a35195d306e23884891962109c07484a6983303a48b74c178b0a304e24b83dc973703fc7d34b8988e60e6422946ff99560e5c5c444a1801e0d761128ca6801f32dc07c8ca11736003c65986cb094232b421a8c13216e44e4651801f006e327c12281d306b912860078cb30a5232d43658cab1736328465b801101f201a42ba8407072e12041f3871d224e440c39886ef19460a9c2508c9903463e9ca788493196232bc5c98ca501de188c3e744a1994232dc2ba800f19661b2c6558407072e14a465a848107ce1c7488186ef19462e6c18a8ca7195208ac11681a5193e1284652400f994232dc5cd800f1962004407c80690dfe24fe06982ad19520c5449f46ff891a3064a78400f982e2e6c6508cb7002203e4034800f195a125c6098ca30dfe036460ccfa7034a553a37fcb9b194232dc1508ca501de188c51581d3051e32ac64f82450096098c15d86ff03e50d7682f85690dde1bac3588ca703e608b41ae4b9b9736305e3658cb300a632dc07c807d087210bc658800f19592e6e65b8ca1197232ac60c8b9b196610745158c16973732e460c8cab196e32845cd8c17083214cc6584b9b996e03e40289139215610d46588b9b1959306665b861f172d305e64f824523793056200842107f20e7c6554c13892e03e4034808d1a0a0a9c6548fa712851286153808d01f201a4ab48cb109420362608c0110aea15c465691cf1971303e1518ca3010a0a7465282ab1972018c14280d701a603bc23c86210da61c2c2f586890d16147c65a4a318c4203bc14282a9054a32846518a31193e1bbc85e82ba981b02140e991e098170c546544bd18c4245ca433c0850b0a32b40338cb701b6031406080c3017a219c5c080fd01f22f8c6588c9d194a11d4311828704c62f4487d4867839a079c2c28cad196e15a406d80c5007a105403a8d310d661ad4657913510ce1ac465282631fee07cc2d993cd0489219e0818cb110ce11d423c8cad0b0a32e2433c0ff193a036c060808510ce0a4c65c857d0b062fdc5fdc15119312fde0a281172961219e03081510e8e32640c6886697e70e0c8d34bf182a21c125f7c4e10e092fb638a9073076a32b42b483eb082a32da5f5c47721292fa60d991ae97cf329c10e8c9e97cb28ac64f4be380d203ec06c4bdf83220a2c3a340ad815a02dc23a847308ee11e46568caf196a32e4047954129ca21fc6524bd985120a3c652918d19452f5605680b7064203fc23a847308ee11e46528cad195e32d465c887f2a812f460c5818f031a32647e48c9a979f103465b44a183960a2423a80ef0932124c65a8caf010e128464e8193178e4782250c08708ea019c5c58bcf224e1b340ce81991932128464d4bcf87362f261f38bc78aea32da5e1c19d0332219c64c4bbf81f20c845c08b8b007a2e7e07480748b5716ac1f34b9b801e32cc3658cab072e32e40da861d194a08a45c4400f802203e45c5806908ea019c5cf800f00260e6c6578bbf1736124c5e1857519420aac06c818b034a)))) (q (q (ReplayFast.packedGroup 6 0x141465747c78f8e32da395ca43196d127624e8cb68e2f32bc2b495408dbb2e2c8268b8088af008c014800f01b603a406c848d19610f9ea2483ec851f15c465b4119801e447a05ac57f0b0e194a055c02f050a02ac1f38cb9043202d464c811702320a3a05ac029050a008c00780b507ce32e401780ab0432180c06c8cb70ad2115c65680b90dba2e0420a814102a20fac6538c9d0e3e087435d8bbf193d1b7625082252a96327236bccb1064203f428acc9d02a22e0222bc0ab08ae0f9c65c44578062305a1f3c3e701551156011802901fa469205ac0ab016a32e41f3c28d18610b5665a82919fbe32ba05ac0ab050a00bc10c80b5092e32b42498caf0736126465a848d196202ac05c81070062006c01180290ad232dc20683e70e2e1b54148832d05e23f7c147811d19350a4605a860b050a00bc007825f19460a441bb8ca8816b02ac1428023005200bc00780d9016a097c6518287194a0b544338be685ab0b6c30940b580520a1401180ab0062006c01782f1016a0864147c57d299902d601880290046006c178832d01560a14083802f001e046408e8c9908c2326c65782190ad216146568345188e46bc65a40ab850a00c400d8023005200bc0078ca1052e0a54144828f197232a46528ca3016a45f45f18c9d17021454178833f08aa096492e82d5193e1854309803d0d2a02ac08c8bfa815715a405586531b6232b465b8d310b8232ba22acca1052a32a405a8297197211545f48cb488ab32841478ca3052e32e42e28caf0b660a546548515067e326c1968289194a003c0148285016a2f8c5c0802322fa32745ec8cb10172041c2828fdf0dba1cac22b8455073642e46568d6702ba32ca28acca1051232940078029050a02d414a8ca9004603641478ca3005e41dc168836c816b328414a8ca9050a003c05a8377052e32e42498caf092e32b41cd8499196a008c5ec8cb1051e328c14a8ca90172041c196833f19363f7c36b9127179e2f2205ac2971972124c6578499196a0a3c6518295195202e405a8285020e00bc344860704be0cb419f8c9b0a0a3f7c36e873d0a292f6614b8cb9001e12345ec4beb8d2a170c3294a358d36191c2e446fd83262faa371c571052e46b4378873518350096017800f0e0a15a4012821519410096371802b004a003c37e8085010e328c657829b091e22065f180d917021d0e07f8c348dfb0a5c23c80e90392435a371c02b004a06740c7819b196a3274654849522f91b3e23c82990d9915ce14484a1193a03ac24b818f00ca10d4139856907f20f640a48395073e32bc65a8cab233e42e43869287196d09ce14480eb039646b437591030dc609cc65a84771f0e021c4404273892e1bb495883f7195e32ac1ca952b196d091615091428317328c042826321f5003e1228b81001e1004367818b19590916007824519621b3c65680d5084a106c51a400f848a32c40078477196a09cc6088b8084e70914658800f08e632bc3678cad04e632cc187c4350dd909ce1228cb1001e11dc65a81b11932069c073c1531939003e1228cb101d209cc0078c9d0ae62e041878ca9035e039c64c418b81aa030460f40e78dfa091465880e90d9e32b40738ca1031603040a9954b196610d489c822d193e48fc652430f8ae62e043678cad01aa03043a18c99061e10d460fc3f7100b007c03e430f861e32ca387c15319651bf60738ca10106326c0d481ab186d15ce0078c9d0ae6020c64d81a917f515ce1228cb101d209cc0738ca10316307c364400f848a32c4074827301ce32840c5800f034206945c08c9b1952020c14a86c881d303a4076857284e715a43678cad0dfa2e04402842f196e32ac38786cf195a55041228cb101ce3284032818b01a632bc3ed839909461cc4397872d0e221c8c3a3952b08a60a3c1448c9f0b66328c65281d704e60962402c6cf195a03541fe46fd8ad21b3c656818b01aa308440283f907b20e7c6578cab010e1bf2610c0e7183e3282402c569184e1b3c656818b085a32ac01f916f0e1f021c61246fd807e45ba367c0e719421bf464c81af19520a541228cb10346327407688051702103c23a86a70aee32e41228cb10dfa32640d18c9d01da11d40d48c9b0106062c0738ca100ca06bc6548295036232d44028b81081e2fac30d86cf0e1e035406985690c2e1a2428a8505195e45bc0b4803f1955201637e8c99100a550a5c9c4031c3d20161228cb108ea1bf464c81a91936020c0c580e7194201940d18c9d01da06bc65482950d9e1c3c3669127036232d406a80d308022fac30d88051966135c96383eb23421a242b4861719710c3e1878c3d19711bf60738ca10dfa138465a81b318152016200843b196e47b465546fd848a32c437e8c9d01da11d40738ca100ca062c3a18ca90356326c041880517261b348938bcf07d52e4e0738ca10512329437e8c9d057b054415e480581ce2f1c650474381ce553237ec0e718663282122c245194a308415ecb931701091665b8c211702128464e80e71942062c14480eb048a10042198cad0aea3114a9f4245aaaa30845c084a1193a03ac0738ca1051232dc032818b0182186c5158c9f0e86072c21c807d048a159c00f8805057a1c0437e91330e8e46b46228569211632b215ecc9d01d6039c6508289057a06f446d47438c3630845c08439196e09140738ca1193e) (ReplayFast.packedGroup 6 0x3264055811f193a063c16a411f82de32b42f28ca1171600a4011810719720af465a94e5194a12845c08bc72475041e22a82bd196a008c0838c9b0b2632948dd8cb102de32b42f28ca10aee0e0c22b8119193202ac08f818f193a128436e459382de32b42f28ca10aee0af465a84550706115c08c8c990156008c014811f031e32742508cdd170229a4658445588ae1794650816f195a046464c8455197215dc18a8ca9053e0a946528ca314621bbc65886f10e3e46a442d8caf211232aa22ac5e508a9115e15e8cb508ae03a45ef83831962329406b8c1a88af05bc65681191932136c65982bd196a115c0c785291939115e2f28ca102de32b42e38ca908ae0a7c15282ad194a328c65c808503a64fba22bc5eb08ae164c65c45eb8bca32842e38ca902de32b45e385e51942041c64d81191932018c055802f1706435c65181cb067e3f047e28c9f228a09841bc90fd1949171e08c8c990bca55322c9c16f195a179465085770ba60af465a8031004600a40078085010e20bc6518caf0922118406c94610b8e164a2f2c119193230e42508b8102320af465a85198a5218f21c1c0230052003c06d80e901b2122c65842bd857a328408c8c99033a05bc65684e1015630ac6528ca717be089410e83831702327c01e80750d76305c8b7871f0ad233aa1c1c225196e10545c042bd87060af464e43e78232326414f8c0a87070f9c65280ff0232326400783151952329c1c181c688af00c4042808719460a4465742bd87ce329408c82bd19310fb62e28f6e87cf2f7c08c8c99033a05bc65684e101560b565e3811e8523124ca89411f9b3254f41f6410782de32b408c8c9900c602ac0418195023e328422b8ca5020e2f7c2b48291196a138424086d30e3e0f9a148c2d51972146465486990052115c65285e50046003c5ef829128c2036228cc11f0a2f328408c894288af0b5465c81191932008c014800f0542115c440829185aa32e408c8c99032a020c0b78cad00c602ac2388493093212343698caf196a32c438f8290820f0b5465c811919320654041816f195a018c0558ca517be1b0c369871f020e124c24c848d195e32d46588291873613845e783e4820f32945ef811919320654055808300c61b0c369873d023e328418a8ca90bca0b5465c81650062006c0118029001e2fa465a81070bd605bc6568119193213840ca86890a2d041e0b78cad0232326400782d5197232942f2811f19420c546548be9196a1384014802301b22f7c0ca80ab0106018c36186d30e7a457436a810700620a4434485190a0a544c6574291801e528c1bb85c5065a0a42361c1191932047c65083151952179416a8cb902ca05bc65680310036008c014800f08e2120423d80d9196a32bc34c86c30b8a17ae1bb82f12511179616a8cb9023e115649f8ca085ab047c6508119193206540b78cad015615dc24182d5062a2f5465442d582de32b408f8ca10aee046464c8107004600a400782d501b603a45ef80d91962329418a848b090e32a46538cb5195e0e0c8d58c4685ab05bc6568483023e32842bb811919320654041806301561b4436991030e3e37240098be0823f00bc08f82d517be329418bc29d04310b5608f82d5023232640ca808302de32b405584551972329c1128cb7170215bc18b4455823e00bca5042d582de32b40178483294232e2139c69928c1047e65b816502de32b408c8c99004600a4007811f055609cc23884750dae0362139c11902de059408f82ab08ae15a408c8c99032a020c0b78cad0156329c11283171701047ea6a93930b12193408f416f8232326403180ab0f8e15a413984551942161465c8cb70bca326c04181950e561b44381873b02de32a46158ca50c3e15ac1ab85ea82df046464c806304e61f1c22a8ca10bca326c0ca80ab01061cac368873b22ba1b5465b85851972085c2c38569020e008c014800f10ba1b24196816f0bd6179c43385b321861a2428f82d48e571f1c22a8ca1042e008c014800f01b603a406c848919611b261bb86890d3617ac24a870b01b2036c36945e58236047405a44558232326409e80310052046464c8315195202ac3e3856904e611545c08bd5001e329c3958ca507060db43a88cb101d20dd40318b8319463f1464d808321ae1b2436881cb08021cec64f85e507ed1cae22a8b8104e61f1c2b480ab00622f7c395849707ee10043c886c88e572f7c139811919320c54654872b19712f5614f82a5194a328c5ef8b8288ab046464c8bd506ba003c3e38273023232642508c9d031e303422a8cb101d215a4653822d0456329464f8cb7247e290c0418cb9193616042bd90da981b15a414f8217054a32946508ca317be30325eacca9062a0d761ae8ca084e72f545c084a1193a1f1c2b481191932006c60881532a9601f4659822d044a08ac07e8c43194a328464f8cb104e632e25eac471023232640118029005e003c31e81511886327465c905d19420c5465482ad17aa036260fcca92046328a60dc1191932008c014800f18351f1e01887c707b9306e78b81031952460caa64c1781560ed4651808522dd1f1e08c8c99006200bc06b8471092a122424b8219196a32c465c8ca1033a03a41fd8c99080230443e38b8081cf1284073449d893a32e2608c4a1086a1c3c64e4bd9884e32da5e4cc2b1941219e24a848f196a)) (q (ReplayFast.packedGroup 6 0x2e0c10a8c1e850b039c65681b5048b15a47b2421580e6145a0c8cca9033e064465a852b193906d60738cad001a091208fc0e7195a5504039800f001a2e0405581b525a2047a0dac0e7170902de0068b81023218f408c8c99001a2e0405b8cb508ee32c40a88533193902de6218cb90232326405b80e7195a00945ef800d256232ac0da8cb10862145443f9150836b00345c080b701ce32b40128073194211cc20d8caf08fe5502073c0ab001e06d405b814501cd04f6055800f027a1c120dac00d170200945ef807319420a245e3835d196d04fe055800f027e1c12073c02500e63284144800d17022f7c64c81b50ad232dc1ae8481196a1454073852b196106d664c80e7196200940398ca1001a2e0465b8575105e434465a852b0a29039e012807319420a240068b8117be103c23a8bc70d4d01ce01282af001a2e040da82ab197201cc65880e703bb21dc65640e781ce06d41558cb9004a01cc65882a919520a8c651828517be00345c08cb7084e085410b8c9f07b20772073c1b5055632e401280731962188423c82a3194602141548ca9050a03240368bdf001a2e04055800f0802085464f81d5171a32b465b80e7196a171c2b481451932066c60740e7801a2e0403080ab033e0e743a380370e5a039a10ac08500c200f413181cd00ea1acc35c91350e063fdc8ac82bb05720d4c2ec874680e706d41518ca3055632e40128bdf001a2e0465b861f10f6327c03982bb0b6616d43808caf226253446438caa83bb0754012800d170206d41518ca3055632e414280d7019201b40558caf0b6a0d646438cab00be00d41cf83a5195a174420a856f042e2b320dac06d001e06d46589115195e08540ee8cac842b06d4658806d001e122410a41dd836a32c4036800f03ba32d42458215948a03620eec1b5196201b465b8025001a2e04007801101b2123465c856f051a2f0c86941b580da0094157800f196e004406c82150bd632b40da81dd043108560068b81196e00945ef80ab001e0e0c6568585092a123c65c8cb5195e08540a2830f0bc90e0e2b48471001a2e042138025036a32e42498caf22ee449c3988b8e85770a1c15d430f833a3262012c0251949041e2078b9e804b009465b40e997e23272012cbc9004a004400785710aea32e465682a1237100960068b81004a01ac036806f19320e0c6508cad082a0c546548ca7044e327c0e5803d00ea1acc38a910d0ad646b465c80b917e630ec65a4025820e32e4008800f004a328418783e701b1009622a8107197200440068b810156003c8c18025195a086c64f84a1028a0e0a012c471053a0044055800f0ea20fd465880e9006e009485940e9801a2e0414e8011001e1d4465884270c3a03a4439445588aa2f22250c00d1702105401e84710156003c6988075195e1acc2488715196a2fbc1f54455820e32e40068b81001e0a5c187918919461154377910d0d661284656848306b912860068b81182a00345c08075007e0464655863d073e10b41fc430f852e00440068b81001e035c238830f06ba32b43a88495091e32c465a8caf0c3a109c4ad86e30332067c0e98c9b1952328c19f91450396327a1aec4150d4d0c3e0068454820f00440068b81001e041c1508cb101b203a42388497092612646568caf196a45dc043871d224e440c698803d193e086c65091950dde0c3c6548ca30c0e451419f833b24b90c3e0068b810156003c8ca8ca917e20dd41c38c9c81cf00d4058c39f074e32ac65784190f9d00365cb8a2b196e039c65c801100d2003465880fd001e02c424480d9193e0d7465b861f050a2f7c2508c9d0ae2072c8d685ad2266098c3808ca312960a9465440e7996e0044034800d196203f400780b10912036405582ab055a328465483150e0902c60068cb101fa32dc00884a1193a01a40078cad0162039c65c848d01b20aac15382ad1942328c65486ef22661c048ea8be481cf32b40068cb1196e187c51584390dfd02c607e8cb7002201a400785750ade328465c82ab228500361ae80ab001e1c141448bdf196e128464e818f001a32b423a840d256d00362508c9d031e0a240328cb70c462f7c00680e7196610d444286d10e06252c6548ca7148608ac65c8573193d00361448cb7010e02c40068caf074e123c1878cb308462e3c398913323a246b2187c087061e32ba364c49305422f8a361c475080647aa0eeccb9092632bc24c8cb5179e0e6c043806701d211c4055800f03ba328c1438bc30d9a449c5f783e48bd732943118bdf092e123c65c8caf043207540ee8c9f214a328a2f2c42700c2021c146847117a245bc85c8037073e42ca2e3cc2b092a32941ee839f195600fc1d38caf0b8e32cc21287d70c4632da2e3d2b117b232acaa0803f195e32dc6158ca50c461f5a2c9c0ab001e136c382456ba21a1c546e480131fd511fe24d8bdf10dd115e2a1856488ab2e0408c838381ca32740748cb10a6618f21acc00f00da54a465186b90e061acc3a28061002203648c182ab0552329465c8ca917be187c23f8d8b0ad60d643e242bd833621a464c4245970210c40b7c0ab001e047e0a2863c820f040c12240ab823232640b78cad0156120423a8cb5196214ac64e85270e1d02ae08c8c99004600a400782bd196a11540838cb90932036436b8455057a32d41c184570bca32840b78cad0232) (q (ReplayFast.packedGroup 6 0x2b7a369c2d707251b4627a87fe8d7310842ab87488d67049409488c88d4f4aa42e3858c8c1719bc28d860b0d3518f61c6838b29ca1a722ffcc7108ca31ba2f5c7871c8917a604887f71bfa09a470a45e78122099440e45e59d120fda2ecc01d005e04ba2e3c2a91f0116be0618fa28b5b26ac2c9c9a3077e26922b9c05d1a2915ae3d98127024a272228cc0f3014d145ea4f867a8a2b03e468244a18cde1a7a24ecc8b0d3d11068488471088111fe1a7835b149d11c6243845a88df11f48304455a36652ec1a143f5864e04da1f4c10f034205ca1f3c2ef0bb90ebe092815e874b3a241fd439d8b4a19f21c1c68305fe194a1aec5cf06b3124c0b4435395f249b457f4007800e4a6c1a985a50b3e2d8a1a9d29b16da154494d9474865f094c1404321875e117a187ce3b00be46da16ac5f10d390af616385fe857753d49d78ea90f924fd2151c2d30c6d0a3e78690f0850b1504a04424b837a0dfa122c2cd046108567ee8f8d065e3a820eed1c912a1074e0e98127025222d20e9c8f9024a27320dac1b511e204944e241b5824e04a44564025804a346467e82631a1d0646493812513f5062e7178da9029a314a0b7d4cb02de35140ad8bca82df05540a78baa827f0b4c1c5413d90b2106c63e411f9c46203208cc2e3269638ea083c31d09b24382074c4f51d79039e276933e8173094c2e740b781ee028a058c1a11f0651c4056c10f02e501ce1569160807b04c48364037809e47da012c0251f0a099c78d402584d20994788400f854218b416f400d81da47c2003d123226e4a4456d4003823232640068b81186a000c01280ff194a0a1c651828d19720a2465080b9023232640068b81000e32b400786b317da164c2708cb30a5232d2007c02501fe32940038cad00060a246508bbf17cd001e001828719460a3465c828920e63282001c025017e000c00380ad0641001e08c8c99001a1452001c0071942000c08c8c99004a036c061800d170201840078151194e327410e8385064203fc64f947b06da329401b803d196a02ac195807326e632b465b8bbf09c2188c3598bed031502ae175830a80e700f40018007194200dc0128119193200345c08151193a03fc6528ca7070a51ec10e8c9f0642036c030832b26e632dc8398623031500f608c8c99001a2e040a88519193900de0068b810232326465380250186003c0a88c9d070a0db407f8321032a067464d8cb5067a469c01b81dd197100de0128321023232640ce8cb5032a326c0068b810b8e33b405a40078232326400386b3194e000c01280db001a2e040308151027a32743a38385006d001e0038c9f001a2e0401e811919320094062863d02a232741908191020e11bc65540078232326401280bf001a2e040558151193a0c8405b86b3032232ac00386f12266440c38f8073010a021c65195ad195d01ce0068b81004a046464c8151193a0c840c88cab0c7a036c03086cd1f0e04fc65a92b1195a103c7ce8106800f009408c8c99001a2e040a88c9d064202dc35981911956017c003872d01fe3294001863d01b646b42b4813d028201cc65b8cad1486188c058842d20be32e2003c00d170206446558025017e02f405581c9000e00d4083839f195902de001800d1702046464c8ca702a232741c2802501b6018401b813d0e8d00de04280831581000e08c8c99004a00345c080030e863292001c119193232a4aa68119193232a40cd800d1702018401280db00061d1c35980e7195602dc01b803d193e075401280c3017e02f40068b81015608642b480351bf20e7c6578cad21a632da05bc119193232a40cd800d1702018401280db00061d1c35980ab001e2fc464e80b70641000e65481191932000c64f831510f63282073c025001a2e04055800f03220c840744003855e00340f38231004a039c64e8321001a2e040428ca30006046464c80db076a15a40aa8cb70c46109c03a86b90e7241d42d740e7801a2e0408c8bfa816f00345c0802501b62f6403a4073804a036c16a402581ce32b40128073092a2f0c65a407381ce32b401281191932066c65480b7001e065464d808b00de067465a83e90939009608f8cb1016e039c656802500e63284144800d17022f7c0b78cab007e106c8b78791010e1c5a0b7c1b51946023405b80e7195a01bc012807319420a240068b8117be0184007839f02de1b340438caf091e03641538cb903a615a43c884010dd9074e0398ca1051e20ba0b7c0e7195a05bc1fb816f023e32c405b80e7195a00940398ca117be125c2478cb9195e188404383fb0ad2085451c8ca8836b047c65880b701ce32b4012807319420a240068b8117be0184007808503a62e0c8e286cd0ad2459c39d9131032232ac1cf816f07b2417c1fc8caf1972035c2da862121f2092c2f4837906aa4474654416f801a2e0408f8cb12262064465580e7195a10b40b74191807e106c5cf411f816e039c656806f004a01cc6508289001a2e045ef8061001e122408f8cb7002203641538ca3010a06443668b83226215a4643908d1955064608f80e7195a01bc244800f196e004406c82ad057a32a208fc1b501ce32b4122811f195e32e40738cad0912003c03781b5050a06448118ca30b6a01cc65080b7004a0a2437786f10e16179c30d84b8850b039c6568489016e01bc012807319420a245ef800f050a) (ReplayFast.packedGroup 6 0x1e3c427883507661f9e27790ca8f7f01bc036806b1c225444728478f8f9631d463c87bf00d202fc9b786471d1a1fa4067806d064e4b8416f823103ce20c43fa80bf019e0b7c2b4883b0f1e1f9a3fac4ef0fe920c679087ae8feb01a4037844500461fa419394c900d61fd45eb47bf8fd2221c418832710964ab43df4c79904e31d63e587e926620c9c3d393531e491f2e32c8c790f9631d263cc8270cb22ff483c87fe98eb3bd44184c6f869e4cbc80d4c2980da01a464a8c2890cb166c4324b8b8b42165443c478fa4b61e3a41fc5a1241e20fa413c06f00d251ca3f3c0d1019e01bc03586890bb6185c3f345538aa6132a3fac06f00d214c422347f1aa3a38c23f4c023002e1fa409790588fdf13ec27a88268fd3033405f81c68fcf38947df84db1f9d084e06880cf00de01b433682128fcb1684ad247e180de01b47b947dd869a1366036806b2b1d135e26c87dd09ae1fbc03484b11715136626b87ef0fca13a43ee806f00d212c43f0844289af135c3fa87dd09b24dc43f844d998161fa426b87f50cde1364a7d87e489b301bc03685a123e61f9a26bc4d718de136475e87f08fc30ecc86587e089b3186c34487dd01a2033c037806d28c613fc3f486170bb641547ba857520d5135e637861b0d121f7406880cf00de01ac3f28c790fe2518c63a87e90c2e135c26c8e5698f31f9427687e098eb31bc3ee946324521fa2637c7e50fde31bc3ee84b100d213fc5c54c6f8fe254bc3f046dd86c64f6c36e4c6785b2001a630d4e30c791e4e3c98c912a1e4142622c6b12065310e56291c912a530fe2e485cf054e558a4ecc2a513b11e4e93b8793190130f66a19121259d30ee34086470ac52fc62ea8bf10c4916d681990270b6a3e5a61cc4650e9d30de76c8e3502a2316261acc3502fe05f46be4c35800605ec6774c338c3a188c7e74c31a5aa09ea615ca3d0b4628725b4cb6916d64ccc5bd408b81164bb22d6c5ad138e0ee44dd400582fa0012613c0990005098e1318cf2984b1a6c1bb4c21873e10bc06283f68f13101c3c44c1fa086414c2019064983711a40228403072e1b0cad783c4982f194c241c49107590fae24183ea982b11cc23284a322aa027a240c3f1272511f62408e4d08fa394a240c48108f639723c3ca83069e28f22f5c7870bd633242348e5898231a7428f44a788f218842534c0f9e023bc42bb8ebe8e3f2e3438f4565a53e53242b24c0d89da4c62605c6590f95301605c84931cb5153625b863284a3153412885ca87a70f4c625403b80ea254401d800297f7094c13f4bf3811a4ad2578c08322ad0cf60d5833d202d2b8e5478ae3077a2bc25c1c0dd209922ee45d8b8311892fc623185b897df0d8c1a14bed80d2013cac14be9828222aa5f3c9df09da27425f2c98113064bbc4bd424981c209225f1cf3b169d0086010800297c3419c30f8fca97bf2de45bf859516e12f664bd89810b2a25e2375c69d29ca1a7a366c085050e1b32358c6eb0d6127264e4918b2a4d2f5626b84d91c712f46325864f0b152f3e06280d5038d2f2e28890869793059c5224bc7835a05d2370c357143d07ce35286e103e52f0e0b39146977f081416785670c6e252c1414bad82a60dfa24ec1a509392e7e5d681551a8d2e5e0a98ba091fb444413e479f8f3e23f409289d097270cac6af4b8d8c0a1b625c5c06f088e1f7245dcb8311752e16003900297070d3c1ad88d49703100403a4ac1922a168c4934a69ab42049c09289ce8e9b3d7c3a68f96948b0d3c8e54a439b0654346fd4a3994723b1c30f8efe9473188c30e8ec894630ed410c82ab2a45210e0bd94b6905320a44214a2b86aa0cd24ecc64b0ca231424e5c117227d078e327864b0ca2078c96a8f6f0b15046e08d81768faf04043eb428f84120a3a3c9c40d0f2502ce23c80b2927f123c8104197927e0782002c1970009272623d923c8a2b01a428a495b88ea2e4a364c08f0d91003e081800e92a300e482541a9887a1e620bcc1a902f1252e07b8d4c86d30da4a77494380ce3c1a49fd2212895232600d8f329167053c60248858e3a520240cc819046922062198798890f121c25c487f854e171470647d5880e1f5242cc19f0d16333a209c4ad0bf20fcc9b1413d827a2164209840b080a31c209ec13d10fe107c20b8c7a90ff40d42128c6c827b04f481b43a58c8e193c1d2487b89da432a43bce8b0b8e07822efc59715990ace15985df0c4d21ce1a7885c85bb0b74acb486f8cda1ba410e91f290d3112435e844690cf049c6df485d85d2437a42dc1bd296d20364e588b3024e48544ec47f7897a53a23ebc48d00e51f1e2cc85391aed1f1611386308f67049c748479189e219da09ec13d209d1d4638183b506851d161728cd28e873e3c69382651f611bae3758b750bc62dea375c5d70bb62dca358cb7916fe17545be445188a2312a354cedb1c6e054462d453d83960194134804301021bac29e86bf0d621aa48e182e703e11cf604c82708e77180436c473989621402395c4fb16191c7e2e785c9054e185a38ec4fd09ea13ec54c4717ab3218da387c05d07a917a62f487f719810c7e0a0831e875f05041d7470b80ba432409947059d76381c0a88c1c8e070aa410c46ff837a43a2342c3070c961a12378c21b0c611b8e29c921c8c7b18f434f46dd86c618f49e746d788ea129236ac5a30b42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6ca2d8e8d0eea13a419384d3025226a2066c639097603343f78685889a44042e9878f26e5033631c80cd09762a849cc87e88c73033431c8685153918e650c8a15141e284c50d844d077e1a9ca1144bb8f72033425d8a9b15422a742268639153e19bc88085d30d361e3e2889071153118e63e68aa28977033425d86850c722af456a8adb0ceb14ec22684bf077e132c70b90811baa19d48b54639819a12ec34283bf0c722afc5328aba8c73033425d8685077e18e45b4844d0d4f1a9c8804639877e385c31c8ad68d4f18742354685958a2adc25f908102ce236a25dca19142a286c50e82e58b42508a066c2e509761a1435380cd097619ac3c787a721d629023d3c2e50d4e0594522478f85ca12ec342878f077e1fec3c783bf0fd212ea3c7c7e109751a9e17284bb0d0a1f7450646858cd655dc2a4928f035a1a1225dc2e50d4e12ea073cabf01ce2aa2353c6010a9219bc34d869d03664a3c342d0170ca512ee00387c1000e1e3c00387a709761a1231cd21d0c7219e2342c3bf0ffd12ee1df930b15722b4425f86a709950b9634286490e7612ec3e582e48feb505c4d147cb8d0a12ec324864d0fba17242e78607011a1fd440187cb14811fd625d88070fea201c25d87ef15791fd61df87ef0fe9201e3f084ba898700bc26147dd942a1f7450744bb89761e6e63f90910e7512ee00387c1000e12ec3c746498c920eb424191c089771a1400384bb0f4e0efc3cd87ffa46a2b3a3cdd30b09962b44353c4ed15591a163cd86850e76424435346858f361ffc172ca0d019b2a1c54584bf151a2a3c29c8a932586079c06689a305ca19143328a88819b0c9c1868685024203323ffc79b0ffe1ff4507866b100629043e58607285e4f9c2e6834d100e556a401c8031535201e2e685c90472193c7d083f51349200e5e488d88fff1e6c3ff83bf10061fa455e48038ffe0efc3fa879b0fde1ffa3eec3bf0fba286a3ffc79b0fc31f8455b47cb802e19ac194863d18c20b5ca7683928f371e6c33785490c021cec329909127251e6e00387c1000e1e3c00383cf0f360efc75887cb0ff71fd455e47cb8ff60efc3e58167261623723fdca1b02ce237a3fad30b15711a9eabb86010d4e43723dcca9515262a1c54685a10cba1ee433b47ef877e1fa69c592828fc312fca158e8d135613a473f47dda616285a3e5c3bf143a21ec50847c1952a48e454747bf951a2a3c32c93b90f7313b454447af8cde493a3d3ca9d0f372b245638ac3181a2aaa3c7caa524722a7a3bfc3bf26151dbe822903d0ec7141475846d184a64ec405c405781521d9402b84568c572a94a2e8ac88bff1804a8c44d98a364702096c54b28fd02fe2f88ef880df28442768a0e80d7180473e4069867e05d2013c5ff1729005e00b80272a29005e00b84ff00d5009e00b802700d201b627f8f6c80d7005c7b6802680d301a45fe87fb097a1feca74876280d3009c00b84e91ed9008e2d0957c802f005c035907b0ede355c3d74017802e008c035812d017e01a401382cb01461e6c3bf87c1024a000c04c882280d701a401382d900de01b403583230da23bdc184843709b2221c427886d20b205045c583870fba390226cc069004e0c8c368830d00da01bc18484370c5641641c384d8852f0a5c5c146d18046005c097462b8412009c16c86d10c562194368c5970b4221d2315c02705b2082443540698f1e1b44315895f00d201ac0118017026614c43f78bd68c5718ac3c7895f24551e3e36887c105c639a441a46d1804e01b40348323046918ae9988bfd0da1135e0a88c0e84270bac5f74097812e33ec0aa85e881a3079c71d40cf8c261a6a066c4e90999009e3f480cd004e4cc419387a7282e4b6a013c0cd004e13a427f884f106a12f4a74877e819b257c013c62b17fa01bc035806901a20334337920f004e033c223880b0ffe200c27a85a102823992067c02700de01b4068862b019a19bc2c685d309361ee483d883f0c49009e068862b019a19bc9078e8d17fa009c40740cd80de2ff426b80cf019a01ac034821306ea1e3c407888d109e111c1ab81411c7a2f345ea815d1c7e14ac6f847b9a0f6212a3c7c7ef20e91de61048e3a81a303443c7887d0f7e1de475e88788ef303443f483270f72355c3bc47bf90fa135c06780cd00de01ac1ba884506ae2f54870478f9d1a21e43c784f510891e3e5fe880700d201bc223853100d201ac0118017025e2f5a315c0d10c562ff441393310da31b4483a462b97fa1bcc413880681a32ff43158e8d01a21e3c41388128f1f033c066862b1d1a03441ba8bfd09ae01bc036806b104e1ffc1ab81411c1238e42ba8e4081a318ac746878f09ae0344438926d10d503463df862b1d1a033c2b480d10c2e1f2c746806d00d61f843fa88311c2615dc7334831819e03341ba806902aa136c6348ed710a51fd6037806d00d601a464081551c151f2e26b85950efa222a3dfc62b1d1a033c2b480d10c2e01bc036806b00d21f2c3df8e0b02ba2f6c2ba8bc48f97054c0a88c288c571e3c3e58bfd019e02fc0358069101e21b431587f5104e0b7c92c8c488c5701a403787e917fa203c223849b0ad201b4315823104020caa315c2af059e221c5c5862a8feb21b429c806909ae01b43fa932d04611fd6436806900de2ff440784450766079c2ae478f8f9601bc0348c75088a) (ReplayFast.packedGroup 6 0xbac191813681cf1b540ee8a4701ce0dc20eec6d503ba222c9718887837a1df243dc06f019a2b7c50e88e117862afa174c5ef1df101be43d907500de0ba41ad865d09f6041c54c487b910e21ec06688df143d253e9b3895891bf03344718aa711be0d34ac692f51365237e42e8ab490f7221c83a887b019a11fca4388db86fa0abc974487b90f641d2446c88520e9222e1b886d58daa5692443c0cd10f22b7c56d8a1d2ade08e4ac985d30bb6175c568959115ad21e6ad288791d7a1b5243ec61f0d1d21ee06694cf154d21e627d95a28dab033456586d515b9180e301860501b11b86311902888ff1b8423f8a008db7180c36d848f0db11b861a786e090ef3f5495141e58be2079416a4875a6ce2552438c44d0982143e0b3850e83cb0794096486d9ee21a72435c34d094121960de927e90a70afc16680d8909f14144e4484b870e1baa231c84b109e11942318d1c909f3f8c2348d1e804f009c926846308d22e62425cd211fea119c7f2483f850e3cd2384c709101d07760ee8ac9106b13d45554675846619d411748238b0a08c233ac0fb00f9127e17a85e485cb1684818418381aa184a066c0cd03060d8c9ed82e5065220d2172c2e5154a03340c183630cea078454f8a9d110a127a33ac2e50ce915b62ec830a85cb03340c182e506c64f6c16c838f038a070c40386a10a5618d21d7c2d710450b2695f817305e64f42109c1c501b102c61b192a304260bac191957f27b204dc16280b083070ebc2748e8d05922a742b681828ff73a2c28e87fa875f20fc1648a4111b250ac1d789a4908b03d405343af953206f41d7483f859241d45524017802e2fca045c017011520ee00b8c608dbb005c36e46eb802e1baa41ac01729cd1f5e00b87d68c7b005c31e4717802e1c5a418c0172335209e00b953080e7005c0394823802e4672409c0171ce5204600b93ea8583005c160480f802e538a405c01729d9202600b93fe900f005c7534803802e53923ffc0172a590aee00b82ba8ffb005c7a147fb802e4dea3fac017294d1fbe00b91128fd3005ca2942f1802e0bc23f0c01727bd1f2600b87c88fbb005c68247cb802e454a3c7c01720451dee00b917c8d4f005c6bd463b802e379a28bc0171e2d12ee00b90a681b3005c06c43f5802e41f201ac01700690b2625d851705920fd43fa83bf024e19ac34084e909a5177e6dc8dc109c2352228bc77b097750ac16443f58fc20b2625d82c90c56238409384d1097e2afa164c4fb0a2e19ec1df863b0f1e235a0c1c2c915462a7452080cd0bbe23641fa89a511b204940de824b05f64c3c0c143f595460bac0de927f07ea253a164c2e5059250aca0b899085930b2446f8cd5156116fe0a0815e85930b9435385bf05921fd2353d42b05c916fe46d8685019a06f4175927f07ea254a172c0cd09761a9c5598ab115120b942df85a1077e1f72353c0cd097612f497b86a715b618ac9858ad109a21f2cad342e595662ac454482e5155d1a9e97b8abf15b62a543158ad7089a1a9c70b45bf95662ac44d385a10b7d1f763e5923515591f2e175866f0c16179463f47bf802e53dc0f080c722d91ee612f8f6f054a1a723c7c4fb29d11deea0b88a48d0b505c4d5467595462a742efcaa50b4219e432d8a988b7f16fc75686788b7f3504264931289772b243c781dda4d62aaa073ca4b0b422932066c0e721da039c06681dd1516283454384bf09762a442ef8a0d0cd616fc54785f710ee18e65e8858d092a17922efc4bf1d162a3c2dfc2e9198d12ee33585f105aa4dcc0d98fc302590cc600b87d11bce4c920f2c2a503ca1924aad41dd81ce03340ee8a9b153a1dec3428aa083bb039c06681dd05931fbc68b83bf2716132a0eecab7097e0774745879b0a22421c56241dd956e12fc561877b158a14fc0ee8bcb26e50776226936c825b45a4096951e81cf039c5438a8b097e2a345068a9503ba1e6c548853b0f7107763df8a9481cf033425d80e70b7e177c33785f703c20d3419882c915760ba4a8481dc85930b245508aa50a760ba432e86390c890b260f0836506ce3a2c2fb82c9002219d23dcc2e90cba191233ac01705b2379c31a42c9802e07841b283670bee3a2ca1188090c16379c16486348bbf16fc2ef8a9b157e516c43d8aa88bbf16fc05f85df15422a9454f865905d250e431cc4c11531177e2ef8ad70f82174ca84920712ad177e2ef8597159a11343e085d32a124d944aa45dfa8460efc43d8aae8b7f2adc05f8ac50b7e2b0c2fb81e1069a0ba4a848c428b7f113429f921b0ba616fc11f950912a50cc62a4956b21221622073c331156e039c54d43318976033431c87b9066215b63fe8aa51f12065c54f433186620efc2b686751022065a2b6cad7263a4a0a198c4bf0f96177c56b8ad10a7611342df910121020cc42b686448bbf19d42ef47cb877e508c91a8acc8f83113488047b98c7212ec06687b9154a3e2454f8e8b2ad607847d6851108960d3411c85090c860cca3dcc639077e03342f8862f09361e9c225846a8f4f005c2f8862f2a42477c51a85c91e2e191c16a46398976033454e8ac9148e12fc31c8ac5089a420484385111d162b0c32c853f22d64aca3c7c4fb159118e6a9082af29b512ee50a8a1d1426283c1df806f2505033625d80cd15162a1c25f8e8d0eea13a41938e7f1345033625d8639019a)) (q (ReplayFast.packedGroup 6 0x2ac45518f3b0a262af23b4d41d16121da4954953b168e2cfc2cc8e5e8ed30c9463c8cb502824aa4494860f0ed2246a65accd516132c24597832518f205049548cb18c1e4be471b4ab399622aca659d2fb15b932c647087f71549328e84d8ca3169d142e47d8a2916264e842854caf81ae44ba656c5d50e85016e183830900b6427a59ec7f71655184e150861296434b0c59e4b1996424b0c58c4cab9fe63d542ba900899531fdc5a24c898d62322262acc5508123fba653c0c507f92da656b8b7b16d2167463e8b72994b01743878031025d328e63c946c9943303c63f4c7b98f60c3256cc5590c7e132a48cd29515b1244648892c31231327e1dc90cc945703344d948439456210c85d4c9d85561a724b0c1e712c1326e0f08370993318fc26842939c0644046ea8293280132563258f6f13b21a7241ac4fd1069322e1a487bb015932263079004990f049c09488a4990b03345534aa9a5422aa23ffc2a70ffd1f8601487e090f319cc43c406f8ce601ba384c3630e11129e07784a6990703b464141c181da0702034c1ab00d1024e04981969597033456549d986762762083c661020d0d761ae85ca901320e4404436981a60da23ffc08d0ffd179e15785e6801b064c0064aa195425592641c47524f907060c981c098ff3fa47f88403200131f619185410412506c77b8c7b80ba3b1263cc6b70bba0bbc1844a178f76285a511c4fb09ea288a63ac7bb2745312680e8c690812404a623c28305020afc12f43a38746280e02e83d68f2f1e5c1ab8a02986713dc98f4c3189e213dc586457385d634542b9820701552d460a08b50868319bc96092a309420d0434e4be186d63434250449d893a1a7a394c72908852f560f095a4958b078433e4ac398662f8250bd451068507860f0907515862b120f0c1e1041241d43748ac50b362a824c3cb6f0b2e2dda3e4d2f712590a3e77b90f1051e176417787c88da70c8c369492d967e165c5a341dd8646080416581dd026e078c13d46d38cde182c36941e183c2197483d8ef513850f1e1e3859b2ae107864c381e10b3615ac6a041e183c224b24c3c987142d2b160f08a5520e90a161058284942f41d450b8ac38b422aba52ac4f509f62c22529c36309410f1e48d85971225005600a8713078d291628891a2942f078449689b7958a2732496c1d31a812496245848d184923167138155189522862468614913f0f74a1348918b2e17f2426c4332789211e0858c46905b111c22483f107ad207e167884d076a08045ca41e197aa28440f04811986208c20fcc01d03f2541a3f0c031003620443f0824d02e203622fec81f108d12b625685fd0c69078641681e117aa004444894030962475c8ad82bb159e20c400d851d20ea13a44348535045208b40d281a301163b14a6a869e9123078483a8aaf0b2e2a8242cc64f05da0bbc3e4855e905b2f540f084b10c6e4d74a5182d915851b5627d8b1e8adb13ec52c42dd85b208dc11a8611055618c20f0c2dd1b2e00440cb8bd50962535c0f086d505ba20b446a889f124a49bc50b88c5069a15b4960482d97aa12c40f08ebd105a295236ac6d50e5641d236ac6d518da2f52416c357142d1b560f0867329123af45298a7914be049c9a14413890a21620f0c2dd17aa0784209456da576383425ac2ed0ad9104ea37958d034a12c4a6b88df06ed0b765ea84b50022065c522892d11720b7446d88a285bb00440cb88b91122203442483cb079a1ba420982dd1df217ec70686d5105a2282496cbd5096a00440cb86e903ce291432e8c4923ae0abc33d89b717ce4e9c4964c4997aa310e16c91d6948b12d44c3d3530dd117de288922483c317dc0f08367188512d65ea8011242e29144e388a9096a17dc0f08e8b0366310c62444b5926620344da8bd513a220b44c384b5132631b61ab84b1142d12d604c865d05b231b42ab9357047212d41a3838f02ca398225ac011069a0d841af868f096a4e22636d345102d318609282fc9893078474581b309621feca9c4c4380220b641b284b50c69291679082e3148a0bea4dbc67b136e310c4da49b789da26dc621d1d7055e1cf2614c84d04020b3c1da943705052ff604c8bfc859306b416441bb8376490c636841918f5303ea568c53082a3fb207bc0f723212b360088acc981b195c27e867a97fb049c0014bf3a9ba0dda405c13100051b4e31e883b10161b4a5eac71d20e92ad655a827a91b70d5c46d4bcb979e14d25cccd4d0501196632d865913ad2e569a48230959b2b3406c4b8baa4602ec5c1c60708b52c16a48812e95ab0b04a704acf85b6565a566c83114292b1e83c89da958b4bdc4ed45638f92158a561d16301aa12649d981c7276a14d255dc8850cf52ade6098442956b464413f47d798aa36ac0ab8ed4827f542415187d7027d2abe27a84fb16052aa63b29141014e02a42219447003e304a550c4fb09ea2c12548c8310461299616792809497167c5b34a47a99255142244a459d3e07b43f54a418bde18ba25ac4ad096a036250ec5230c5d286e717815118a52866296862e942f4de41be4a15896e18da509c05f27ed284616791d68e5713d43954a0f824e341a500c3f5089105de0878176939308fc7c54553897a154a43ec87d06f9091603d824492a7071436948df85d62bdc1918207218e51c4445c10f025d1b563fe881083bb) (q (ReplayFast.packedGroup 6 0xb14a60805506ee2e7419e8b19064631e485a8af70202192c341823317b610c42c29591127e2fce5ea88090922118caa94bdb8a5a110a314d0750c512e7619190b5047a040457b864f0c962c1403c82c506ee254c1c68533038603645ce83f316312e76221810097232df457f8b311cf62dc25c6c23f0bc616ea2e8c54b0ba12d6e5ad8afa955710fc6e28aaa970b2bf45b68b750dc62cb257ccaf926ae24725b4c3bf16592d762d0859b162e45345aa4b5996b235845924b2786c24a8a3ffcb2716e118a631487fe96b72cac5b9877f16d52b4689c807d009e0c3243cc87915b62b449778ade9653392c2018e5487ab0f5420e43d387a6389a593c91516ae2f0c5194b21aa0606ea58cc30704660bb410c43d598b20f52584c8e1152a2a945fe895694873bf42078ef08ce3290c214c1572ab9107e3a591d9083b107c3388429083a108c6384ab9a4a6491c9328b08956724545ab94eb163924864908bda8fbf13e427e88fa884b1f6c3ef8dba883f19c4212841f082e3242212cc77084a4102556c37118611b16775927318ed07de021826923861b140fb46718ce22ab420c841b19252ab6647842120c92a4ea868bda951b05042f44a3ba086494c5f98c9281d32dbc0748b3e9243398c20d8e4a9233070c1c948778dda21da09fc13f246520265be892314762f0c5ae47ff958638ca3acc759183912462f588ef1442258c577823f02ce379214bc25904ba030c06980d71011077687a898282ab09e48a4413d964e2462080c323020204f4183830d0c96193c0278b04827b040419182292b6e0e4a080c49102020c4ca37410189220c8c11b8a8d09220c8c63c810103ce082410381fb04022a4c1e7813d019a077449080a907161c0c3ff84632b72055414b8c53189e313475a8b90852f31cc5ce8469191d077624881dd0646081c10080a912a60e4c25c852b091a1244191838b041204040fd83cf027a03345468a9318f21c0c0aa8c1d189e316c62b85771559055648d8ab302aa38ac66282971c6d2ace6918fef052e401248dcf4f02aa381a0eec5010a66077209ec101151a2a4c48d892102792a4e3769151074a1722490c1fb09220c8c49085009237124419183930a662a347b28fe112352a362488323046e4aa4442810118fa0c8c10381fb04022a4c546887915652a4e2a483d50742173c0188b8d04ae04bca384a8d951a081c954850102021524248832318f204f411a8587160a05ba546c20118fa4aa444285010646126c4a983cf0972122448d887915922384552895719e22a52248c32302020b2c1628491096a31ec18390b5061a115c32794c11d8a007c5468a932605037660c916f01ba3482549d2a90a022214929887a951b1bb49e385d089230b641918209092214044428b85012a086c16b8101151a070c30193ad0db12a362488501064631e408f449186461a1c2978490941b2a5c5068a891fb51aa635485710aea3fca354cf490ade3d52248d2a9040e0c8c341864b061204bc01883fb021e082408083cf0c8e1dd404a821b04f207ec0f382cb05ae0b6463c946516320d843fe8349157206ec354849108c61ffe5498a8f25862a32354c1bb1c662ab454484630ffe1aa2023c047184615bc6174ab986461a0c3258309040e04bc0809465012a0b5c16c82cb03f64aa43ba864700622c643fe83fb04120f3c343821b18f2149c2468b211c661aa45564a89952e2a2c2898a888d531aa49528704955b2b4c556851315712c867728e751d992c66a608caf191a172a490d2a90f2521de8a885d08eb33d242078f4c8e13448443b4325854e095a0eec325072504060ee81010e1251bc191912d06191c2608081dd06461d62338d043207e109c639437780ba2c1216ec6950ce104060ee8101045656dc75c41018646248410082dd2aae0774ac682d90412237c11a82a9020218d41bb874b10f50dde2c291508203069408084af0e120dda16ec1dd0a020c9428382dc924351bc0ee413f9ab604fa488c03307ed011e2b8804683bb0774191948312221404490491183ba0c8ca4186830a0e54ec325830703ce2442490cb69200524464908b19122232a43fb8b209243248459494eb16b52da60f08b6883bb077433988850a020784191900298b30e7c3a54c558062007c0974c0f9d8a0c325f9c41b217e41925a3c2eb01564edc02e888a967717840618c50855b0ab45f94b27a52e32ca3c9c2350e060e2a0ddc1bb0f252c26923925495872d3c5af851316fd272660789c895572b0c8358fcd0c4241924e4cc592002103c7f84769829245449b941dd83ba13a4aab888483bb1da45598323139207743b48501191231f463c8e311556168c56ec14116812aae5558abd82822c2a4e4c32313912aae0a08aaa956344846a1869e9557397c5a049c98ed2272404a86d2939314045c282091dee3b1400f805d009e0fec48dcc551fcd07763b4850112360c8c6448b2d124e049c6d585d903ba237c4c08a3d04ba272248dc32319451da61928c790ed2507448d85070c1e4a5c71b9009064a141ca9d814115561654556491ba83a1da41928c79255254ec30786830c960c1c1848207025e00c438783fb12362ac40a08abd0b46167459d4abda0124b642ea8b3a956338d471484071c55246e307891b2852168ca0c90089237183c6588b271c6d1da6a0e876915ba) (ReplayFast.packedGroup 6 0x2c8c4b4906f14b11fc61b787f080b7114402d8303292d20ee51687f7144e21cc52d4695a5de2d621c5cf971f720994696438390522244400407780e60e0c56880c100ee51ec07e838b181e08241e787430d0e21ec34a8829100222141ce438b87062b4403b8c0f04020e0c56880c100e601dc3a18c0f041203f4062947b009a030c07d913d0a021d54341864b0c8e0c2462a870f015e0e2a3d9c40320251e4e2068407201d0e2e1fe8617071611fc7eb851f0b96116c506813d1a5240523a1c2eb28e21b4e4458f688d2b3f5c7ee84191fa1118e0a08b4e88b32bf44b18aff28be29421c1c6950d0e1a543aa838305d651c411e90b5040e082409b8073025e3154387810f07f6431c7b483450692343487b81a508b2286429685c508c511661c182eb00e651c485a82070d2a04bc0878f69026e034c3aa845888c738cc2318ca115111a561c182eb28e208f485a820700e61404097810f1ed20d140d2811e88b30a3c40c43e781ce29341ab8ade87071164184838307ce05ba22cc4590cef0824a55445998aa0e0c387868710f631541c184590ca342fc55c463da0223194210902c88b321ec20e83838a5e116418683090ca2192c32783830a011166280953b194a14043aa86b700e60dbc341864b060e081c097803107f611642968ca0895b23bc255ca2115de1bfc528445988fe11421f7cfad2ad617bc7be43b1919217721c5c38b1fba3f4c2068fd6871717f4414859918fd0dde56f8acb1f122b4a191d4a90b910a3e06980c105bd08f67ea915f068902c67618ee30c423b7a04acec30c463b7a039c073064602543698953020212b422c838b0a3612ac1d88209040202c4a5e8207051e1fa43fa830907de1954090942b1192028c3d0845f06ee14d421f81b718261a841c3823d12ca2a84500948b195a0a5a11ec63d04790dde297839304520dda22cc073064602544a986d301620ec41048207051e1fa40fd87f506120fbc323820108b21a5483b85ca8c7b19dc1e38b5d16363354496461391f628a44b58ae716262af404c8167197515669cf84cc88b31e4c28d86070d410fbe31e883b160a0d941b3851b0e86153a1d8c28f00e60c8c04a86d3061a2bdc325864f05da18f45f6836516310a3e03980b10646040404a8953095a1b4ca1580330062007c097828f06720c3418480a30ca2192c327863d107611641b2836720ee249428d83ef184a174c8b883b10766184c114843b072606dc2ac81e105521ecc5508595168213bc58e47b383c22acc78c859512f51566801896515421ecc14b853f055a13bc2ac8b408c272ac430984468f672c1c52a8d6f155d184e297906c8717203c1c582c50c2512b616c9385095a203a309c80f01b2184c1c681a70d4111662a5883b0c0e11642e442a9855226023a1c607184917365b885d716d516264c3859b0b422d9a1afcaff26ae24aa156cb1324362b9a14bc97f12462cac3d98afa80e701cc621810080e70c8c4a9810100e63bdc19c830d061251c404a81fb040e192c3fa868318f2028c1af8297055a183c0f3884d127e0d342c486b117ca05bc11487428b13078432e85cd0ced0ab6327864b07e2162421b82ad04360e2a1afc32300e60ce44a9830d040e51c418480a30202192c3418ef703f6025463c87f506be213446f893f069a41dc5f2816f02aa08a41c98f19036e2a84977848e927f0e2c3c9822907de2466255844691bf079c2e69074909b14bc8f7906c8f27254c1c593e1058a070c06c435f8c9e192c4a983f10b1210dc301821b12310aa657e8b2d0f66249a11ec46311de2b9ca758aee80e708f404a8303040e082410081e70646254c080812f021e0aa4114838b072642741a681a500e60d241af87fd04720fd43d0852f087e0fcc3c98be502aa2be49618af526ae24523c9c7a10b9a19745558ebd16de4ee45bb4073847a0824103812f00620f5c03945038a5e14c4281449195422d620aacac30c5101ce11e8323055208a41c9853100e608f419182a904520e2c1c98caf0202081c097803107ba14bc21f4073864608f4154822907160e4c4a98095195e01cc10081fb20ee0824080909d036e0d3410f8207025e0554181805b03ce21342c684352b222f54248462997c62cb2248c10f127e20242488abd0c522594277848f169e2cdc9e0462995562e445af90d5169d123e57f8b310f6624aa154c23d040e07ec04a812f021e080419181550606016c104895302020aa446f834506922c9c12a87fd07ea1e8484e8443091e0fcc3c9838706ef30dc2318af2855308f410381fb025e043c100832306060ddc1c5839320ee069494482a9046917365508a5525862aba1bbc23d040e025409783230606016c1048101058a0ddc018811f03860fd41eb8448886303641fa83f3088d0dde11e8207025e0824191810106ee00c4296852f0f420e342218caf07b90dde11e8207025e043c100832302aa0c0c02d8377195e0e1c8cc81b302020c8c84e914504360b14157803104120804218845b0f423a542e68bf2886313a484e849b25a2174c31443778a5e4f8211ec10115ee192c3278b0500f20ddc165823c86ef0c8c11b423d82022bdc3278323216a192c582807906ee31e4218823d070e047a500cb9d160d08f6162823d071a070c5004b9d94aa51545574431864642d40808af70c9e0bb43258b0500f2)))) (q (q (ReplayFast.packedGroup 6 0x7c437286c10e02026c1bf82b8828b0f3c073805b064e01cc43c805b064e039c5448f650a5a2ae208fc05b064e039c0398301028a013c03e80c1018a21e4652800707fa1b4c08f414580b60c04182832701ce01cc0a28221076a096c02a95bb0151096e1da800704fe009443c8ca5076a096c59084b90686206c500425b876a0e9443b414580b60c14118814500aa56f20a2c05b064e039c182823100e6096c652832f10f614040a2425b90f232940a2825b0a5a2c8212dcca707b21e2c16f80d7053617441fc414595721074244955881cf01cc02d832701ce08b41158225060e2f5412d80ab10020dbc31e804d06160bbc5e894dd29be050c0e3814519ae2b046db8e4102963b8212dc07300b60c9c073822d045608941838bd50c7a0134027830100fa030c062947b29be0a0c12d43e794a20d5c57f438b91ba40ac7dc90330c422bf212dc58d17aa15a4488880104b61bb41f3838a92230d0c4888258860f01341418a8d01560c2c32584370a920c1c9e44a8d809e0c043cc807d01821b4c1e7887b018a140462a83f7082129364bc8651141b4d0453b4a0586ae2a023ffc0d7111e4e5231ecadb149a2b7ca0a8ad687cf2b0450287fe87ab0bac41c854904024a0472d8253059a1eec30140e7879e01cc1ea836f00b60c9c073863d07cd19465b690a914ed0f561ea805b0ca20c9c28088850e122aca1eac05b064e039c32880ab040e01cc1f3850107a91946039805b064e039c1f38c55194a28342808650941b016c6528073064e039c54483e681d324541258a7681cf016c193807301ce2a341b78a0d1526140481685a70b4a03a2546c073155a2a3402d832701ce02ac10391750a021c74384874b156714c45eb4aad80e62f5402d832701ce2ab41b7863d941a1404442863c955b016c19382eb1512140455c84890dda17942c086d8952730cc2d38aac951b01cc02d83270a02039c6528a8918aa1942544c501083917362e68b6c94b713e459885b5910e29721f3c3e711c2092c52644b9a8f6223c25c438b8b6a0e2a338c67115262eea214cc6908523b8252cc0ad1ed128b68a88f650c5d28065008c48944f00741194a15a27208a450a4a019402317420a900a940310842038c5e8f2717f491a88288e9b25a483a93f311bd10163078bd506de280208fc36f0242047c809901d0f26312420281a9205918565ea80c9019618521c5c38b0e99283645d8797024e047a502c5a51856168c5bf8bc316bd1e4627e867c86b720041ad865d0f2128064008316930f25245468a6692ff035c913937492d320043cb92f706b5231652a8aaf25d61caa444c8c51001185630a8888911f035c99a4889811a0dbc441879d0fb2223c44488011f49257e819901f082a31aa4aad49b147d254e70b8b72927f15c42b78f568f6740542ab8f2a8f271ecc3c9900b083240623d9d01d0f6640aa46ecd2d205611a4809486389a6218c265454b8186031430b43238a960c8a3c5c2a105bd0d6e3c5835b06ae281244fcad315be165c5654789951e25549ab88dc89ef13dc33c859f0b4a2c5a208c7890822227c820840b20711e263c48c1e925b2a7c5528f8915391e263c4903f081a40da44fc417080a414243cc3e710f11d0e00390328d2b56fc13d4317800e311208fc8290f2e0c5c1de84d280ef01dc08f8b1c88673c9c808855720590fbe1f783b18bde4d721d4ca3316da29dc5b8948d16c90e0e58d8b2c862f200427b8796846708dc18b823286bf191c19143078a961bb41d48c3e83bb2f543588b79265629ea0aacb2b15f64cfc5a6411f87720ef457a407787760ef4573405b80e601dc02d82eb216a51c411e820711161d0c1a2834901aa34341c1807305d604dc85a9471047206941a68121060e42740f3835f03ba047c29a821f086605541d88965215252220eed09d02aa13a40f3835f03ba4fcc34a821f086a4d6a1afc35f13050ec69f9935b0d29077671981dd06be4fcc135861f186d0e0e1758137216a081ca38888b218e31540978209096229043d0889e860f42d40d282eb026e082484e807312be14d424d865d0cf62594a4482e594aa0b94557405b80ee427402d82010672303c03c807306de0e0c40086b7060e14bc228438380ee427402d820118f60ce460780790d6e0e0c08f853108910e0e03b909d00b62f5409b852d0672080463d8c0f00f2015414082ed0c9e4c04221905d053b42442e4405b853a01dc496820900ee0a74496807306de0ec402d8bd510020e0c183822923ad0e0e5ea880109d2237c9f985d31431016e03b829d125a0ec4258807306de290431b935d045217cc434852f00b60e0c61b492d896212d463d8c0f00f2110c119844920ba2862464d0a929151fde46f89250cc63dac3f8cb4d167a248a14ec29d04120ec403981e710760dbc3fb8307043e1fc4a448bad1c4d1fde03b8073053a079c104883b09d2232483a821f086a237c9f985d30b1a24949778b49123a1fdc5924925969e2cb43fb892691bf2d4c59887f712552326039829d03ce082441d836f0a5e016a41dc8bb1052200441d88c5a9120d5c395483ba8d220ea2c4c58917bd0c1e4628fd8853b01cc03b8c0f00f223241868019060e193c63d941b06de1adc14e8450919316bc84c8236853b22ec4148801046e08cc147829d07ea42642248c3709d222462d0883a909b) (ReplayFast.packedGroup 6 0x5949fd93ba82ab2f5408e80b7924a2f549f985d702a901e604a804907e6016c013820110720bac05580b7049a01cc1938bd5023a048403c81e327764e841f39397057101e603c807b110204bc06c81f10fc1078e039805b064e02540138201015608c4157829d02422f542ac82b8823b2c745a08cd5122902de1a487bb1116214c1ad402780e6016c1938095004e0c5c039805b064e012404a811d040e08ac10e8027297a089c182856917aa20041b780b703c640b47db90290c4624920f1c9652912096c15a81e31b3902de200849b016e0b94136402780b6047417f821d0456081c0fd830503ce0254024832700e6431c3ff81651faa0fc4069897f0a3e163486180c317aa16bc051838b25a210b40138458871709545ea82b90a6a4e7c1c583e7047a51148408a0487e3383463a438b89360b945eb433797aa28fc54294af2035078e0ad8c40823b078c04a811d00e6016c193831797aa20042748bd50fed078e039805b064e02545ea811d100218541b78049062e0c040f1838b04420cda1c5c07317a210dca6f83f10f161fd41adc07904610cde19b8db529662274093896a866f2594a4490a904b50c5e039805b064e02545ea811d10020dbc1858337044241fc35b835b12ca0c5ca444337861601cc04a805b064e047419b822d07150f56219902d1c7a3edc21c86e108c50e2e8a08bd510020dbc2ec928d04ba261c1ad8965062f096c15a831686b752ccaa88e3c866f0c2c039805b064e02545ea811d10020dbc0248569080208c41578fab298609b418bcbd510020a72136cf5b18ca34ac7ca8951220a1bba12acbd50b9a2dc49958a76823b01cc04a82eb013602ac08e8048842f0264136411f9246249ca02892a823b17649db888b00f208c49eb811f0685026e10b907f18e9025608e820101360c2c177807307aa0dbc02d832704aa13a418b85d30bba14bc296835b044208944b4833720ea249421480950c46488c631435b84aa047402d83270a5e080404d830b05de177418b85d309d2012403983d5086e10d411882af066e200441488bb112219c219bd07505360df4ac98a84862f0474024820101360c2c32586db0db2120422d429b9186092c5054255823a0804024805b04aa0a6c11082250b0a5654141429b80b60474100809b06160bbc02485dd064e0bb403983d50eba10dc1f8803500f208c4157829b11120a761be948885370dbc4b4949884ab016c08e820101360c2c17782ed0c961d742a480490b161b642408221044a00d41418059088105c62a485cb0df6162a08ec17100e6047402d83270ba61d3444488c505bd05c6039811d00b60c9c04d854900921d5c0b884e904aa089c10e858d0b164b441f8842d0fd2172c32a936b06de079c41d8239227a034c88f94d502ca19ec11e838b05361a3c30f8337147909562a485cb023a026c37d8bd1061505c62a4811d04aa05c45e886fb0b950956024807306de016c19381e7040e08ac113821d107620b42c5849b0caa0b948168fb7205e19ec30f892482e3026c185411d82e214b412a85d302e213a4039805b064e026c055822b05d620e4024829d023a110c1d99075060e0ae208ec3f11b6204743f44307a73e132a14ec345069a41d41ad425580b6026c0558549043a0a742c64027884a009c0a685ea82e301cc02d8327013602ac11582eb040e20e4384821d03ce012441684b302e2180c3dd823904aa2594a44906f04b5095602d809b015608ac103870900922acc4164171815620e42a4858d0b160fc43f494d502e2172c12a83f485bf4fcc5a9885d147d0a6e1be83371415026e02d809b044a08b4024807b00f20c041828549064e01cc2ec8b05025e222c32a911105060c5c14d88810b1a174c302830706de095c16f888912ca522467a88c51efe0ad4a4542df99f6206c16f4307868a0c1c1a688c506b74fcc11e431789d200dc2c685d3060e0b7c40088291176224433e4307868a0d3416fc67b0d1e08f214dc29b05be22244b29489118a232216fc7a120ea2aac492429b9ed20d140f8cd0d214214d204dcc5514060a6c296829b00e6016c193809b1f8e126c1828121060e0a041418239055e0b7c1b79075100207c48164307860e2224172c96529120b94464430786de41d4400823d202234ac632902d1e4e4fcc35c861f03e10a6e62a8a0305350b7ea44901b144628bc2778a288537016c62a830100920a6c22141f186fa07c454242b9828a2cc214dd0a3212236c436c409b81360a3e02e8c5507ad0a265b084d30289026e024809b17b6111213fcaaf0b42295212dca55291507c633181f106fa190c52e8a770aa6299a11ec92b13062a140de848e83e313340a2c5b511f5047ea3d8eb6813701241ea83f10135039e1df8abc8137016c180830500e6428c05a8231051e2962024c05b064e039c003807300922f5430784050d620bac04d8c97045608940558f7b047a013c733807d062a51ec18b409b80e6039c02d8327009210141758bd50c7a1ac430780070136411c65280ab1bc208048638fd5029a399a04dcbd50d62183c204841b20b63d94834404980b60c9c073800700e60bdc08f8879028a0134116822b044a02ac1b780490766014ca3c879300fa40747948d2d1f723d7c2a581cb0a7a37243a1404986de0d6c7948db71a5a3ee47af9013009209a407081cb0512)) (q (ReplayFast.packedGroup 6 0x9c024805b064e078c508887b181a30c483a41e3804e2f5402483ef03c60954ad290750b2e13d45a542558daa41d20f1c027009201e45ea83ef27660df49a8868e80f301e4039805b064e234c0248a0b150a2f0c53640798092009c039807914f223540f18a1114de297ca4394ea83c719745ea83ef229629f203cc073004e195c03c8a11290e19ea03cc07300b6009c0248bd507de01e41938ebd09fa21ec9ae85d32b2503a69ae887a80f3281c03c8a08813714e4331868f2a1631bc2b8855a8093026c0138049103d02c66b084d3077e2bba04dc04900e6026c0748779016103a6175845501ae1ffc1f884b48163009c02d80b101d202ac11391d681d3009c058809b0092016c62a91d7096208b45018ab68163016c193809b00e60bac01385f518ea08e42e98049016203a405581e70456089c9b580af0626078c5848bd714b61f7a0f1d3b3294a521c0f18f8909ee1e220f1d3290da903a602d832700e6048444280e900b60c9c0248885294903a607482b928ba0a2204dc02726ba01241758839004e016c039809b03c6082471d93af04a903a650680e884ab1d443ff81af1521078e02d80270136012419386310c5e0f3c50c82270156048462a920b15720ddc442892d1d7a156204dc22b25721e640554095a76e06bc0564049804e02545088095004e01241758073013609542fd85f918ea38340f14255812a4d7401341e381560bac41c84b5276e06bc445883106b50256013809503c6080416782830156013402a82310b0615f458241e380e60bac01380950bf631d40248e0d096a096204ac0270276009c03982eb0092026c2c6805b0f8a02520eec86325062d5a0d7c0d304b21eea04ac2eb015612d462a87ff07ed012601385ef26ba016c01385ef2ad64d7c9d64027812a016c193807300922f540138a8316fe1ac4995411f84124b9497081ff079a19343238c4716761a52013c07300b60c9c0248bd5023e009c104809503ba06bc039811f00b60c9c0248bd51002025435893f283bb2f5440081dd066d051656b8a95089a2afa08fc11f00b60c9c0248bd503c624ac0de8b7d012a1ac45bc853f24fe260c0a282390b75078e013820901560bac039804900b60c9c04a81e300ba222c1a2834d03bb4bbc0ee423d92f6219448e41e3a11e009a08fc07300922f5402d83271502025453d853f150a198c2eb82eb0d1e0d341a182392ad902566cb802680931de4013c07300b60c9c013804917aa1ac404a8801023e2dd48798b7e823f009c039804917aa016c19386b1012a0dbc400860f03c6047c0ee41e397aa0ea208fc59520650256013807300922f5402d83270d6202540a28239023e2deca188b6c823f01cc02d8327004e012404a814504722f54358811f16fa50c45b8411f80e6016c1938027009202540a2823905d62f54358811f03c649b4a188b7283c750545b5414584020bac0398c75057e09ea08fcbd515023ef453d409597aa1ac404a8b75150649a45bf409584aa2f5404a858916fa2de44c1940f150902565ea814524da2a04a2a894880f3165c1b840498092009c039805b064e02541008079016e047c0d7ca3f2b122a1208fc80125de2a0cac48a3c816f29ecac48a3680f3016c1938027276602dc01393b300b60c9c03c83270cf23bd41c14079a63601e41b8409580b60c9c024802700e60254400811f28cd05564bc940d14ed047e4008a4d028a197c34792ef13022a0c51e950b18de15c47cd409580b60c9c01380732766025405b4079823e168458b84fb1d79012603c8048828b29ec5ba945f12f502561b880950b42047e3e48382812b025408f859b0f91047e4bb8b6328be29c204ac383162e49b452b407985d601cc100825325020afc63a404980e6016c17580b1004e0c9c04a80ab03ce08ac03c82b9009216245bc8f9b16e101265268049023e165449388871505047e53d8887123901265268671036e047c0938048823f1df446940b78b1219e2058cfd51ed206bc1a24095804e016c1938073012a01e411e4095824201e40a28a4d273e01249cb8af280f34ecc462867a809301245ba86e315f901260248353077e326490e404994f61dfc5284027804e13a4039805b064e02545ea811f00f202da013c05b064e02545ea811f0162193c3258049004e10dc9f282251231009e02d8073064e02545ea811d023e02c417785dd06020124013820100f220041b7815504b60b7c2eb880882ab10cc71e8db5085e525208fcb53166213bc46f40b180b6009c100830b00e60c9c024809500f212d4058811f02aa078a0f8c22d11f902de5ea811d100202da0f1c05b064e198c100807317aa200413d82211d0616320aac4e906162f5408e880106de10b462a8809214624942eb8db10f6640ca08fc07300b60c9c04a8027040201e462a8bd5023a20041b7811f140610ca08fc07300b60c9c04a8bd500f22004a44825b05be0dfc2eb81bd124502c635b8bd5023a20041b792d504be3dbc15f85af0b1a08c421a888107aa14d4a44825b0a2202c40de811e80f3016c013820101560bac039809517aa0c9c0248079142e09340aa8c5503c616341128a030889078ea6e94df002e22840e3853480f3009c10080ab00b601e411085870afe2c1402a828280f301cc02d8327012a2f54175807902ab13a415c88df02aa0d341f38a05068a) (q (ReplayFast.packedGroup 6 0x1cc02e84b518aa0d7c0538a0308be02c46458751047209146c88283045a39bc29685210886304c350834d07aa2bcc2f58463157a2b743bf824b123902c619b811d092216541ea80b1047213a40f88e6e80bb009c04d8079103e0c9c05b810f0d6e0c041008073041a07fc970908f1aa2191c02e920d02aa033c4458165048a4f541a28d91069a0dac14183f501b20abc28d869b0a6a174c27480e715fa2a0c231892716be2dec0de844d1be9039e313837d14f6299c3338b51028215d418c40b7821e1adc03c881f0402009c193809b00e60cbc09083371c7631541af8a03047a029c05b8305095a10140de85952616039c6fd4305979e140a053c501014d043e03c881f00f20804055830b05da192c0138073021e033a14dcc9503e1033e3dc81f102aa08c415f886d06da035428e80ce82ab08643818c9c821f0c9c03c82010156026c18582ef0bba193c0138073064616dc1da8b950472193c970864b06de055411682cd062e2f5c33894891542165414d40a7800e03341e7888500ee410a03cc0a700f20c041828027021e12d462a80950be21e9c238862e82cb322c5e783e9068a1dec28a8230814f01e435b812102ca029c193809b00e605dc1a4c405095a184c16ed39f272d01e60b2810f00e60c9c013834905d602ac38481fb0456089c03c81af218e05cc37a80310a9e1e8432982dd07de2f5c737888487df475c28042dda18e16bc5e7808b1c1a12dc1a182dd0c690d2604d832702ca043c0538073004e09b6136829707de23ea14bc307037a0d2414b8b1315ce28a49d0844d0a1d0fbe1a488ef122a51044824349824e000c1a4809909550ea60018b87029a32f21c5c8d314a2299c5058a6d10e22a020c1c52909390596013810f014e0c9c04d8073041238ec2b085670c8e151c15e83b31562060c090805d2a062d1c097888b28062b3c01480d902ca12c428e853509d2134c309418384121584327830a82cb127428e852b038e02f438b410f80e6026c193818307160d7c1f782a90602009c08783a902c90d7e1af8a8287df01cc04d8327014e060c1f9838b83060c140538e3b01360c9c35b830100e631542ec845f071602541b7812102ee184c9cf835b099a06f4277890483572274491891d28aa24520c1c183014e01cc193809b060e0aa40d580ab0e1208ac1138165037a2ea415a889c82cb09541a692a324fe05944b1897b113a25d44bc896b1ba20614233930a835701cc04d8327014e0c1c0d582a9924e06f415441ab814e06aa1d4c1bd123a165448a41ab80e6026c19383f1060d060e1048e3b004e060c0d58011014e046a183c94911a629445fe8a5c823708242b383b301360c9c055830b023621643098885060d06ae1048e3b014e009c19381ab0307350c890911f0d42034c0c141ab813606ac2318927165a049c6a941ab804e0824055809b00e6158432381ab07520fba1f9c12102ee0cdc1f984050b2a0fc453d4405922a29dc5ab86ff14650fce1f783f186b602a60de890510e6230a053d36b108a450405380a90462030c00e821887df25244698a5114da282c0b3809919c50ea612a835b069a0dec6c640b196b614ec1d487d301622fc457343e7a73e484a1eac3e707aa2e121f3cb1d168213bc58e8d6116ad0f565ad83a9286217543e943cd8a3a0db21d4d30b12a50e76442850115fa2b6c596846328850e2e4a488d3150229445338a6d013205042268cc886670f3c28088851b7e31cc0ab814d1dd24734724429b96ae24545e48a32847b562446141558c960b84290869f069a0ccc14d410f970a0d7c12a834d068a043c0b98d0d0d42174c11e8155281a48d44b183bf12d50956854825486ef095c83b80d301ae182460886a2866f249c51e833715050dbea45892486bf29dc53d8a510efe29721adc37f24fe0d3c4a043538f021f643f986ff10c10d264a48941113a1bfc4ba43378dfe2d7a0d5c175035606b434f432fab82015419743238d2a173c2e5801f17050c5e5e787dd0dd50c4e5d48d7117f205346f6409b81360824172ce3b17a90b7e0108d84851f1a4ca3f85c883cb2ae4066400f851e08a403981e5088a112473795410756003c2e441e58e724d74a138c551825078e0fd802703c607942f882df03c618cc32394c12a3d0796323832303ca547a16fc1e308e20d7a15cc5390af10a762ed940c851319bc30085490b161804337806b0b8e1a72136c5f103c6191ca8f85c903cb17c4a90862f298200cc23841e38be2079434d409b97aa009c04d85f10ce64d7444640e98ce616940744171955e41d208fc66f0c0205c204dd0750cba09fc33c4079844e5482024c21d2b01009e04d80790412009c71d8d970092047c614409b80e6016c193804900f2082471d8bd51002158429b93af1b2e159c1b7825d0eca026c0f18983125652bc57f80991a11078e0f182550496248c5c6891c84ab092c44e41e392aa4caa04dcbd5129229ec5408a85171a282a03cc09b00e601e4024802700b60c9c400882914221e5c43d84f90739026e039805b009201e419388011052009c5ea83ef0bfa4ecc8a5407980e6012402d832700f2078c04d82012b120a6a04dc1e300f2026c02d8327049624aa04dc07900b60c9c02481e3004e01cc04d829b0496248c42a889c81370c9c1f782550496227448a809b1239095612588c283c7) (ReplayFast.packedGroup 6 0x84e2d0865d17aa26dc1098eb3165e0b8c3d79581069a084418d42138b423af41098d5711f1084e1df92c9098a463c2aa8f2081d3003c17286732b4a1684ad983c725ea0e0a037c2e52b4a03a42d2859717aa003c12a83b11f5a01bc4d182530425095600789bd151e2844109d367129903a62d28bd5001e0b9413f80e9076255ac5208a2b0896126c14c40e984fe16942cb8bd505ca0a6c0748a6504264d742f882548427033410940e984fe16942cb819517aa0b9433980e910f617c48eb8a7d0bfa439214dc00f13ee26b414bc5f126b909fe2d2800f032a2f5413f83b12ad639b4520844b055e126c14b829988d6155c7904297a74e264213fc5a50b2e06545ea82e504fe299414b829909624d748eb85d3055e195c75e868d09d2144429a81b7070215b214cc5a50b2e21d214bc00f133631b44d6427f8d12165c07485fd071109b604c844d1a6d097605f81e0849f14e41274255a6ce25f2127c1ed0ab5092e1dd8a9e848b07b404c8cf6832b0654ad282e504fe41d211ec5a1158d065617282d92b4a0784a908ef90bde529406fc2d90c6e12bc00884b723ae19cc06f87fd09fa21ea06fc2d903c218dc2578ef90bea037c0ca838e842719cc44f85a51495082605e8ad4840f030455a42018532104a0ffc0ed0df907ee12992c5255d07c619d87ee83cb0b4c8eb41e385ea3d820efc0e3182907760a68df2835f52442b241958386084a0c1c60b02d21cea0bbc3630a864f6493d838e826f094c1ae412f8a3a0362090ce3b03c1046ea918ed104ae035c0b441138376110c06640b78986077a05ac37704b902c6ae1809a8157123424586a081531a5c34c8330814f2944540844d14d9026e304860701b102561b294f880e7030c16182a5156901564b7809915d9009e8db81e0801f009ca15805505d601cc64585d9001e009c3378c552146194c2a48095049a04dc10085410d6e20e4196856901361fec3058be10746214c05680d901b6029c1fa824500f615fc22140a788c2140444280cd0bca01dc1ce90371e5a3924757903b1f7611ec0ca8083108e48fc0898f630b46089451d4073813601540558209001e009c33782eb040251c402490c703f606bc37a86530a6e01cc113822b03ce1c2441c87fb0c164f541a0834d015202c41fa855d07661124221857b1cfa14442948629014e156a058c05528e202ac1158209001e19bc17585730a0217940f240a98ca225e202ac00f0eaa015202dc6012b2201aca0f824f0799015600780a929fe026c058802700e60ce409082010c16303c08e835300aa0a0c15788530a3a12841a6837d00b502a604d8073001e009c3df80a880b72944533948900b502c6039800f004e1efc05a82ef0bba0bfc18082ed0c9e0b8404d80b701521e6c14d811d023604bc0bb8449088a12cc058851d03ba14ac30681e3086102c62508e7d069a16145ca82af06fa522405841778f36182c33784e903061fc40bb851d0a4e1ca40ee8585172a214c0f1c0110ce10776337941f0b8e162a0bbc53b1cfa174c156939f267a191450788ee825f026c05a8301016e003c01380730f7e02a43cd82ed05fe0a6c08d8c95025e05dc4a5842b09aa088421b4177905a0164623412f8f36182c6b384370442204208dc0770665044e57a8b4116d6468c5ab40b7801e02d417785dd05fe0c0404d94ff0ef24efc05b8765023502d604d8027001e01cc3df80b5040202a205ac0730136003c0138113015204bc337830b0bb21ee40f88c5507460484558860b06de428c1a9817703ba11142248db1016a39f434e85170461077608e846100ee21ec44283f71c9240dc81d85a30fe22cdc72f84e10a1505de013800f0cde01cc04d811301520c2c62a90a302420d4c09785d90f7207c41d1860b0a0205dc2218db1016a39f4118851d10a505de04d836f004e003c24d8fc70a4e13548f18e7c825f19bc2a4806b182e1cea054c28901520e2a089c6e9001d043e16d854c815302a408740b191a62974a758a6c80bb5214434405ba67e2972007c05b00ba1dd404d811302ee02c4175805d28e2322c11c90b503f604dc04a82070412079c039888b068a0d34097800f23ad04be1af8be520de0aa2089c1770162017485a81fb05d604dca388095040e082404d80731916222c097834502260d345f5935d06be095415441778162017485a9471024208240f3809b00ee22140ee81771639016e02e805a81630174058805a80ef01dc31541ab96d22bf20bbc55d0c7e14e42688b2482cb173c2e48609227902de44187810fb21e7441283ff10c102c602e8775013605dc0b2805d00e602dc09085d9016208040f18c0e816304741c584ad05ba02c205bc073013605dc08e816500ba0ce41c580b103560dbc0ff8501110a0f3c066945d10ce02da0ffcaa904d906ae1c580b103560a5c0de812726ed05de02e867682cb05dc02e816506060bb417781fe841b2e2c1d080ba82cb017419c820d0eea0592106c05d061907fe09781e3809e08ca0bbc1e30ef2017409b81772af2048404d80730d6e1dd41a441e380ba0c220b2d36b00e6026c0f1830707e20dba087c37f06b61e1a073c96b15ce026447d40cf99b2358c00140b791f6243448a87df286502c6595896b24de28a2053c3131472188c03cd2231eed017605b810f0d6e0c040908079103e080401383270136))))) (q (q (q (ReplayFast.packedGroup 6 0xb6655291170f8e2cac2f78b2484f709144f389c1139e29a41204245811614d40db824513de22dc4e08a691d22081449e4245811629a49be41c7a5fa26ca045c1a30ba6022c7928e3b0ace534c2b086e91a5e09ea045c1a30a6a0f3c31b82a1253a0b6412286810d0e3a348e68131179e071c325822d083a022c0d2834508fe0c12122c5350c6e0b3c28c81a3079e01dc1229091026229a46e18dbf1b7a10942118a9484f7014c29b874b152a2afc90d8ad6848b10442b389b115922a54470895700ee09120d1c27b00de14d409881a305d6475c50882db058e0b6421f84490a32022c848822d213a29a45c984251b4e0b7c6d641a38a6a068c6218bce85bf141457741a3826209ec037853523ae0b6c16c81c70346069416f8447044608b484e8a691b1e368418a8d4485bf14d48eb82db05b2071c0d18131073e10bc856832b02dd09ee29a91d7253a04c41148c43044e071c0d1816e847b08f413d8b291cc509ee203840d1c8d08f672a8e4f0832390a06bc1410802035c17f947907f63d9401885dd1241035e72a91cd0d6e550c7788dcb02ae320204bc27b06b60d7404b800f06da035c4cd89f30cc60d5c43e40d7801e0db410882df0b2a26744e690cf06ae0dfc321944e812f0d6c13d800f01ae004410e821106de025c4fb89a1131e199ca854097801e087413d835d1c7608f404b932b1335025e32f800f06ba087471d823d01ae0d6c18c83b504f60044110822506de1a3c04b93af0431025e06980c326de13fc3238c3b223e4b848ed809686df4ebc3a8864f05e6158a18cc35b04f6003c1ae8319133e27d44ff926d13f50db64fb89fd0b2a27c21afc5dd06110d7606b822123ad035e1ad827b0442003c06b835f06ba0db44fb92e913350db6007835f06ba0db42cc8631001e27c49b4899886db003c51592e913210d7e1af89ad0b2a26aa1afc5a30b3a27aa1aec9ed06ba0ce206bc21d0ace4fe410c82ab044218c410e827b06b64fe410c82ab01ae030c381800f1c7620341da82250ac215141fc835f1732193c9fc870304320aac71d880d076a0d0c1b6859d136624bc4c2847f1f490db64fb893b0bfa3e944c5435f93fa26744f983390bc60d5c4af435b84f6003c195821d06b619aca63815486bb168c2cc89f285330a644f7435b84f60d6c38183230cd602da1adc27b044a0c8c9678e8d09fe0524293825d01990c66007867304f60caa16fc99924da27b213dc21d04f60124172835a84f70ed41948221043a003c18c827b127a0e3c1ae82df239a17a216fc221063209ec28c838e8043008416f427b876a088410e827a86330d34108831906bb003c194814113b90d6e194800f13de196433c800f009227ac11095b30b3e475c4d54327864e0d6c20a840d18050d6e777842717fd0d4e30e84a486970a9449e43499da24244922434183661e3a09bc543026e115a19cc339282e2a8a19cc00f135d0cce19c833286630cc47904339a82e2a6219bc20505c904fe194813e8667003c4d3433183ce0b92197c2e306e24d2c09043279486301a178c2f106950c8e007832a8637417c905862e862f075c007820e8627127c1fb430d81c21b32185c4030dad03be077917921f50c265eb87f9061222cc0ac8bc086131fe45cb8ba4812f025c40d430782920ff47b28bca860b52645cf815b029e2f32181cf6108b50a7e14f90dc860335f4601814d1bed0bfe1fe83fb018a201217ac14922a21a6a177c48d0c2d0bb62ba91f485d7125c21f42e9805e006c10742dd83a61e7c2ed856a819f033c2f68403186a39e461a8cdf1ad10b0e8a0884526d608da156c53f0b750aa61d294790abd0086001802104d23652152c12511390a6e1de89b4853327ec2ca89f484bb0f3c0dd424b8aa22b8c1df824a847b4304406421381a6035430c41bf892a125c35041b9a03a15dc7af4107820e4fc20cbc2e103ce06fa0cac25318e9041e1a687ae8093154400780df17aa01240ca85a10b2e16944df89bd0762268a024c06f26a6012206fd35300dd012602481950b4a16847c480df042651f206fcbd500de041c5ea85b3116220bc3db81b90535012602480df00de079c63040df832a16942cb85a103c2037c4ce899b0762264206fc65d032a08f406f867a820f39b41d8956b0bde086c9d64049820e0a640ca80110b42165c02488d511a2065c467404983c201bc0f382a504ba0f1c337804922761b7446042a5923e0ba44944299820e228c45c95a50b42097445a419592c201ba083cc9b06e2168403781e71f123c8445188b105d222d2037c00f054a041c83d82e500de0b8c9048b02820f041c172819500de0a645ea865d13aa27c415489ed2b4a56cc02d87af287a24e2154c5f10cf613c49ae89aa820f0b9403782991d7a0aa415682e3020d0ab61b888db274e4cac30f8b3e85530dc446d93a72656187c4f642a585ca01bc14c88af00de0b9417189010cba06545ea82a5122e0aa445f95a5055a244c1e3805b0f5e50f444d42ad922e1ddc3fd85f1121e4d742cf8aca85530b8c1a78d4106fe052c18e42a59d7a041e1ab810685330654172806f20f6298a13fc44b0472173a12ac0cd152d06fe42b80e9a70e4a0202dc5ff00b501be037800f01d256942d089bf0b4223b45728edd15d503a6074800f042656920dcc77d06ae0df40dc81bf06e6439c14684851999) (ReplayFast.packedGroup 6 0x3d340308f5108ee0e0406d8f0312a2037413486b5051a0a1c35f8f551e6a30e404f82911e9501ee08b911880eb11a4a268f3080c301ec03a8ebb001203040788cff00c205f40c08e851b1e405c02790fe80c301847a381031e9a03c467f846901f63cfc1c08f310d8e1cd40598f5504e603ec79f800900ea3aec327864b01823d141c8837b11962fdc0a08e0680c301d475d8091183a014c0788cff017a3d3c079843b01f600241c081111396018470341119e7e3aec7a28391118d03ce00480c102fa06047428d8f028604d205ec0751d760024327864b0182054c5fb8e06812301c403dc3a700eb030407c8c1d0012193c3258bf70a52246a030c00900c203e403a8eba80c3002460e814d00c101d60a580619b1e003c08894c88013002460e80611e9e246c0ad80751b1d002e00581031e9a11947a584692abe3d1a03ac0c1220d002606080f101f233fc75d800903020e22004c0f119fe040c7a680091e8e11a407d8f3f0702036c79886c70e6a0e8c2544009801230847a4400981e233fc0308f4f0016040c7a680751e8e0024232955f1e9500260818f4d08ea03e475d80f119fe01847a783810182320c398872f224e1afc9388d8f00f600241f284db220e381a03dc0f119fe03e40488eba80eb03e475d80f119fe040c7a6846919061cc4893871123ba5494703928d1b1d01860818f4d01b601847a4807b19fe01d407d80f91e7e3aec05e8f4708d201147a9862306161cbc35f8090817b01d421d80fb1e7e0e040818f4d1ea6188c31b833880eb01ec60e8cff07020e7c00580bd018a030c03a8ebb0f963cfc39881031e9a01847a4847507020e2a03ac1b700e9024606d80c124e20e2404e407b801603c407980759d760dbc60e406180ea018467f4075818a002c7a992b11e8e0e040818f4d01b611a403a8f3f01fe03ec60e807b020a3d540489541284a3d2c34987cf0c36424a082c47906a502467a381031e9a11a4005838101b636c42418f4b08e6128a03dcebb0e5e1afc18c836c80eb002c0818f4d012203147a98381055e188c03a84350a52041203ac1490bca0ce42c0863480173d440058f4900c233fc03a8ebb01f2045403d8f4a822b03e460e803906ee040c7a684770702446c07f8f3f01f23074040806702063d3423b838101b60314060846905223d1c79a83a1050e11842d981150e32459c8ae8f870332381c7e48e84822b09941438067048e3fdc0e48f03104e0e7c1868199033a3a1408a8e0680eb020403381031e9a0e0403a81ff06b6307407d83a31e7d01d61bb81031e9a11dc1c0835b183a03ec79f828b050e3d1479a80750e621cbc89387230d7e0e747a5839b08ca549c23784e11d0a381c19f8178873b040c7a680db0186171414892751e06075c70683ed04c20cfc1ce80a0852311a414883a11e8d0d6e03881b701820d6a1bbcf5506ee3cfc07d80ff074f03041ae43778102019c0818f4d08ee0e0406d828d094e1cb43a38af1033a0dda1d1c6231ea5018607a80f10469002e7a8800b00c23d2c1d383a319fe03d41d843a39ea2002c0308f4b074e0e8c60e80fb07633cfc14682871eaa0a4479a43a382063d3423b83a31e7e03fc75d831902ae363a1d1c38100ea1cc41cfd13112a10e760be8e84863301c4060839e80c3040c7a6847701820184398872f22621c8c35f839d1e7e03d407f80fb19fe3aec232927106310e7e8838704873b0e040818f4d05160a1c7a28f35073a33fc1cf8f4712a2308460e439fa51614140348e84873b03c40798c1d1d76055c382915f1b1d01861c081031e9a036c251846519fe03d41c58f3e8017040c7a68f5108ee0e040058cff01e203d40798f3f0716307403081031e9a11dc06d872d15e21c147ea8e8480eb0e04081838b1e99002e0818f4d1ea211dc1c080db0102002c7038063033a1d1c39684a308ca42447a5400b82063d347a884770702036c06280c3017a002c75d80f91736307479f803900ea1aec39a838b971e3d4a0efc15b1b1d01ee60e803902063d3423b83812b51002e04081031e9a3d4423b838101860e2c390800d00c200040058c1d01f63cfc03d8f4b08ca077c229826104d209942d98f031c1a3cd203dc061183a01ec376438b8702040c7a680db018a1cb4251846908ca3d1c7a58d670dda3d3c217815d18390e060818f4d018a10041c08f4f082e102c7a3912b1e910e261b98d8e8703040c7a680c507023d4c20c8d671e8d0e060818f4d1e9210347a943779d0a3f54703437382fa02b4742410381fa040c11a436f8e0a055c8b28d8e86330c64382436da4e2363a1aecebb183a0d6e38281570633441c6c7430586ae366a175c00f138d0b7e3368500802f1e3c00b8c1082df04c4280816e83134ef40c442d9a276079c1be8e711f4109363f080d902e609341a3427b84a6541436892c525a6124c2a590931569091600789f51aae24720d1c6610bae4f0a045c00f00bf017c122808b00de18dc0d18131044e36aa0b5c4930b82116c2af8033003e05aa0d1c08b0ce6068c442405f8346022c037827b05b2017c20f42d9811601bc13d841c848b068c16d408b81160b6412242db85b6229409389a485b7321c09288d885b318dc113868684f708a431b4245834609142a8807704f60b644778aef26122b9a16cc1a3048a154403b808b03ce29a416c8e6b272d)) (q (ReplayFast.packedGroup 6 0x3d4a002c05f08ba1484050851b0a3a3a345df8005002a20c4422822705ca031200ac05f08ba14840508bbf057a3a3428e86370c764a8406d4005a75e017c0508bbf25ae146c28e82bd159a024c06e82c301da18dc31884b7002a0f7c00240ed80be117429080a1177e0b0c28d851d1d1a036c41840a181c6028407640e381c6032c28f40ed80be084c50e40a1a8c203b4290800f01ba1ba442486f306461c2c89c80a081db148c74e40e3a8c2460425d40dd8a5e149429880bc81b72f54062c0110f3a1e04441882504da218205ec08b0c5d02ce02f880705ca220c41288612346214202fc30f00be18dc2a1855f1c76475c2968531016608ac864800f0e160d7a059c05f0c6e12dc296854323ae1a1c2af853100fa540c050c8850fad017e2a1805f01424d741ac855e8143017c2a1883c80bf570c76885f3106255ac76885f30a86157c35e8e3b045209e410d81e70c5a17c4157800f24f6017c84e886909d204c4000809f14d23af43cf409f800636bc6c48da705da369202fc5f30a86157c35e89c9013e1a1c02f81b102dd027e71d81e70a86157c2a8861b0a0219cc38582db000636bc3a48d88813b0d841c740059fba3a8476c8f8d1f5e0014692409181ea08c203dc1c50386025430580d880eb29a440540679aa615d469f406388322eba030c205026d013e0c191b6809715042af8d6710dd0116019801f041d010ead982988083184415586f0807300049528caa802b126434c94ba80271cc43a085b080170d6408d400989320362000c0011e9a00242988eba8003002c00091111839000600580091d7600042978f4f1b22077a005c00b1e8e010401c80d5002a307448d8d6719fe002475d803903423a140d38f511e92005424d87590082381c270804b1e9630740a68d8f034a3d1400980c70086035403180e301023d4c0228f451d0a04c42ec8c55254611841f685b312863cd200ac0091d760104703800b1e8e1b2c7a7800f0029012e232884e80730104703801300163d1c67f80091d76000401c8f4f1236053c60e8d8f225a3d4c200842f009633e47a2404b9e92136c008804300c6038c040819b00963d444018f550d521b3c89383ea80973d240718081008a1b247a58465212d01167aa86a90c3a080201cc00100163d1c0208e07007230740a6800d1b1d010600491cd1d7500de08694c8802b053c00a401380163d1c11a800128ee3cfc7a9862300123aec3658f4f213a475c12d400b801610647a9400b99fe11a40228013006e002c020808f1e960e641e1800f005200643d481330252363a020cc1d08d201140048ebb0086446a005c013183a33fc389800a806f004c60e8f3f19fe0e7c23486c10e4a1cc43a79275016609841328f031eaa3cd40eb887f054e09647a585b31711004e67f8469008a00dc00c801b00a2013c7818d8f1ea6155c020804b1e7e49d437386c10026546a025c469008a002475d804300c2012c7a48711086a0f242648f4e80833d4c2ab8469008a002475d800128ee010c02586e50e224a1c02083c880c311a402280091d760f6c1cb8c1b078a1aa438688030e2a3d444ad84e12232381a01bc00100fa33fc234804501c63d4c01b82291e06155c0308f550c3a041439891270e221d043ea83c90b623d2427d84351e9d01860048ebb1ea60044000807d006e010c67f82291e06155c0078469008a126c02586e50e224a1c1e48013072e07d47a48129086a363c6e28a46809711a40719248808711e423b8f5510063d42020c013025207d201bcf53001e33fc24d8f3f0c4600dc74281350c6e074c6c740378c4611a407184a90e5e1afc798817f002b04c46c740098002002460e80411c0e054c0a58f4f1b1e00dc01c804f03523d247a38f4d080611d400780ed026a3a1400a8cff02fa01d200ac0411c0e052c6c78009183a013c00081531e9e00e47a381a91e9a00dc7a483970806003c09a8e850216020c23a818f00c6005402580432281012e0208e070296363c0048c1d009e00040a98f4f00723d1c0d48f4d006e3d241cb800f026a3a1408580831ea6018c1148f0300964a1c38687150d4a256c36181cf03a2199426f8644802b3d4c00080a304c2010c1149185002a3c0c79a83bf078207340f940439ea63cfc117862301de09dc41f4015845246147818f350096155c0e6801480833f540048c1d0d6e363c0ac8f4f0002177400d807d086a3d24033843d1e9a11d40768f53080200e47a38e851b1e04240bd818d00ea33fc02091211e890106041925722163cfc13a8f34807310ec0298675045251da006c00f0261002e35d8950801301c40db81571b1e1adc3824001818200240008cff01e20d72000c0611ea2002475d81031e9a11dc1c080db0102002c251872f0e5a1ccc35f86df0082070404e8001008600e40068f03183a08a479f82b1014101060208d8f00123aec06083728083040c7a680611ea2002475d84770702036c020818100ea3d1c03d944d013901ee0818f4d018a11940b48f4a801302446c780f9183a00240a6807b1c0d02460308f5107d23a140cc80090122076406080c3018a1a9c67f808101f2307401c80ff1e7e040c7a680611ea211dc1c0895101ba1ad4145828d050e1afc7a28f551e6a276419d82570b8a098461c8f4a8123030406180c50d4e33fc04080f9183a00e407f8f3f0206) (q (ReplayFast.packedGroup 6 0x2f52011c023028a0cdc0a18023028a05240a187e517aa016c0a6414982b2052403781e7227622f49738a2482b3186c0418bd4828b050c0a4814528ad054e007800481070d8c2ff827a8047050c0a4814528ae050c0a4815300462f5419895a50b362d54041958082a7050c0ac897102a607842cd804f12e505662d081538cf2196c4b64151a68e0d8c29281c501621a82005c1fd0a8646dc0058164829b302c5aa4149801e05144f3814d001e07842d0859b029227844f1866f069105360a2800f13ce053432d89d2829b003c0a2867913cd052600781e10b3618044f14145a6e2003ca1a89a882872c5400789e9255a2ce209ac81d0bce099c7894133985a32042bb8c96820f4f6c12640cb87664c1a043d209032e4b9a042c9c1116e026449e40838422041a040c0830092020404280828103020c0438679001e012419880810f69021e32e8082810b41ec4204081810604840f382050f0a0204042826e8107003c0418081010e032c3b987b11cee20aa043c087010602043af81330f45032e041808101963b043b541339cee1f8a065c1bd0309029eaa08038810f021c7b684ff0202032c0538ec10f61029e7b684ff09d204cc09480a68267020c0408e770ecd032e0438f6d09fe040404180810f56061c3b540c986c6507a043c083010e217c6e88836811f3ae42988e9c811b023404780c901961be203cc0790601046e33c8f212b6504562e595c50b9d00260d38008822326b49568a9e821b1d2ca3c841c821716542cc83388213003c021812902050416acd891482070e0cace959e81ff168412240fb85420a7a07ac2f90ab903ce09492c881e3003c4c8408b866a05ec85d405da3ae4d74258909d28c613fc116805d011503be74f83bb077a239409289b4813f0d5c9d3837f056e027a076c5132451017e2f7805e81c726dc4fd40dd85922f1a054c51d0151036e323828e818f030410440af9e42079c05740c5a40638ea057c1210cf1028654e800f0d09027e171932b244a3c848678485032648fa033c4bd2815017e33693610f7901669ab827f26a901560f682b504e20bf40c0927e808324840a680259bb2106c6e14021804a008474f85a303a500ee01d9547121d00ee2cc859d122500a602a8904802b1acc45140138596487a006c12503110016a2b89e68007004c04f9413013e000c2b080a10026010402c805f272200a405783d1072a003401d8673002a001406e85510c36003c09880c500ce16a439f8715018e10545d98bb90ea62e82063c3db0b56050423e40678aea019c6b68151174d0316199841517662e9c2ba80ee80b3004c04f80030ac2504c0208013013e028406e8015015e0164a09800d00760ccc20a93f9018a15d42b780c702962fd202cc03b00b20f84062c013013e504c007856a80b3004c00782da801b028400a801301ba003402c40afa192177202cd0c90bba19c201dc09f0026504c05080150026037400690c906be004c516800d007601640018561044e02ba02cc01501ba3b3c0ab8c4e807700540098a2d014203745d88d792192177406d40038142004c86485dd0076028404f864f0026191c90680590a8a53cc2a083a50a8e19cc00a800501ba017c33880c50006038c0768bb91742138407785750ade2e9ca508bbc81df2d14599844d15d103b62a8861b0f49038e5d88d7901b705446a540c581ba00542a08013074a031406d927917fd036e0ab81dc818b154406e8013002a027c33980a10a8a53cc3278647241a0164338861b018a055c20a87490751031606e8013002a151c2a080a10a8a53cc33880c50aea15bc063814b17ea528460440c797ba52845e240c5801e15042b5403b813e004c32380a10c9e483402c90c90a8a53cc2a083a500be4e44339801501ba15442ee86710d5a186c06280c7082a00ec39b85b0818f3bb40a88e4c818b30045d9814b17a5028604f855f0c8e1a0429680a081670f8406b40a7a42a48b41dc83328143004c2af800f00be0c844248a2d0ace005431b81bb04f204c416d8333084a268c9568a86813f0054009805f013e029c0598145014221242af81bb0a8a0c6a050c05f013e037400280a7016602840078a690a6a13a41d980c7018a270496e8ae6818f203496e8b2a818b11342698b128167017c00780a70c5e18dc063809f14d204c42e98013002a03144d880b315ad031e6a8939102d503166e98dcd084e2eca059ca6905f619042dc40a780be027c05980a1001e0054009800501ba04c453480c5018e14046bf8309037a3f5489080a702da54cc95040c781261fe40ae8fd51b0214146aa40c5813e003c534813101660054009800501ba2ee42968bb70612024c7ea8505174502ce02f9315013e003c0098a69110a04c42808dce8143248c486844d11dd027e02f8bd481272c4c27c8abe8113003c4d84029a97e158200ac013142a15842b3854500a60f42009c00501ba12c405e84ff0802017c2a8861b001e310c0988015065636b46d48daf1ae642c40f08012802b003c02f8bd514d1001606e805f275e00149ae91d71886284424c82a125ae005430c86e91092518c1428229044e0f2c07180c7035a06cc0d882f117aa20042284015800a475c157935d05421264567800f00be117428880930a3a1a4c4038acd26de0064014802d011204cc05987070436079c11387ad013e) (ReplayFast.packedGroup 6 0x214028808f012a0ce404280890f1a02044ac810b0133176c32f868f0c4a1a340cf82b90c4e0a540b6408980a2023c0288089012b02840bc90ea8113042c1274085928a0214050800f26ce2642042c0f100060ce40408a4f0bb6197c3478f2108fe079c2b08e3b0c9e3ef4524408181020214044800f012a0b6c6a04095819a000c19c800f125e49fc0de88a48113003c0be8990810b003c0408051019a000c33585691d1a13a4a47820525ca4ebca6983b302aa284c15782bf10da0d3416d837d09a605fa040d0ed00a101ee2ca829c80b70ccc0288f6d09d204044d1933f1349014602d8bd500f6014402d407b80f6016c007865d0cf204840f380270766150c19889a300b2229203dc05b001e150c9708331125d016e02d808880eb49b4040405b9aae2382028c0490141013e5878b03098200a458e9371019a13cc00789c705c605ea016c4fd20e900aea1e87ae805300a406f8bd50056569400780030ce6038c2a1806f03ce009c2cd804f076624ec4de8059116100ae0248bd500de079c00780071272266445789bb0e7a0abc15a9521136d00a60058bd500520b543e891df0be21a6c28e80a9025a030c3c74029866e003c003867317aa016cad281031d6656ca005c00b242e00a2005c00b005219ac015800f012900ae015866b0016003c016808500ae01d2005c00b005213ec6f5800b805a01ec71d866b005a01ec001939d0052003c0f38205236e002c1d9820d00a208e42688191054a41bc3f6407b80524ab4335939d0cde091432a9311168100b63358bd5005a00a4007807b012b27744f795b10fcd01ee3358bd500f500b6001800f0cd619bc122939d005a2dec91b80e2805b19ac014800f012a00b440640958cd64e7433782450caa025429f918e812b175400789e70eb6270203dd39d0cde091401482e3198e00b69568b4c8053003c335866f005a091458989cf161600a4595853f22fd00a6014866b005a003c08c89ce80a300240bb402d805a00a4001800f0cde19540038bd505ca079c33c8027041a08e4426859b1e4226da016c0290057191c9704029801e19ac3378655005209149ce89cf26222c72014c6550cf601245ea88352b4a19bc3358297020500762ce90528037191c325928104a61eec6028852803302dc0aa400986c64f6c0e28019279e1a741b48008803343b4003801106c607149a3800f0c9643140568173003600c42f0845f14d201d400c8107260a02ac1eb842513822bb49568ae68033001c07383e70051004600886010eae01ea008c1c500220e1411d81c30136149435040118022150c9708e3b003208a4abf800a80331dd40038011275e28c4122823505ae00640e180b08033029c7684011800e1dd41228011059648046f4836506ce206407c880f0136094410c80392a820252008c0070eea091405f85b3001e0de400880192afe3ebc00e802b046a45040288d25041e0c5c07081c91f1a1db40a3402b83ce075437d92bd0eda25e49618980803b3ebc11b822f1e46450437d8d2504923e3200cc0110eea001c00782d7058a0e1c00c8f232462212c325802b076a08645f7801d005e43bc0518215298a2502015d1cd2b1d0066008800f008a086c13c8d25005a00ac00c820e805b0e1c16280070eea09140b78775000e3fc401c860710062e6c8038e3509c200a2008c0070eea091401683870132086c0e182d70022026c1d781bf0d51026601682d7000e02fc3ba8bd90132028c8a08a2681331dd405f8af3000e003c08281090132202a016c007017e1dd45ec957f005a08dc11791410df600d640e813504c63442016c0bf0eea0424007937d0085001e0038337005a001c00782e5006a2f542a181650c92078c0ed80b5171500d601683630d3a036c9e793db000e14741b480dd01b243640e28176805b001c32a8673006a00b401882bb157500d601a800705ca046c0638b8b17a9031e00382e5227a52f40eb832506ca031a08dc36327c100d60e180070c8e192c01a811b006205cc38e90c50abe0b943c181651589046e01a800705ca082c32383d10abd00d600382e5041607f40e1911f0c8e192c007855f079604c401a836317de0544292945904b100d6188817529aa00d206dd3d30d3d031e06d86a0812b125451a4007800e2f5403781e70f361974007811a800f310c04a8007031e19cc6334007812a197433c867303c254840034095812a18045ea4095812a19bc34e8363023e2f5204ac60b0cde02540c98e7d0c721abc03d818d0726087403740958c1602541b18a5327b6031c09741938c0207840c7c7910199063616082d10a3a204a099c8a7024e26d2023c047026506260d2946a830f2ad40fc8f6e82d74ab40bf40eba6564894242835705c60df41bf8f21219e03ac0c9816a830b003c4eb8d571205023e194808e830724fc0dc41818b4e56920bfc00f132605f617186b305f505ee334814112b905e6323877082df06fc1ee409f80f219c41938427081a49e45d840818102027a0b6c0812a6905ae040923e82d302048ca415d81021aaa0adc54b0c1e0bbc24684870e3d005e28d801682b3164c1dd829a829b3144261825e828b06f447f40238286008c0a2814d16be4dc419c414d8286008c0a28003019a4dc40a9414980de079c79089e0828b051419c8003019905160a29075166a13b45884145852e)))) (q (q (ReplayFast.packedGroup 6 0xa43954033809205c2013c053066e01bc0f380590a8600cc32b800f0cf219ec01383b309f600ea02ccc9b006700cc83a405380920bac007804925ee2752022c653180a0eb405c403b936a22a402c8932806700a40078be6804b0ee4025401389d6012a006c1bd00190026004801280333a34290801880431c3ca6485432921006600c80211d1a19ac04984ff009600940dd941305e9009600c80210eea08ac2b3402180321dd47468c3d012613fc025800f0a5e504c3858769013e014c11594d2803319ac8758e8d012613fc00c8e8b0ed201fc31b40199d1a13fc1e78e8d26e6024c27f804b003219ac0078021228206ec17a93c70b0a007c022809101450086746800f02621dd49b985d32a0219ac34f809309fe012c00c800500760bd437693c7013255dc0198031008a0dac12c8173012a026c012822d004100ee00c800f1d1a04c43ba8c3d26e619ac34f809309fe012c089823d045a4284115822500c6026c01090851f8a163c067803b0142021404740a1884a377c473409b801e04c43f584251261018e04987750cd61a7c08990a11d1a13fc115822d001e04c461e9373009600649f3830300c60cf401080cf0fd6225c44985de8133125c18940938a5a3a3200cce8d0032024c1158774812714b404940959d3e03bc0e9914f0b4644043b19044812713fc04987690c1644ac42484ff01261da43058c3d001e0fdc993912b00964b3401284ff0096003c74f80ef03a614bc2d186c4812713fc025825d040a006600c82cd1d1a006427f80930a424dcc297852d0cd61a7c04a84970cd61a7c00781310096448404f4095a6e6003c8ff804b01f619ac06c836b06260254140814d0b864b841e7809303750256025804d1a9a06ea01dc03b009501fe03f8093845a1dd203fc4ff079e06ec025401980320a0a00bc51d002d018e2e293e880333a3427f804b0a424dcc296911100320f3c0dd88230ed1006633594ff003208c2012c02500fe018c5da4025804a2eea047c8ab016622c2042ce9f03a615aca1f87ea8103232c0078d57132901c6a318184808319a418f402d8be21a6a011cca1009500760f680f4800f0ef40254005800a0204003937d00dd0016002800f02a6010400e8997010a0104002800f003a265c092802d26b2251a00ec07100820074025815328c6008c0078d5706ae023a038c04102a6355c00e804b09fe008c00789e5096217dc05e4041805a054c00788ad11320104485800326ce241a020c01d0046012ca3189090cbe001418288cc805b054c020801d009628444859463121200b4483859511d21b8c4784041801e001400e804b1422518c0118d57132e278c93689e4805b13fc1028f24803b00740078041005a279a020c00f036a0074200802d01264b2c589401d80e2025448480050082100447f84f3060e0f8404c890700060074485409980e223fc04a890907c2166406b409580821bca038cd57010101060208071012a06f447892ad010102560208071010200140b54071800a051453040418102001c007813109d20254580815f02c604e403884d3076610846c1853300810256040800709d216fa047d2ef13c502160028a6b02fe04ac97387612596079c1d984e91875001e092812911e100160028007066e023a003c085012a023c00781810096001c0f080270242150c1d983cb03ce045411c826b1e42188c45688171371001e003837102850256007893711324bd44b3408f8092003c0a44085812a023c00280491aae241a002c00f010a001204ac08f012a0214a2b4095811e001c1978142811f003c04289e513ce012400189e0810b021404094171601021604080851aae23c2042c06d0096327c5708081801e22b44e28cd513a5016e00789f080a3165407f404b801e0144025833300b64aa4088404b809605f4040804b00b603aa040c04b01020214a0b8c84810b504c028408180b6505c54f404b80a2016c4d68081136628ac305850700961bca040c333134a26a4033c5131e7501961aa82d880b7019c04280650cbe016c040856900a204fcac5813d262d0216032805b010215a40428339027a4bbc1a6847f011e08e4156806500b649b4524408f80ce020402d8569027a0ce41a1864f25c2028408592c3269a189a042c05b00ce02042b482cf259a04ec24691b3040501960408065001e26ca032c081011d016e02d8081001e26cc1718085149e199c03280a100ce025419c930b102a35042638aa6812b003c4d98f2103ce2994ac48a1e810b016c04088e300ca028402d808104aa04044d9938d154d0196a47806680b7019402d80850672003c936899080cb021404a810b0672176c32f806704c20ae403280750131016e02d809580ce523c050405b80a23db427480850672016c199809515162a1c46b84c125e50256076877f1535021604a80510cbe019c040813f259a0b3c09d85d3010a03dc5fd409580a2197c0338081027e04ec53285d3010b11fc3474067810a000c19c80670102003c93689b3011f355c471408581420204042894f0142021403380899a820d5c779814b06fd0216033800f010226cc49780850672042c14e4085801e02044d98379038e43cc2e993a90c61019e04281010112269403380a10202268c0288f6d09d24cfc1994067810a04040448051134a3db427490eb0c8e157c03383328113) (ReplayFast.packedGroup 6 0x24007802b004e42ec89d81ed020d00ae00b8044801300140078063011e020c0048073016e02fc02c8099005200ac082943f0232009a015c0c90056024204cc4c1089a468c9ee87cd0a220244082886b2151023e04180170179020e036800f1aae039a039c00f011d00eea0f8104801301cc004809b0052005c04c8005089a1f34082866f29fe009c88085d30d362914070400980120014014803b089a002c2e991010eb602aa005c00b0d3603ac9fe403b802e00ec063407384c2005c00780ad00e6020c02440ad8136003c05980050016025425f80cb01764e5c013408f8166023c97a8094815704240134087801e01cc6a080ed0112049203ad5050da2124c03a85e1003e116a03ac25306860bcc1a380c102e501a6007806880d7003c0398d57017a021403a809080c3115c0134043819e1544030810500861b8c0584061819e01bc1bc832d000a0a24903802880af0094265403b801e039c002803b00ae009a01dc2e30076018490480be80c300ec1df80051e4207b40248029089a508ca16861d220100ee1718005001e014c0bf803b01b6015479082fb0092041c0f381ef024600a4ac4853b089a48141498239076e11b4140405780a23c840f380450052015c06d844d0f9a047a02bc2e3097e050a028c00f01de003c071404980ae0114013805101fe012407b92c880a3014405f80db01ae4844043809a80a301ac0308051027d01ae05b938d015d01460f481ef03ce16cc030810500a24c2c37182b3076e014c01d800505ce057437b82472646025407481fa80c31cec03585ff08961444002814723f2025202bc00f008a009c066800501da09040bf4045800a031402b80eb0089015e0078543001606bc04880ed019a03740308057184e02aa022c149018a002c00280ad01760114065c08f02560252022c543008a501c09b40bb8a860bec17e82e103ce011422b80cb012902b60a4800f0a86002c0d780570176031c05e80ff184e02b205dc00f0a86002c0d780bb0d3e0d3485480b725ea02ba05dc057000a150c28885230a12112c05d823926fe035c05b80af02021f6c3b04149801e039a062c00f018a039a0a3d1f90a1a059c0294145801e505c05a4143998e047a09fd2c3020904f600780b4827338ec01340a3814604e499580cc823f1ba4082411d8026438a036c06d001e018c09e8d4081c73504071406d80da4aa4194800f027a04c407ecdaf023a368ca3c8da5023e012c5d58da901fa1e5208ec11d023636a47b28da4827b003c09e80f10a5e3db209ec13d06524aa400c800f0f3e15ac32f8eb9071a0b7498b413d801e03c209cc0c70bae028a092c093024a021209ace2f02963b4a073c0e70169037e28082df0d05018e06f80b119aa018a073c063037a04d407380e2826b005c049877d037a018a073c01124fe01ba008c06300e602cc008871b016900460028069019e01cc059806302ce02c400593fb101a1364073806900e602cc008800b031a0e3c1a691ca80971034025412f881e012a096c41b00950486213804a823f1054025411d8832012a08dc4070095045627c804a822713cc025410f87c2012a086c5a30095020e00b808282170e1c0c4404f809e2c7a039c10b004e033c039802900d2005c0718005021a04142ea87c0821b033c0398029000a11340858027267601a40398029019e001473e8a4501bd042e08480cf00d2005c0718073005203ee2ea875b000901ce03485ff00c2041400b80e3004e03ec9854069821a038c08785d300d2042c039950480d3037c059810d01c6024c03480b506aa044699b8004821f04340718069016a4cac049410d821e00140498111005204342ed81050db2112c99c80de8223024c00281a301bd043e2e9810d800a024c95580de821700a45df80270a76042c11c8005240a033a085c017004e14ec049807306860b843318645000a12fc05840c98c02032207ac00f00c50366032808e813b0eec025407f821a012a016d2ad00fd005e00c8017001e033c05f92f501b5005e00b800b00320014014844d01ea00b49fe869a805b00640028029089a000c99d8026802f17c4005802d025a043c00b4077819e07b406b4073859e01dc039820303e218da03bc2cf0006009c103823904a600a431885d3286101a600281e50096000c0138d5b05a60a8ca848203095e12dc03b83cf054e03640e1838f013a01a41a08187264217bc08285990edd0426a7f8104804f009c08e4107804e0d2a082c0270489040e01389f88203009c15240ff804e4bc207dc0272b6103de01381aa80ef009c03b40f5804e4e72078c02714d103be013819081db009c3f640eb804e4e82073c0270f8503860138a2e81bf009c4ee40dd804e282a06dc02715cd035e0138962819f009c4e040cd804e2942063c02715f9030e0138820817f009c47740bd804e249a05bc027113902d6013899e8167009c4c640b1804e273a057c02712d502b601389808157009c4a440a9804e260a053c0271509028e0138afe8143009c51f409f804e2cc204dc027144102660138a3c812b009c5144093804e27fa048c02711a5023e01388c2810b009c495407f804e25ba037c0271279018e01388b680b3009c4824053804e23ea024c027165900ee0138832806716640254029804e248c0078d571019009e01980290cae02bc0134029a0ea)) (q (ReplayFast.packedGroup 6 0x2fec55a808700e9000601c800f001600046a08009006600844e8893300e201ec017403380ca27c4936802e804300246a0800b00421654017c08513ee00bc03440219a820024005802109de277c02c803300e500860408ddd0d6e3994010814113be0164019c07b1269002e0078d410012002c038893328be2742005c001001e3504004800b00b60194a2f8938801704540054021828201ca000c00f006600840008d4100720214017d3a7056a49b449d40219a82002400fc9d1003b48544ef40019a82002400089df023a2742000cd410072011c00f804d093646dc71d8097005e0aa403f801d00024c9c010401f9a8200e4023801f00960136a0a880c809700242a1809702b63c3a023cd410012018c0388005800a01ca01ccd410012003c4fe89cd000a276a019c073242a01c2014c03b11ed009601281152459004600780290022176c2e9806726ba00a400885db00ce000c03285e3101a15a434485d30066023c317863100ba0b1c01c80351ece1a2c0c1810b010604c4338402986ae00442ed85d3001e4d3c02a802913b5004604480530aee197c008868b062a011c273807280230224171865f063a01cc00884dd0d2100460088539236901260038048808f01cc25e80708023178c2ed85690d12174c044804b00de01dc318862f058e00e401a80530ae215dc026808f00ba011c82b868b0306020c00884d71c15017624483d907f20eac2e44053811201cc1718040809b4d74037404b8112176c2f180030232018201ed2812a0a396c12980990c9e1eea000c07d000100e61168000806b08840004031844e0002017c22b0001009e01d8894803b00740258121176100765dd812f1b9500460d2806a801b4ab40394001801a02040088027000600040079543223e177400e80d3059e2062008c0010bba045c018802f223e035406991cd22421adc0488fd50022017403c82190c2e0f741a280390116525a008c0530003009c036800d0102002400082ff07fa024c0088c4a800301b4000800f0262002401e83d3010e026a000c00d001e027c004879f00da020401a8001014200240518e2a806b013400783b5043e088c01a827d0fd5028e7e980870136052c76740a18ad6043c2bb932b00e5027e007800d0262020407e406d801e00340988081001203f400ac79f06ae00540938070803300ec47a401580da0052004c0190011017e02f8008813701b48bd409980da51aa04bd413001102560368194812701b44474091987a0022047c2430011022e03685fc810f01b4a3d4085a8c60022041c06d2509020627f800880fb19fc00440798cda002203bc06d14e501ce036808080e301b40bf406f80da29d2035c06d06e901a6036899a80cf01b44ce406580da2662031c06d134101860368a7e80bb1a0c004405980e2002202ac03b11f1014601d88f2803f003c036801f00460d5c040800580ce0012011c06d06ae05fa00fc06d004604c402880370d120154890947b111e45ec03c822d009a08ac112807d0f2a007c1fb805900ba37646de811b1b8d01760938be880b3353c7108ccb1c0a383c72381270396001c0fb4055826200dc6d98127022222aa028c00909fe1bcc01b8689008604c40028051024e4cdc455405180da008c6ec8db31bae025c4478c8d09de364c6ed8571030900de01d88a88047003c01180510262062a011c05500b2003c0288c5302ae286c6d480370046441c06a932707ed016684e800880ab47347694051801e01440298135026236a2029c009213a550a028c00901f242748e694fd00fa1e547178da9003e3f940a78fff00a23fb406f83fa80a3046c80040498026432a01dc009003200ec022c00f13a20b8c3cf82fa80870174004403b80da221c0bf402d800e134a015c1590b5900a666a88b4804f141c004401d805e0ba41194011a8f23d947e8812d1fad0036343800980da0034028801105ee00240768d4080130024008943b00510026014801103ce002400e802703da00b200ec0d1003900260048011010e00ac06c8084805700440048087003a00a4095920924224b24321809b07664e5c0304029801200ac0f380290022014c00e800d00d602bc02a813880573c8400840298022014c04a834f011647a2008c0f5027a003c008886500dd002e003800a803b0024014800d014600a400e814500520034a0a8029014e021401580a10e4e02a490880688057029c03580a9056a085c11c92f521525084049401d813e50540bf400d8086003c00b803b01620034057808700560252006c03b001e02c40018027001a007201dc00f0076018a021c00f016a05fc01dc0f3001b003c006817d016900ae00b8065013d00360068003004e0efc015800f01e2033c001802700ee0bf2006c02b001e02bc029800d016100ae0078017010e0044015809f012a210c029402b8006009c50880068017043456c4009811e00ec01580290086009c0048005089a44042e9800a8013003c06780450011010e004800f0086033c022c745017d010e01480fb021100ee015806d0012010c01d90bb001e041a01dc043000a00a4004823f1c5a52d41a6803b210616f406180cd089e0d44740927f03d61642021c00f016a00241968103203500ee2e985d5007500ae015800f002200ac0368261002e0122015c06d008a00240078017016a010c0158026808b) (q (ReplayFast.packedGroup 4 0x445c2e981ed0276009a008c00300a2004401288ea80230144001812b022a4b2a006c56b25910026038800d000500160048013000a01240084005803601c40008017000a2c3200dc009002600560018129022a00b2008c001002e01c400280448013000400b800b0006002400a801d0036004200ecb43000a01ca00dc1290cce0b8c25e814102c2057c86f804109c6139407283e302d244c45c0803f099d005600080170036001402784ef168500260058009022a044c581400980160024008c071000a013a004c001002e002c0048b43000a01cc004c667097a050408784e4800b004499540038002000c0098005006e00ac00a812702660024455401589a600da009c0430001002e0018000801312f400980568003003c00080090f3e002c000812900e200540a58ef2802b0004005812900e20dfc00580010252008a005c00b0002002400a401b80e213bc039400b801200043cf81110002270c09388aa800b045408989c28003003c6a0800900022034002801f0cc6002c7b589cc801748540078d41001200044068005003e198c7b589da800b002c00e800b06ae0012005c02313a100060048001001e350401b92151312277c039885b115500060008009011a002c15f80350062025401e801b0c9e301405c90910149002e00082530012) (ReplayFast.packedGroup 1 0x13001e002c0088003000200ec0038760800300040088003000a002400c824b0019002600880090006017c00a8017008a2394014809d2656)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35690 : (runProg 6 (evenMask 217) (s35690,get4 s35690 0) p35690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4480 u107 107),(R (R Z7761 u28 28) u116 116),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),Z5509,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,Z6787,Z1818,Z1818⟩,⟨Z2862,(R Z7205 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4712,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5648,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z6867 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7314,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5023 u78 78) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1317,(R (R (R Z5753 u106 106) u107 107) u109 109),Z1317,Z1317⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6962,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3547,(R Z7488 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z663,Z5310,Z663,Z663⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6713,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,Z7079,Z2656,Z2656⟩,⟨(R Z4116 u78 78),Z7637,(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4545 u102 102),Z7782,(R u65 Z24 65)⟩,⟨(R u84 Z1001 84),(R Z5540 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z6810,Z1834,Z1834⟩,⟨Z2888,Z7243,Z2888,Z2888⟩⟩,⟨⟨Z271,(R Z4938 u78 78),Z271,Z271⟩,⟨(R u71 Z1165 71),(R Z5668 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,Z6888,Z2042,Z2042⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7360 u28 28) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z440,(R Z5051 u78 78),Z440,Z440⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),(R Z5779 u106 106),(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨(R u112 (R u110 Z2481 110) 112),(R Z6996 u28 28),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3661,(R Z7525 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z733 71),Z5351,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z6731,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z7128 u28 28),Z2677,Z2677⟩,⟨Z4260,Z7673,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4599 u107 107),(R Z7810 u116 116),(R u1 Z40 1)⟩,⟨Z1038,(R Z5588 u106 106),Z1038,Z1038⟩,⟨Z1866,Z6830,Z1866,Z1866⟩,⟨(R u57 Z2946 57),(R Z7263 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4976 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5686 u109 109),Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z6905,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z7428,Z3375,Z3375⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z5233,(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨Z1490,(R Z5805 u107 107),Z1490,Z1490⟩,⟨(R u121 Z2535 121),Z7041,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3795,Z7579,Z3795,Z3795⟩⟩,⟨⟨(R Z782 u48 48),(R Z5371 u102 102),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1730,Z6749,Z1730,Z1730⟩,⟨Z2757,Z7149,Z2757,Z2757⟩,⟨Z4306,Z7718,Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4644 u109 109),Z7836,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5617 u107 107) u109 109),Z1076,Z1076⟩,⟨(R Z1923 u109 109),Z6850,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z3030 57),Z7282,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5000 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R (R Z5709 u102 102) u106 106) u109 109),Z1235,Z1235⟩,⟨Z2207,Z6928,Z2207,Z2207⟩,⟨Z3488,(R Z7459 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),(R Z5263 u102 102),(R (R (R u12 Z570 12) u28 28) u140 140),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨Z1582,(R Z5837 u109 109),Z1582,Z1582⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7059,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R Z4072 u78 78),Z7606,(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5391 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z6765,Z1773,Z1773⟩,⟨Z2833,(R Z7172 u116 116),Z2833,Z2833⟩,⟨(R Z4430 u106 106),(R Z7741 u28 28),(R Z4430 u106 106),(R Z4430 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4500,(R (R Z7768 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),Z5516,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,Z6792,Z1822,Z1822⟩,⟨Z2866,Z7218,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4724,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5654 u102 102) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6871,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3211,Z7326,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5031 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5758 u106 106) u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6973,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3610,(R Z7502 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5331 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1649,Z6717,Z1649,Z1649⟩,⟨(R Z2660 u116 116),(R Z7085 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4200,(R Z7646 u28 28),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4556 u106 106) u107 107),Z7787,(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),(R Z5549 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1838,Z6814,Z1838,Z1838⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7249 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4942 u78 78) u106 106),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1172 71),(R (R Z5672 u107 107) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2056 u48 48),Z6892,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z456 12),(R Z5055 u78 78),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1438 84),(R Z5783 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 Z2487 112),Z7003,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3668,(R Z7537 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z742 71),(R Z5355 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z6737,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2688 u20 20),(R Z7132 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4272 u102 102),(R Z7688 u28 28),(R Z4272 u102 102),(R Z4272 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4608 u107 107),Z7818,(R u1 Z44 1)⟩,⟨Z1047,Z5594,Z1047,Z1047⟩,⟨(R Z1870 u116 116),Z6835,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2956 121),Z7268,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4981 u78 78) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1217,Z5696,Z1217,Z1217⟩,⟨Z2151,Z6911,Z2151,Z2151⟩,⟨Z3382,Z7443,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5245,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5809 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z7045,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3821,(R Z7590 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z811,(R Z5377 u106 106),Z811,Z811⟩,⟨Z1738,Z6753,Z1738,Z1738⟩,⟨(R (R Z2766 u118 118) u125 125),Z7154,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4380 u102 102),Z7722,(R Z4380 u102 102),(R Z4380 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4680,(R Z7848 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5624 u107 107),Z1088,Z1088⟩,⟨Z1937,(R Z6854 u116 116),Z1937,Z1937⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7293,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5004 u78 78) u102 102) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5720 u102 102) u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2242,Z6938,Z2242,Z2242⟩,⟨Z3498,Z7464,Z3498,Z3498⟩⟩,⟨⟨Z620,(R Z5272 u106 106),Z620,Z620⟩,⟨Z1594,Z5857,Z1594,Z1594⟩,⟨Z2613,Z7063,Z2613,Z2613⟩,⟨(R (R Z4080 u78 78) u102 102),Z7618,(R (R Z4080 u78 78) u102 102),(R (R Z4080 u78 78) u102 102)⟩⟩,⟨⟨Z873,(R Z5396 u109 109),Z873,Z873⟩,⟨Z1789,(R Z6769 u28 28),Z1789,Z1789⟩,⟨Z2849,Z7182,Z2849,Z2849⟩,⟨Z4450,(R (R Z7746 u28 28) u116 116),Z4450,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4508,Z7772,(R u1 Z15 1)⟩,⟨Z917,(R Z5523 u107 107),Z917,Z917⟩,⟨Z1826,Z6797,Z1826,Z1826⟩,⟨Z2873,Z7223,Z2873,Z2873⟩⟩,⟨⟨Z247,(R Z4921 u78 78),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5659 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z6876 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7337,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5043 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1353 27),(R (R Z5765 u106 106) u109 109),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2401,(R Z6982 u28 28),Z2401,Z2401⟩,⟨Z3635,(R Z7510 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z713 7),Z5340,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1657 u128 128),(R Z6721 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2664 u116 116),Z7101,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4216 u106 106),Z7653,(R Z4216 u106 106),(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4578 u106 106),Z7795,(R u65 Z32 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5558 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1849,Z6818,Z1849,Z1849⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7253 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4947 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1184,(R Z5677 u107 107),Z1184,Z1184⟩,⟨(R u112 Z2073 112),Z6896,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3327,(R Z7375 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z5197 u102 102),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1464,(R Z5788 u106 106),Z1464,Z1464⟩,⟨(R u112 (R u110 Z2495 110) 112),Z7022,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3691,Z7552,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z749 71),Z5361,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z6741,Z1706,Z1706⟩,⟨(R Z2692 u20 20),Z7139,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4283 u109 109),(R Z7696 u28 28),(R Z4283 u109 109),(R Z4283 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4616 u107 107),(R Z7825 u116 116),(R u65 Z64 65)⟩,⟨Z1056,(R Z5606 u102 102),Z1056,Z1056⟩,⟨Z1893,(R Z6842 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4988 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,Z5700,Z1222,Z1222⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6920,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3388,(R Z7447 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z551 12),(R Z5250 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1555,(R Z5815 u107 107),Z1555,Z1555⟩,⟨Z2560,Z7049,Z2560,Z2560⟩,⟨Z3854,(R Z7594 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z821 1),(R Z5381 u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6757,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2771 u125 125),Z7160,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4400,(R Z7733 u28 28),Z4400,Z4400⟩⟩⟩,⟨⟨⟨Z141,Z4690,Z141,Z141⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5638,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1977,Z6858,Z1977,Z1977⟩,⟨(R (R Z3069 u91 91) u107 107),Z7298,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5013 u78 78) u106 106) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5738 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6942,Z2250,Z2250⟩,⟨Z3506,(R Z7472 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z637,(R Z5286 u109 109),Z637,Z637⟩,⟨(R Z1602 u91 91),Z5862,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2620,Z7071,Z2620,Z2620⟩,⟨(R (R Z4088 u78 78) u107 107),Z7622,(R (R Z4088 u78 78) u107 107),(R (R Z4088 u78 78) u107 107)⟩⟩,⟨⟨(R Z885 u20 20),Z5407,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1794,Z6774,Z1794,Z1794⟩,⟨Z2853,Z7193,Z2853,Z2853⟩,⟨Z4462,(R (R Z7752 u28 28) u116 116),Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4532 u102 102),Z7777,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),Z5528,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1830,Z6806,Z1830,Z1830⟩,⟨Z2877,Z7232,Z2877,Z2877⟩⟩,⟨⟨Z267,(R (R Z4929 u78 78) u109 109),Z267,Z267⟩,⟨(R u7 Z1149 7),(R (R Z5663 u106 106) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6884,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,(R Z7354 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z428 65),(R Z5047 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),(R Z5775 u106 106),(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨Z2427,(R Z6990 u116 116),Z2427,Z2427⟩,⟨Z3645,Z7518,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),Z5346,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z6725,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z7112,Z2669,Z2669⟩,⟨Z4240,Z7659,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4584 u106 106),(R Z7801 u116 116),(R u1 Z36 1)⟩,⟨Z1023,Z5580,Z1023,Z1023⟩,⟨Z1857,Z6823,Z1857,Z1857⟩,⟨(R u57 Z2939 57),Z7258,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4951 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5682 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2079 u102 102),Z6900,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3357,Z7405,Z3357,Z3357⟩⟩,⟨⟨Z493,Z5202,Z493,Z493⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5795 u107 107) u109 109),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),Z7037,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,Z7571,Z3754,Z3754⟩⟩,⟨⟨Z761,(R (R Z5365 u102 102) u109 109),Z761,Z761⟩,⟨Z1723,Z6745,Z1723,Z1723⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7145,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4294,(R Z7703 u116 116),Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4632 u109 109),Z7831,(R u65 Z68 65)⟩,⟨Z1072,(R Z5612 u106 106),Z1072,Z1072⟩,⟨Z1909,(R (R Z6846 u28 28) u116 116),Z1909,Z1909⟩,⟨(R u57 Z3020 57),Z7278,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4992 u78 78) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1226 84),Z5704,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2196,Z6924,Z2196,Z2196⟩,⟨Z3446,(R (R Z7451 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z559 12),Z5257,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1563,(R Z5830 u109 109),Z1563,Z1563⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7055,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4056 u78 78),Z7599,(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5386 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6761,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2828,(R Z7165 u116 116),Z2828,Z2828⟩,⟨Z4416,(R Z7737 u28 28),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4702,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,Z5642,Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z6863,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7302,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5018 u78 78) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5745 u102 102),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u12 Z2257 12),Z6953,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3522,(R Z7477 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z651 u109 109),Z5301,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1606,Z5868,Z1606,Z1606⟩,⟨(R Z2635 u179 179),Z7075,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R Z4102 u78 78),Z7631,(R Z4102 u78 78),(R Z4102 u78 78)⟩⟩,⟨⟨(R u84 Z891 84),Z5413,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1814,Z6782,Z1814,Z1814⟩,⟨Z2857,Z7198,Z2857,Z2857⟩,⟨(R Z4472 u102 102),(R Z7756 u28 28),(R Z4472 u102 102),(R Z4472 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4490,(R (R Z7764 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),(R Z5511 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z6788,Z1819,Z1819⟩,⟨Z2863,Z7209,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4716,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5650,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z6868,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7320,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5024 u78 78) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,(R (R Z5755 u106 106) u107 107),Z1322,Z1322⟩,⟨Z2308,Z6965,Z2308,Z2308⟩,⟨Z3550,(R Z7491 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5312,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1637,Z6714,Z1637,Z1637⟩,⟨Z2657,(R Z7080 u116 116),Z2657,Z2657⟩,⟨(R Z4120 u78 78),Z7639,(R Z4120 u78 78),(R Z4120 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4546 u102 102),Z7783,(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R (R Z5542 u106 106) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1835,Z6811,Z1835,Z1835⟩,⟨Z2897,Z7244,Z2897,Z2897⟩⟩,⟨⟨(R Z294 u78 78),(R Z4939 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5669 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u48 48),Z6889,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3263 u125 125),(R Z7361 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z446,(R Z5052 u78 78),Z446,Z446⟩,⟨(R u84 Z1431 84),(R Z5780 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u112 (R u110 Z2482 110) 112),(R Z6997 u28 28),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3663,(R (R Z7529 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),(R Z5352 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z6732,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2678,(R Z7129 u28 28),Z2678,Z2678⟩,⟨Z4263,Z7674,Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4600 u107 107),(R Z7813 u116 116),(R u1 Z41 1)⟩,⟨Z1041,(R Z5589 u107 107),Z1041,Z1041⟩,⟨(R Z1867 u116 116),Z6832,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2947 57),Z7265,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4977 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5693,Z1212,Z1212⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z6906,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3376,Z7435,Z3376,Z3376⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5234,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5806 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z7042,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3799,Z7582,Z3799,Z3799⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z5373 u106 106) u107 107),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1734,Z6750,Z1734,Z1734⟩,⟨Z2758,(R Z7150 u116 116),Z2758,Z2758⟩,⟨Z4308,Z7719,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4648 u109 109),(R Z7842 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5619 u107 107),Z1077,Z1077⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7285 u116 116),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5001 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5712 u102 102) u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2212 u171 171),(R Z6930 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3489,Z7460,Z3489,Z3489⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z5266 u102 102),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨Z1583,Z5854,Z1583,Z1583⟩,⟨(R (R Z2610 u116 116) u122 122),Z7060,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R Z4074 u78 78),Z7608,(R Z4074 u78 78),(R Z4074 u78 78)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5392 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z6766,Z1782,Z1782⟩,⟨Z2836,Z7173,Z2836,Z2836⟩,⟨(R Z4431 u106 106),(R Z7742 u28 28),(R Z4431 u106 106),(R Z4431 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4502,Z7769,(R u1 Z11 1)⟩,⟨(R u84 Z906 84),Z5519,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1823,Z6793,Z1823,Z1823⟩,⟨Z2868,Z7220,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4726,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5655 u102 102) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z6872 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,Z7332,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5033 u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5759 u106 106) u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6976,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z7503,Z3613,Z3613⟩⟩,⟨⟨Z705,Z5335,Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),Z6718,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),Z7089,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4204,(R Z7648 u28 28),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4559 u106 106) u109 109),(R Z7789 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),(R Z5550 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1845,Z6815,Z1845,Z1845⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7250 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4943 u78 78) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z5674 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2061 112),Z6893,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3321,(R Z7368 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z459,(R Z5056 u78 78),Z459,Z459⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5784 u106 106),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u112 Z2489 112),Z7005,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3670,Z7538,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z745 71),Z5357,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z6738 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2689 u20 20),(R Z7133 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4275 u106 106),(R Z7691 u28 28),(R Z4275 u106 106),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4610 u107 107),(R Z7821 u116 116),(R u1 Z45 1)⟩,⟨Z1049,Z5595,Z1049,Z1049⟩,⟨Z1871,(R Z6839 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z7270 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4982 u78 78) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1219 84),Z5697,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6912,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3384,(R Z7444 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z547 12),Z5246,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1499 u125 125),(R Z5810 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2550 121),Z7046,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3823,(R Z7591 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),(R Z5378 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R Z6754 u28 28),Z1741,Z1741⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7156 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4384 u106 106),Z7723,(R Z4384 u106 106),(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4682,(R Z7851 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5626 u109 109),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6855,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3045 121),Z7295,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5006 u78 78) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R (R Z5722 u102 102) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,Z6939,Z2244,Z2244⟩,⟨Z3500,(R Z7466 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z621,(R Z5275 u106 106),Z621,Z621⟩,⟨Z1595,Z5858,Z1595,Z1595⟩,⟨Z2617,Z7064,Z2617,Z2617⟩,⟨(R (R Z4083 u78 78) u106 106),Z7619,(R (R Z4083 u78 78) u106 106),(R (R Z4083 u78 78) u106 106)⟩⟩,⟨⟨Z881,Z5403,Z881,Z881⟩,⟨Z1790,Z6770,Z1790,Z1790⟩,⟨Z2850,Z7185,Z2850,Z2850⟩,⟨Z4452,(R Z7748 u28 28),Z4452,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4510,(R Z7774 u116 116),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z5524 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,Z6799,Z1827,Z1827⟩,⟨Z2874,(R Z7225 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z261,(R (R Z4926 u78 78) u102 102),Z261,Z261⟩,⟨(R u7 Z1145 7),(R Z5660 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z6879 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3254,Z7344,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z422 65),(R Z5044 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1355 27),(R (R Z5766 u106 106) u109 109),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2413,Z6983,Z2413,Z2413⟩,⟨Z3641,(R Z7512 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R Z5342 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6722,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2665,Z7102,Z2665,Z2665⟩,⟨(R Z4220 u107 107),Z7654,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4581 u106 106),(R Z7796 u116 116),(R u65 Z33 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5575,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1851,(R Z6819 u28 28),Z1851,Z1851⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7254 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4948 u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1191,(R Z5678 u107 107),Z1191,Z1191⟩,⟨(R u112 Z2074 112),Z6897,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3351,Z7377,Z3351,Z3351⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5198 u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5791 u107 107) u109 109),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u112 Z2498 112),Z7023,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3692,(R Z7555 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u71 Z751 71),Z5362,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,⟨Z2719,Z7140,Z2719,Z2719⟩,⟨(R Z4284 u109 109),Z7698,(R Z4284 u109 109),(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4618 u107 107),(R Z7828 u116 116),(R u65 Z65 65)⟩,⟨Z1058,(R Z5607 u102 102),Z1058,Z1058⟩,⟨Z1894,(R Z6843 u28 28),Z1894,Z1894⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7275,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4989 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z5701,Z1223,Z1223⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6921,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7448 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z553 12),Z5252,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1556,(R Z5816 u107 107),Z1556,Z1556⟩,⟨Z2563,(R Z7051 u116 116),Z2563,Z2563⟩,⟨Z3866,(R (R Z7595 u28 28) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5382 u107 107) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u102 102),Z6758,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2825,(R Z7161 u116 116),Z2825,Z2825⟩,⟨Z4404,(R Z7734 u28 28),Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4696,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1103,Z5639,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6859,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z7299,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5015 u78 78) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z5740 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2251 12),(R Z6949 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3517,Z7474,Z3517,Z3517⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5287 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1603,Z5864,Z1603,Z1603⟩,⟨Z2622,(R Z7072 u28 28),Z2622,Z2622⟩,⟨(R (R Z4091 u78 78) u109 109),(R Z7628 u116 116),(R (R Z4091 u78 78) u109 109),(R (R Z4091 u78 78) u109 109)⟩⟩,⟨⟨(R Z887 u20 20),Z5409,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1797,Z6776,Z1797,Z1797⟩,⟨Z2854,Z7195,Z2854,Z2854⟩,⟨Z4464,(R Z7753 u28 28),Z4464,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4536 u102 102),Z7779,(R u65 Z21 65)⟩,⟨(R u84 Z997 84),Z5529,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,Z6807,Z1831,Z1831⟩,⟨Z2878,Z7234,Z2878,Z2878⟩⟩,⟨⟨Z268,(R Z4931 u78 78),Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R Z5664 u106 106) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6885,Z2030,Z2030⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7356 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5048 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z5776 u106 106),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R u112 Z2435 112),(R Z6992 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3647,(R Z7520 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),Z5347,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6726,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z7118 u28 28),Z2671,Z2671⟩,⟨Z4246,Z7661,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4586 u106 106),Z7804,(R u1 Z37 1)⟩,⟨Z1025,Z5582,Z1025,Z1025⟩,⟨Z1859,Z6824,Z1859,Z1859⟩,⟨(R u57 Z2940 57),Z7259,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4966 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R Z5683 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,⟨Z3359,(R Z7413 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z5203,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,⟨Z1484,(R Z5802 u107 107),Z1484,Z1484⟩,⟨(R u57 Z2512 57),Z7038,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,Z7572,Z3756,Z3756⟩⟩,⟨⟨(R u12 Z764 12),(R Z5367 u102 102),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1724,(R Z6746 u116 116),Z1724,Z1724⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7146,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4296,Z7708,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4636 u109 109),(R Z7832 u116 116),(R u65 Z69 65)⟩,⟨Z1073,(R Z5614 u106 106),Z1073,Z1073⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6847 u28 28),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3021 57),Z7279,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R Z4996 u78 78),Z334,Z334⟩,⟨(R u84 Z1227 84),Z5705,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2198,Z6925,Z2198,Z2198⟩,⟨Z3447,(R Z7452 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5258 u102 102) u106 106),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u27 Z1566 27),(R Z5832 u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7056,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4060 u78 78),Z7601,(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5387 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z6762 u116 116),Z1765,Z1765⟩,⟨Z2830,Z7166,Z2830,Z2830⟩,⟨Z4420,(R Z7738 u28 28),Z4420,Z4420⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4704,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5645,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z6864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7303,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5019 u78 78) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5748 u102 102),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u12 Z2258 12),Z6955,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3524,Z7478,Z3524,Z3524⟩⟩,⟨⟨Z653,Z5305,Z653,Z653⟩,⟨Z1614,Z5869,Z1614,Z1614⟩,⟨Z2651,Z7076,Z2651,Z2651⟩,⟨(R Z4104 u78 78),(R Z7632 u116 116),(R Z4104 u78 78),(R Z4104 u78 78)⟩⟩,⟨⟨(R u84 Z892 84),Z5415,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1815 u107 107),(R Z6783 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2858,(R Z7200 u116 116),Z2858,Z2858⟩,⟨(R Z4474 u106 106),(R (R Z7757 u28 28) u116 116),(R Z4474 u106 106),(R Z4474 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4491,(R Z7765 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z5512 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1820,Z6789,Z1820,Z1820⟩,⟨Z2864,Z7210,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4720,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5652,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6869,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7322 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z386,(R (R Z5027 u78 78) u107 107),Z386,Z386⟩,⟨Z1328,(R (R Z5756 u106 106) u107 107),Z1328,Z1328⟩,⟨Z2310,Z6971,Z2310,Z2310⟩,⟨Z3551,Z7492,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5328,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1638,Z6715,Z1638,Z1638⟩,⟨Z2658,Z7083,Z2658,Z2658⟩,⟨Z4191,(R Z7641 u116 116),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4548 u102 102),Z7784,(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),(R (R Z5543 u106 106) u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1836,Z6812,Z1836,Z1836⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7247,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4940 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1169 71),(R Z5670 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,Z6890,Z2053,Z2053⟩,⟨Z3317,Z7363,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z452 12),(R Z5053 u78 78),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1433,(R Z5781 u106 106),Z1433,Z1433⟩,⟨(R u112 (R u110 Z2484 110) 112),(R (R Z6999 u28 28) u116 116),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3665,Z7533,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z739 71),(R Z5353 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z6733,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2680,(R Z7130 u28 28),Z2680,Z2680⟩,⟨Z4264,Z7675,Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4602 u107 107),(R Z7815 u116 116),(R u1 Z42 1)⟩,⟨Z1044,(R Z5590 u109 109),Z1044,Z1044⟩,⟨(R Z1868 u116 116),Z6833,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7266,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4978 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),Z5694,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2140,(R Z6907 u28 28),Z2140,Z2140⟩,⟨Z3378,Z7438,Z3378,Z3378⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5235,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5807 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z7043 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3800,(R Z7588 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z5374 u106 106) u109 109),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1735,Z6751,Z1735,Z1735⟩,⟨Z2761,Z7152,Z2761,Z2761⟩,⟨Z4372,Z7720,Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4674,(R Z7844 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5622 u107 107),Z1079,Z1079⟩,⟨Z1928,Z6852,Z1928,Z1928⟩,⟨(R u57 Z3032 57),(R Z7288 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R (R Z5714 u102 102) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u171 171),Z6934,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3491,Z7461,Z3491,Z3491⟩⟩,⟨⟨Z599,(R (R Z5268 u106 106) u107 107),Z599,Z599⟩,⟨Z1588,Z5855,Z1588,Z1588⟩,⟨(R (R Z2611 u118 118) u122 122),Z7061,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨(R Z4076 u78 78),Z7612,(R Z4076 u78 78),(R Z4076 u78 78)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5394 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z6767,Z1787,Z1787⟩,⟨Z2847,Z7176,Z2847,Z2847⟩,⟨(R Z4434 u107 107),(R Z7743 u28 28),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4504,Z7770,(R u1 Z13 1)⟩,⟨Z908,(R Z5521 u102 102),Z908,Z908⟩,⟨Z1824,Z6794,Z1824,Z1824⟩,⟨Z2869,Z7221,Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4730,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5657 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6873,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7333 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5034 u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5760 u106 106) u107 107),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6978,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3632,Z7506,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z707 7),Z5338,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6719,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2662 u116 116),Z7095,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4205,(R (R Z7650 u28 28) u116 116),Z4205,Z4205⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4560 u106 106) u109 109),(R Z7792 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),(R Z5556 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1846,(R Z6816 u116 116),Z1846,Z1846⟩,⟨Z2914,(R Z7251 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4944 u78 78) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5675 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2062,Z6894,Z2062,Z2062⟩,⟨Z3322,Z7371,Z3322,Z3322⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5195,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1447,(R Z5786 u106 106),Z1447,Z1447⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z7007 u116 116),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3689,Z7542,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z746 71),Z5358,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6739,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u20 20),(R Z7134 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R Z4276 u106 106),(R Z7693 u28 28),(R Z4276 u106 106),(R Z4276 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4612 u107 107),Z7822,(R u65 Z62 65)⟩,⟨Z1051,Z5596,Z1051,Z1051⟩,⟨Z1879,(R Z6840 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2961 121),Z7272,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4983 u78 78) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1220 84),Z5698,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6917,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3385,(R Z7445 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z548 12),(R Z5247 u102 102),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1553,(R Z5812 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2551 121),Z7047,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3824,(R Z7592 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z817 1),(R Z5379 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z6755,Z1754,Z1754⟩,⟨(R (R Z2769 u118 118) u125 125),Z7158,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4388 u107 107),(R Z7728 u116 116),(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4686,(R Z7852 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5630 u109 109),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6856,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),Z7296,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5009 u78 78) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R (R Z5723 u102 102) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z6940,Z2245,Z2245⟩,⟨Z3501,Z7468,Z3501,Z3501⟩⟩,⟨⟨Z623,(R (R Z5277 u107 107) u109 109),Z623,Z623⟩,⟨(R Z1600 u91 91),Z5860,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2618,Z7069,Z2618,Z2618⟩,⟨(R (R Z4084 u78 78) u106 106),Z7620,(R (R Z4084 u78 78) u106 106),(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨Z882,Z5405,Z882,Z882⟩,⟨Z1791,Z6772,Z1791,Z1791⟩,⟨Z2851,Z7191,Z2851,Z2851⟩,⟨Z4456,(R Z7749 u28 28),Z4456,Z4456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4516 u102 102) u106 106),Z7775,(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5526,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1828,Z6800,Z1828,Z1828⟩,⟨Z2875,Z7227,Z2875,Z2875⟩⟩,⟨⟨Z262,(R (R Z4927 u78 78) u106 106),Z262,Z262⟩,⟨(R u7 Z1146 7),(R Z5661 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6880,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3255,Z7347,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z424 65),(R Z5045 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1358 27),(R (R Z5767 u106 106) u109 109),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2425 u48 48),Z6986,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3642,Z7513,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z5343 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z6723,Z1659,Z1659⟩,⟨Z2667,Z7107,Z2667,Z2667⟩,⟨(R Z4224 u109 109),Z7656,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4582 u106 106),Z7798,(R u65 Z34 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5576,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1853,Z6820,Z1853,Z1853⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z7255 u28 28) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4949 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,(R Z5679 u107 107),Z1197,Z1197⟩,⟨Z2075,Z6898,Z2075,Z2075⟩,⟨Z3352,Z7383,Z3352,Z3352⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5199 u107 107),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5793 u107 107) u109 109),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R u112 Z2505 112) u128 128),Z7024,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3696,(R Z7568 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z754,(R (R Z5363 u102 102) u106 106),Z754,Z754⟩,⟨Z1713,Z6743,Z1713,Z1713⟩,⟨Z2735,Z7141,Z2735,Z2735⟩,⟨Z4291,Z7699,Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4628 u109 109),Z7829,(R u65 Z66 65)⟩,⟨Z1064,(R (R Z5608 u106 106) u107 107),Z1064,Z1064⟩,⟨Z1895,(R Z6844 u28 28),Z1895,Z1895⟩,⟨Z3018,(R Z7276 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4990 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5702,Z1224,Z1224⟩,⟨Z2193,(R Z6922 u28 28),Z2193,Z2193⟩,⟨Z3443,(R Z7449 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),Z5253,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1557,(R Z5823 u109 109),Z1557,Z1557⟩,⟨Z2564,Z7053,Z2564,Z2564⟩,⟨Z3868,(R Z7596 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),(R Z5384 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z6759,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2826,Z7162,Z2826,Z2826⟩,⟨Z4408,(R Z7735 u28 28),Z4408,Z4408⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4698,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1105,Z5640,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6860,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3079,Z7300,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5016 u78 78) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u91 91),(R Z5741 u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u12 Z2252 12),Z6950,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3519,Z7475,Z3519,Z3519⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5290 u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1604 u91 91),Z5866,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2623,Z7073,Z2623,Z2623⟩,⟨(R (R Z4092 u78 78) u109 109),Z7629,(R (R Z4092 u78 78) u109 109),(R (R Z4092 u78 78) u109 109)⟩⟩,⟨⟨(R Z888 u20 20),Z5410,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1803,Z6780,Z1803,Z1803⟩,⟨Z2855,Z7196,Z2855,Z2855⟩,⟨Z4466,(R Z7754 u28 28),Z4466,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4540 u102 102),(R Z7780 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),Z5530,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1832,(R Z6808 u28 28),Z1832,Z1832⟩,⟨Z2884,Z7239,Z2884,Z2884⟩⟩,⟨⟨Z269,(R Z4935 u78 78),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5666 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,Z6886,Z2033,Z2033⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7357 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5049 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z5777 u106 106),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u112 Z2437 112),(R Z6993 u28 28),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3649,(R Z7522 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),Z5349,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),Z6727,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2672,Z7119,Z2672,Z2672⟩,⟨Z4248,Z7667,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4592 u107 107) u109 109),(R Z7806 u116 116),(R u1 Z38 1)⟩,⟨Z1028,Z5584,Z1028,Z1028⟩,⟨Z1862,Z6826,Z1862,Z1862⟩,⟨(R u57 Z2941 57),Z7261,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4971 u78 78) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z5684 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2086 57),Z6902,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z7417,Z3372,Z3372⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z5206,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨Z1485,(R Z5803 u107 107),Z1485,Z1485⟩,⟨(R u57 Z2515 57),Z7039,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3757,Z7577,Z3757,Z3757⟩⟩,⟨⟨(R u12 Z770 12),(R Z5368 u102 102),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1726,Z6747,Z1726,Z1726⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7147,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4300,Z7712,Z4300,Z4300⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4640 u109 109),Z7833,(R u65 Z70 65)⟩,⟨Z1074,(R Z5615 u106 106),Z1074,Z1074⟩,⟨(R (R Z1921 u102 102) u109 109),Z6848,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7280,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4997 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,Z5706,Z1228,Z1228⟩,⟨Z2202,Z6926,Z2202,Z2202⟩,⟨Z3449,Z7455,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5259 u102 102) u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1577,(R Z5833 u109 109),Z1577,Z1577⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7057,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4068 u78 78),Z7602,(R Z4068 u78 78),(R Z4068 u78 78)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5388 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1766,Z6763,Z1766,Z1766⟩,⟨Z2831,(R Z7168 u116 116),Z2831,Z2831⟩,⟨Z4422,(R (R Z7739 u28 28) u116 116),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4706,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1125 u118 118),Z5646,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),Z6865,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7308,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5020 u78 78) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5750 u102 102),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u12 Z2262 12),(R Z6957 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3545,(R Z7481 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z654,Z5306,Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5871,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z7077,Z2652,Z2652⟩,⟨(R Z4108 u78 78),(R Z7633 u28 28),(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩,⟨⟨(R u84 Z894 84),Z5416,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1816 u107 107),Z6785,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2859,Z7203,Z2859,Z2859⟩,⟨(R Z4476 u106 106),(R Z7758 u28 28),(R Z4476 u106 106),(R Z4476 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4494,(R (R Z7766 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),Z5515,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,(R Z6791 u116 116),Z1821,Z1821⟩,⟨Z2865,(R Z7217 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4722,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5653 u102 102) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6870,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7323,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z387,(R (R Z5030 u78 78) u109 109),Z387,Z387⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5757 u106 106) u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2313,(R Z6972 u28 28),Z2313,Z2313⟩,⟨Z3608,Z7495,Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5330 u106 106),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1640,Z6716,Z1640,Z1640⟩,⟨Z2659,Z7084,Z2659,Z2659⟩,⟨Z4192,(R Z7643 u28 28),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4554 u106 106) u107 107),(R Z7785 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),(R Z5548 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,Z6813,Z1837,Z1837⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7248 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4941 u78 78) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1171 71),(R Z5671 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u48 48),(R Z6891 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3318,Z7364,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z453 12),(R Z5054 u78 78),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1435 84),(R Z5782 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2485 112),(R Z7000 u28 28),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3666,Z7535,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z740 71),(R Z5354 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6735,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R Z7131 u28 28),Z2683,Z2683⟩,⟨Z4266,(R Z7676 u116 116),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4604 u107 107),(R Z7817 u116 116),(R u1 Z43 1)⟩,⟨Z1046,Z5592,Z1046,Z1046⟩,⟨(R Z1869 u116 116),Z6834,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2955 121),Z7267,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4979 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),Z5695,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2145,Z6909,Z2145,Z2145⟩,⟨Z3380,Z7439,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5239 u109 109),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5808 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7044,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3818,(R Z7589 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5376 u106 106),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1736,Z6752,Z1736,Z1736⟩,⟨Z2764,Z7153,Z2764,Z2764⟩,⟨Z4376,(R Z7721 u116 116),Z4376,Z4376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4676,Z7845,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5623 u107 107),Z1082,Z1082⟩,⟨Z1931,Z6853,Z1931,Z1931⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7292 u116 116),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5003 u78 78) u102 102) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R (R Z5715 u102 102) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2215 u171 171),Z6937,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3495,Z7462,Z3495,Z3495⟩⟩,⟨⟨Z609,(R (R Z5269 u106 106) u109 109),Z609,Z609⟩,⟨Z1589,Z5856,Z1589,Z1589⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7062,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4079 u78 78) u102 102),Z7615,(R (R Z4079 u78 78) u102 102),(R (R Z4079 u78 78) u102 102)⟩⟩,⟨⟨Z864,(R Z5395 u109 109),Z864,Z864⟩,⟨Z1788,Z6768,Z1788,Z1788⟩,⟨Z2848,Z7179,Z2848,Z2848⟩,⟨Z4446,(R Z7744 u28 28),Z4446,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4506,Z7771,(R u1 Z14 1)⟩,⟨Z915,(R Z5522 u106 106),Z915,Z915⟩,⟨Z1825,Z6795,Z1825,Z1825⟩,⟨Z2872,Z7222,Z2872,Z2872⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4732,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5658 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6874,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7334,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5042 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1352 27),(R (R Z5762 u106 106) u109 109),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6980 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3633,Z7508,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z710 7),Z5339,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6720,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R Z7097 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4214 u106 106),(R Z7651 u28 28),(R Z4214 u106 106),(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4571 u106 106),Z7793,(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5557 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1848,Z6817,Z1848,Z1848⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7252 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4946 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R Z5676 u107 107),Z1182,Z1182⟩,⟨(R u112 Z2064 112),Z6895,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3326,Z7373,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z5196,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1461,(R Z5787 u106 106),Z1461,Z1461⟩,⟨(R u112 (R u110 Z2493 110) 112),Z7010,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3690,Z7546,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z748 71),Z5360,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6740,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2691 u20 20),(R (R Z7135 u28 28) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z4278 u107 107),(R (R Z7695 u28 28) u116 116),(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4614 u107 107),Z7823,(R u65 Z63 65)⟩,⟨Z1053,Z5597,Z1053,Z1053⟩,⟨Z1885,(R Z6841 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4986 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1221 84),Z5699,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6918,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3386,(R Z7446 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z550 12),(R Z5248 u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u27 Z1554 27),(R Z5814 u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2556,Z7048,Z2556,Z2556⟩,⟨Z3825,(R Z7593 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u1 Z819 1),(R Z5380 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6756,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7159,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4392 u109 109),Z7729,(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4688,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5631 u109 109),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6857,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3055 121),(R Z7297 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5010 u78 78) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R Z5730 u102 102) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2246 12),Z6941,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3505,Z7469,Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z5283 u107 107),Z625,Z625⟩,⟨(R Z1601 u91 91),Z5861,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2619,Z7070,Z2619,Z2619⟩,⟨(R (R Z4086 u78 78) u107 107),(R Z7621 u116 116),(R (R Z4086 u78 78) u107 107),(R (R Z4086 u78 78) u107 107)⟩⟩,⟨⟨Z884,Z5406,Z884,Z884⟩,⟨Z1792,Z6773,Z1792,Z1792⟩,⟨Z2852,(R Z7192 u28 28),Z2852,Z2852⟩,⟨Z4458,(R Z7750 u28 28),Z4458,Z4458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4524 u102 102) u109 109),Z7776,(R u65 Z19 65)⟩,⟨(R u84 Z950 84),Z5527,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1829,Z6803,Z1829,Z1829⟩,⟨Z2876,(R Z7228 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z265,(R (R Z4928 u78 78) u107 107),Z265,Z265⟩,⟨(R u7 Z1148 7),(R Z5662 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z6883 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3256,(R Z7353 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z427 65),(R Z5046 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1360 27),(R Z5774 u106 106),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R Z2426 u48 48),Z6988,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3644,Z7516,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z5344 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6724,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z7109,Z2668,Z2668⟩,⟨Z4236,(R Z7658 u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z35,(R Z4583 u106 106),Z7799,Z35⟩,⟨(R (R u84 Z1022 84) u116 116),Z5579,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1855,Z6822,Z1855,Z1855⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7256 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4950 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,(R Z5681 u109 109),Z1202,Z1202⟩,⟨(R u112 Z2076 112),(R Z6899 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3353,(R Z7386 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z5200 u109 109),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5794 u107 107) u109 109),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R Z7025 u116 116),Z2507,Z2507⟩,⟨Z3753,Z7569,Z3753,Z3753⟩⟩,⟨⟨Z758,(R (R Z5364 u102 102) u107 107),Z758,Z758⟩,⟨Z1718,Z6744,Z1718,Z1718⟩,⟨Z2738,(R Z7143 u116 116),Z2738,Z2738⟩,⟨Z4293,Z7701,Z4293,Z4293⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4631 u109 109),(R Z7830 u116 116),(R u65 Z67 65)⟩,⟨Z1070,(R Z5611 u106 106),Z1070,Z1070⟩,⟨Z1897,(R Z6845 u28 28),Z1897,Z1897⟩,⟨(R u57 Z3019 57),Z7277,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4991 u78 78) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1225 84),Z5703,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2194,Z6923,Z2194,Z2194⟩,⟨Z3445,(R Z7450 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z557 12),Z5256,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u27 Z1560 27),(R Z5826 u109 109),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2576,Z7054,Z2576,Z2576⟩,⟨Z3966,Z7598,Z3966,Z3966⟩⟩,⟨⟨(R u65 Z843 65),(R Z5385 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6760,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2827,Z7163,Z2827,Z2827⟩,⟨Z4412,(R Z7736 u28 28),Z4412,Z4412⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4700,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1108,Z5641,Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z6861 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7301,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5017 u78 78) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R Z5744 u102 102),Z1288,Z1288⟩,⟨Z2256,Z6951,Z2256,Z2256⟩,⟨Z3521,Z7476,Z3521,Z3521⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5298,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1605 u91 91),Z5867,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2632,Z7074,Z2632,Z2632⟩,⟨(R Z4100 u78 78),(R Z7630 u116 116),(R Z4100 u78 78),(R Z4100 u78 78)⟩⟩,⟨⟨Z889,Z5411,Z889,Z889⟩,⟨(R Z1813 u107 107),Z6781,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2856,Z7197,Z2856,Z2856⟩,⟨Z4468,(R Z7755 u28 28),Z4468,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4544 u102 102),Z7781,(R u65 Z23 65)⟩,⟨(R u84 Z999 84),Z5531,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,Z6809,Z1833,Z1833⟩,⟨Z2885,Z7242,Z2885,Z2885⟩⟩,⟨⟨Z270,(R Z4936 u78 78),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5667 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z6887,Z2036,Z2036⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7359 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z436,(R Z5050 u78 78),Z436,Z436⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),(R Z5778 u106 106),(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6995 u28 28),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3651,(R Z7524 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),Z5350,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z6728,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,Z7122,Z2674,Z2674⟩,⟨Z4252,Z7672,Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4598 u107 107),Z7808,(R u1 Z39 1)⟩,⟨Z1032,Z5586,Z1032,Z1032⟩,⟨(R Z1865 u116 116),Z6828,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2945 57),Z7262,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4973 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1209 84),(R Z5685 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z6903,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z7421 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z500 12),Z5222,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1487,(R Z5804 u107 107),Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z7040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3793,(R Z7578 u28 28),Z3793,Z3793⟩⟩,⟨⟨Z772,(R Z5370 u102 102),Z772,Z772⟩,⟨Z1729,Z6748,Z1729,Z1729⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7148,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4302,Z7717,Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4643 u109 109),(R Z7835 u116 116),(R u65 Z71 65)⟩,⟨Z1075,(R Z5616 u106 106),Z1075,Z1075⟩,⟨(R (R Z1922 u102 102) u109 109),Z6849,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u57 Z3029 57),(R Z7281 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4999 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1232,Z5707,Z1232,Z1232⟩,⟨Z2204,Z6927,Z2204,Z2204⟩,⟨Z3472,Z7456,Z3472,Z3472⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R Z5262 u102 102),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1581,(R Z5835 u109 109),Z1581,Z1581⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7058 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨(R Z4071 u78 78),(R Z7603 u116 116),(R Z4071 u78 78),(R Z4071 u78 78)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5389 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,Z6764,Z1768,Z1768⟩,⟨Z2832,(R Z7170 u116 116),Z2832,Z2832⟩,⟨Z4424,(R Z7740 u28 28),Z4424,Z4424⟩⟩⟩,⟨⟨⟨Z194,Z4708,Z194,Z194⟩,⟨(R (R Z1126 u94 94) u118 118),Z5647,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z6866,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,Z7309,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5021 u78 78) u107 107) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1316,(R Z5752 u102 102),Z1316,Z1316⟩,⟨(R u112 Z2285 112),(R Z6961 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3546,Z7482,Z3546,Z3546⟩⟩,⟨⟨Z657,Z5308,Z657,Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5872,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,Z7078,Z2655,Z2655⟩,⟨(R Z4114 u78 78),Z7634,(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩,⟨⟨Z897,Z5417,Z897,Z897⟩,⟨(R Z1817 u107 107),Z6786,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2860,Z7204,Z2860,Z2860⟩,⟨(R Z4478 u107 107),(R Z7759 u28 28),(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35690 ok35690)
