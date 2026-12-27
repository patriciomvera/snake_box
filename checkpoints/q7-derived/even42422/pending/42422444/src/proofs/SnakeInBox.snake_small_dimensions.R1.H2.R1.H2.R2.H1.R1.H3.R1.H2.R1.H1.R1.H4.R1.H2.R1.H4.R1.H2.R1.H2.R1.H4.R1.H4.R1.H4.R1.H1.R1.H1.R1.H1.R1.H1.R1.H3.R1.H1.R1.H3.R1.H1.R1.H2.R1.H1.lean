import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s36524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12482723847) (lf 8781541966586139164680) (lf 57349)) (node (lf 12483657899) (lf 102261695397928) (lf 7674737335355692335136) (lf 12483657899)) (node (lf 1712209) (lf 125357211287616) (lf 1712209) (lf 1712209)) (node (lf 206716307046488) (lf 1130500273828397082) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 80999653353768227677749252) (lf 1144008871808172056) (lf 7010528436916257636364) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 8043618180232095678508) (lf 972878685722574886) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 139646433149004) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 134702523793446) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233367) (lf 139646433312792) (lf 7969741118750436147220) (lf 48930482233367)) (node (lf 106115557105825) (lf 1144016568389681206) (lf 972885284000301124) (lf 106115557105825)) (node (lf 125909316706469) (lf 15301689444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 138001460822078) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 1116978477548535836) (lf 7969849206241004863510) (lf 1318945)) (node (lf 57730333745223) (lf 8486367067296275890234) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324303) (lf 1130500272888872972) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506533) (lf 5903633718300100444168) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597573) (lf 14630469643) (lf 6272559594774731063308) (lf 1597573)) (node (lf 130304007577741) (lf 5771984936) (lf 972870989006962730) (lf 130304007577741)) (node (lf 981901281160872082) (lf 109958276939848) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 893021) (lf 1130496975696117792) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 1116994970222805016) (lf 7453367388276404027404) (lf 2214731789)) (node (lf 11585104749883086422042) (lf 981879282807177260) (lf 999890383721447462) (lf 11585104749883086422042)) (node (lf 122610379350227) (lf 136347495776332) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293463) (lf 1103512761730449446) (lf 3293463) (lf 3293463))) (node (node (lf 14698127515) (lf 774704902915325980) (lf 8191246162823429537812) (lf 14698127515)) (node (lf 13624729795) (lf 1144024264971190326) (lf 7674728344649111994430) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 1103458883646619656) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 134703462809670) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 119857237147676) (lf 936831192845123606) (lf 15235063971)) (node (lf 119310502125765) (lf 1026922976333365306) (lf 119310502125765) (lf 119310502125765)) (node (lf 974931) (lf 1130534357749841932) (lf 974931) (lf 974931)) (node (lf 3342703) (lf 6493974564656153624584) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000375941) (lf 900805692213133336) (lf 7305586270103599759372) (lf 10000375941)) (node (lf 7449468967) (lf 126450683002920) (lf 891817190830424126) (lf 7449468967)) (node (lf 117112149942421) (lf 119860189937736) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529118) (lf 134700912672800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 622616) (lf 8191029990041315360788) (lf 14161191059)) (node (lf 864795044787617948) (lf 11543429164) (lf 891813893100847152) (lf 864795044787617948)) (node (lf 6241820749) (lf 9150611997831264501844) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 1130512369932877872) (lf 3277089) (lf 3277089))) (node (node (lf 10478164980977407000588) (lf 10469425180) (lf 747687708163620886) (lf 10478164980977407000588)) (node (lf 117111478853827) (lf 1144030862041055286) (lf 972885278631592004) (lf 117111478853827)) (node (lf 57731273498665) (lf 1103478674856214536) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457357) (lf 1103503968992739416) (lf 3457357) (lf 3457357))) (node (node (lf 56627600613411) (lf 1144000075715657756) (lf 972878684917268506) (lf 56627600613411)) (node (lf 58829040083011) (lf 981886980462428218) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 1130525562193559572) (lf 2023635) (lf 2023635)) (node (lf 3219847) (lf 90169081135112) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 119852807553048) (lf 7010483400919983849484) (lf 79790579942186610048679940)) (node (lf 417811) (lf 136347495776296) (lf 118758262505560) (lf 417811)) (node (lf 103367511432038939215151174) (lf 9150620998433449492552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 134703463301190) (lf 3260675) (lf 3260675))) (node (node (lf 116558702747794) (lf 7114244120) (lf 720657311219318804) (lf 116558702747794)) (node (lf 17114325179) (lf 9371972904725949218860) (lf 7969930285327948841008) (lf 17114325179)) (node (lf 6913040483) (lf 139646433312854) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 138002669437008) (lf 3391789) (lf 3391789))) (node (node (lf 8117288054694580748428) (lf 8043645193033766928412) (lf 7969741119849947774998) (lf 8117288054694580748428)) (node (lf 98531217821735768226848774) (lf 16643981366) (lf 936859780147445834) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609034) (lf 1130534357481406472) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424599) (lf 7453115184498247565320) (lf 3424599) (lf 3424599))) (node (node (lf 57727649128487) (lf 5100716072) (lf 747685506053357600) (lf 57727649128487)) (node (lf 51132458688525) (lf 109964048269376) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 1130511268676403222) (lf 8121147447) (lf 8121147447)) (node (lf 94560953106439) (lf 891813890416492552) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 548869) (lf 105558888153099) (lf 7969930263337716285448) (lf 548869)) (node (lf 26941055131661) (lf 12885426216) (lf 7969903254934091546656) (lf 26941055131661)) (node (lf 1513254010252525584) (lf 8486529200181396406336) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1121531563521802424) (lf 1130511268944838682) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 94568470126724) (lf 116553870131224) (lf 7453277316283856453644) (lf 94568470126724)) (node (lf 16644571321) (lf 7822284272944942678060) (lf 7969849215037097885734) (lf 16644571321)) (node (lf 16644776136) (lf 1117012562409111628) (lf 16644776136) (lf 16644776136)) (node (lf 3244303) (lf 1103489671985922086) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 864776894657396764) (lf 855785094202769428) (lf 48929945329673)) (node (lf 869299194305052832) (lf 1026926274868150326) (lf 108864000032838) (lf 869299194305052832)) (node (lf 1099004218327990436) (lf 136354877866086) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440955) (lf 1103496271069052996) (lf 3440955) (lf 3440955))) (node (node (lf 1297054836503805968) (lf 8412670146501176623132) (lf 7453376400973216923670) (lf 1297054836503805968)) (node (lf 57729796874309) (lf 900822185156345914) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 1103486371706159116) (lf 17114718439) (lf 17114718439)) (node (lf 3457383) (lf 828744803935240200) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106663500726404) (lf 15301640203) (lf 7231790286609372577804) (lf 106663500726404)) (node (lf 8707655931444491223180) (lf 126450682921000) (lf 909823892758544432) (lf 8707655931444491223180)) (node (lf 51133264076869) (lf 8043735289215570313288) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056381) (lf 138001058627616) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 981890277923356696) (lf 7969903243938975268876) (lf 3288473609)) (node (lf 105015911211163) (lf 94565114150956) (lf 855785095679164458) (lf 105015911211163)) (node (lf 121510733373595) (lf 14227783764) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 1130507971483648042) (lf 3162395) (lf 3162395))) (node (node (lf 12550627475) (lf 8412490002516081475612) (lf 8191327227616722354196) (lf 12550627475)) (node (lf 15235375299) (lf 622646) (lf 7674755366246876266558) (lf 15235375299)) (node (lf 131407143526567) (lf 675614719150833672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 1103496271471706186) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 126454307012636) (lf 738678310154010650) (lf 12013887651)) (node (lf 119310502125705) (lf 8043735281518988918842) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007667) (lf 1130491477332590612) (lf 1007667) (lf 1007667)) (node (lf 3424627) (lf 7674566185375712411656) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221666949) (lf 10469212184) (lf 738675010679554060) (lf 13221666949)) (node (lf 35737416605737) (lf 119853881704488) (lf 972885282658123844) (lf 35737416605737)) (node (lf 121510330671253) (lf 9150566955237920948296) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310388959) (lf 134701315817510) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 139646433067032) (lf 828747003763834900) (lf 14161240211)) (node (lf 69823350956091) (lf 1116987273641639980) (lf 101166881767472) (lf 69823350956091)) (node (lf 14832853149) (lf 1144030862041235540) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 1103503966308384816) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 1116978477548355612) (lf 855774099220709398) (lf 86322065875085)) (node (lf 117111478853765) (lf 7114244150) (lf 8191264204709729747014) (lf 117111478853765)) (node (lf 66527500738633) (lf 1103486371437723656) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 134705073422430) (lf 3211601) (lf 3211601))) (node (node (lf 56628540203047) (lf 94563100622888) (lf 882790196339834906) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 126456320278586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 720658412006014998) (lf 2056371) (lf 2056371)) (node (lf 3441021) (lf 7305658325498614562824) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79791760605869320014209030) (lf 136347495235608) (lf 747687707492532236) (lf 79791760605869320014209030)) (node (lf 102266595197074) (lf 900814488306368556) (lf 828755801064947750) (lf 102266595197074)) (node (lf 1777753) (lf 14227767372) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 138002669273168) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1026940568519524376) (lf 101166076821524) (lf 1237015)) (node (lf 1441187619047604256) (lf 9372062976718496792620) (lf 8781623053369664536624) (lf 1441187619047604256)) (node (lf 15504023779) (lf 14630600794) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 138004682702958) (lf 3178801) (lf 3178801))) (node (node (lf 8117414157133615890572) (lf 900805692481929244) (lf 7453250300183650320406) (lf 8117414157133615890572)) (node (lf 126457260597442) (lf 1144039658134208566) (lf 999910174930747466) (lf 126457260597442)) (node (lf 7315742821) (lf 1130485979237498892) (lf 7315742821) (lf 7315742821)) (node (lf 3391835) (lf 5534689829625983565832) (lf 3391835) (lf 3391835))) (node (node (lf 1333122667058085896) (lf 442408) (lf 882806692772347936) (lf 1333122667058085896)) (node (lf 100344827939107644646129676) (lf 1035933474257207360) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798679) (lf 1130517865746268182) (lf 7986798679) (lf 7986798679)) (node (lf 11543085067) (lf 101164197412872) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 286731) (lf 116553870311435) (lf 972852293282758664) (lf 286731)) (node (lf 1351139265060642828) (lf 954873077803057192) (lf 999887085186564128) (lf 1351139265060642828)) (node (lf 5839167571) (lf 1144019866924957760) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 1130525562596212762) (lf 1007723) (lf 1007723))) (node (node (lf 94568470126724) (lf 126450682740760) (lf 891813890684928012) (lf 94568470126724)) (node (lf 16644571321) (lf 900814489246040108) (lf 7453376409769309945894) (lf 16644571321)) (node (lf 52233044189211) (lf 868428) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178773) (lf 1103492970520854566) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 981870486713860124) (lf 972878684514615316) (lf 1269787)) (node (lf 5033730115) (lf 1144019866924613686) (lf 999910180299456586) (lf 5033730115)) (node (lf 57731273482311) (lf 139654620758136) (lf 57731273482311) (lf 57731273482311)) (node (lf 3244351) (lf 134703328591940) (lf 3244351) (lf 3244351))) (node (node (lf 12886220956) (lf 9371900838335818137628) (lf 891795196571336726) (lf 12886220956)) (node (lf 57729259970569) (lf 109963645616186) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040730801) (lf 1103492968776024076) (lf 16040730801) (lf 16040730801)) (node (lf 3342697) (lf 675614717875765256) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630585349) (lf 16643981323) (lf 7969660049559096819724) (lf 4630585349)) (node (lf 3288719403) (lf 116554004594728) (lf 104465954013246) (lf 3288719403)) (node (lf 12544200349672429731908) (lf 954873079279550536) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1941725) (lf 1130511269347491872) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 954873077803057176) (lf 5682272796012252938260) (lf 5436219409)) (node (lf 9224218816401005428890) (lf 8043735273822407524396) (lf 7453340383171314171946) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 981901274113589332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293467) (lf 1130517867088445482) (lf 3293467) (lf 3293467))) (node (node (lf 981886983818403986) (lf 9371720694350722990108) (lf 738678309885575190) (lf 981886983818403986)) (node (lf 46734412161093) (lf 136347495530550) (lf 7674737355146901635140) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 1103469878763061256) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3293511) (lf 1130525565817438282) (lf 3293511) (lf 3293511))) (node (node (lf 94569074278532) (lf 8486529180390187106332) (lf 7305631313796454940698) (lf 94569074278532)) (node (lf 119311039013001) (lf 981886979388653626) (lf 119311039013001) (lf 119311039013001)) (node (lf 13651140118577370775602) (lf 1130496974890811412) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3375481) (lf 747687707224096776) (lf 3375481) (lf 3375481)))) (node (node (node (lf 188423) (lf 1144000075715018776) (lf 7010456379322219577356) (lf 188423)) (node (lf 11215908654132681310224) (lf 15435874344) (lf 108862657855558) (lf 11215908654132681310224)) (node (lf 9003002017000365523092) (lf 13422641224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443678910) (lf 134701986906160) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1677893637) (lf 1026937269984591896) (lf 738678309751357460) (lf 1677893637)) (node (lf 69823216705583) (lf 9150566939844758159404) (lf 7674728336952530599984) (lf 69823216705583)) (node (lf 52232909938767) (lf 15301640278) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 1130534360165761072) (lf 3522857) (lf 3522857))) (node (node (lf 88521223348365) (lf 7822257242551085383708) (lf 936838892513525782) (lf 88521223348365)) (node (lf 954873085387358340) (lf 1026940568519524406) (lf 8781587036667273412678) (lf 954873085387358340)) (node (lf 13282196222757368004680) (lf 1130512367248523272) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375445) (lf 138004682096744) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952419553286) (lf 11543085096) (lf 747687708834709536) (lf 88859811120685952419553286)) (node (lf 14631395522) (lf 1026922976736215098) (lf 14631395522) (lf 14631395522)) (node (lf 9224480056518695862450) (lf 1130496975025029142) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3359103) (lf 8781397851398063046664) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13422895236) (lf 94563100622872) (lf 909817294078165004) (lf 13422895236)) (node (lf 2523156) (lf 981879282806997036) (lf 7674638259462424887334) (lf 2523156)) (node (lf 66526426882121) (lf 1117009263874179148) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 11006861416) (lf 3211529) (lf 3211529))) (node (node (lf 10256777027746147745798) (lf 15301640216) (lf 936838892379308052) (lf 10256777027746147745798)) (node (lf 106115691421881) (lf 954865381221548086) (lf 936853188446388286) (lf 106115691421881)) (node (lf 1876069) (lf 9150612001129799385178) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1130512370872401982) (lf 3309873) (lf 3309873))) (node (node (lf 1826977) (lf 900805694495195164) (lf 7453277321781414592534) (lf 1826977)) (node (lf 1646665) (lf 136347495776310) (lf 999917871512141912) (lf 1646665)) (node (lf 7315693613) (lf 1130491476795719692) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 6124985639985762959368) (lf 3539291) (lf 3539291))) (node (node (lf 58827831894059) (lf 136347495350312) (lf 972878685319921696) (lf 58827831894059)) (node (lf 6376005711) (lf 8412670166292385923136) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 134700241584150) (lf 16712130791) (lf 16712130791)) (node (lf 119852807667723) (lf 7453367386077380771848) (lf 119852807667723) (lf 119852807667723))))) (node (node (node (node (lf 548899) (lf 1026937269984591883) (lf 5682263784414951669772) (lf 548899)) (node (lf 95119232770189) (lf 1035937872303685672) (lf 891803996690890790) (lf 95119232770189)) (node (lf 14295916739) (lf 981894675969966152) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 137999716450336) (lf 2056411) (lf 2056411))) (node (node (lf 385035) (lf 900822184887795736) (lf 999900281742016524) (lf 385035)) (node (lf 32439015923739) (lf 900814490588217388) (lf 7969903258232626429990) (lf 32439015923739)) (node (lf 50033349713947) (lf 125351439925324) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 1130522264866586662) (lf 3162391) (lf 3162391))) (node (node (lf 10404369013426366930954) (lf 1116978477548240924) (lf 7674728321559367811092) (lf 10404369013426366930954)) (node (lf 13356277955) (lf 13422362678) (lf 999917876880851032) (lf 13356277955)) (node (lf 57731273252903) (lf 1144039658134257764) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 1103496271203270726) (lf 3408193) (lf 3408193))) (node (node (lf 6644129827) (lf 1035913683047989276) (lf 8191264178321450680342) (lf 6644129827)) (node (lf 57730333745161) (lf 9150485882748046737466) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973613744) (lf 1130525561656688652) (lf 15973613744) (lf 15973613744)) (node (lf 3457387) (lf 7674539163777948139528) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9463472261) (lf 85764591550488) (lf 5682272791614206427148) (lf 9463472261)) (node (lf 3154468903) (lf 1117009263874179112) (lf 114361558663248) (lf 3154468903)) (node (lf 121510599237843) (lf 13422477384) (lf 121510599237843) (lf 121510599237843)) (node (lf 2089087) (lf 1130517866417356832) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 109958276907032) (lf 6493929535256949604372) (lf 1812127763)) (node (lf 12685107357) (lf 954857686116761644) (lf 7969903260431649685546) (lf 12685107357)) (node (lf 1810525) (lf 136353669906516) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 1130534359763107882) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521691) (lf 85767007682588) (lf 7305631311597431685142) (lf 51129505521691)) (node (lf 46734143692805) (lf 1026937269984591926) (lf 909834883848290372) (lf 46734143692805)) (node (lf 1108016365720617126) (lf 1103473177297993736) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195211) (lf 1130534361910591562) (lf 3195211) (lf 3195211))) (node (node (lf 1026915284114751620) (lf 1035913683316555804) (lf 7453250302382673575962) (lf 1026915284114751620)) (node (lf 972891882211819656) (lf 1144016568389910586) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2007251) (lf 1130507970007253012) (lf 2007251) (lf 2007251)) (node (lf 3473785) (lf 882795696045457416) (lf 3473785) (lf 3473785)))) (node (node (node (lf 22541666230281) (lf 109955994943512) (lf 693631315408535564) (lf 22541666230281)) (node (lf 1466419) (lf 1035953265466703912) (lf 999910178957279306) (lf 1466419)) (node (lf 52232775720983) (lf 1026930673317609544) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 16845832356) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 119852807929880) (lf 7010483405318030360596) (lf 117108525670547)) (node (lf 11732696719070832541742) (lf 136350985551916) (lf 8781541988576371720240) (lf 11732696719070832541742)) (node (lf 1576329145188302926) (lf 17046683734) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3260715) (lf 138001998348358) (lf 3260715) (lf 3260715))) (node (node (lf 121506840682637) (lf 837755299711893532) (lf 828753600967917590) (lf 121506840682637)) (node (lf 1630279) (lf 1144034160575987766) (lf 999907975907491910) (lf 1630279)) (node (lf 61030211084331) (lf 1130522262853320712) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490133) (lf 738667313829609480) (lf 3490133) (lf 3490133))) (node (node (lf 15436406946) (lf 1144008871808172072) (lf 6494001599448057430048) (lf 15436406946)) (node (lf 14631395522) (lf 1116994970223198266) (lf 14631395522) (lf 14631395522)) (node (lf 2023543) (lf 138001058545686) (lf 2023543) (lf 2023543)) (node (lf 3539327) (lf 7969786148149640167432) (lf 3539327) (lf 3539327)))) (node (node (node (lf 352267) (lf 11543085080) (lf 6494001588452941152268) (lf 352267)) (node (lf 34638307581975) (lf 1144008871808253996) (lf 882806693175001126) (lf 34638307581975)) (node (lf 48933972287513) (lf 125351037157452) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 1103475378334548006) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 17046683672) (lf 6494001592850987663380) (lf 18143619768341)) (node (lf 106115691389089) (lf 1026922976333217846) (lf 1071961177267748926) (lf 106115691389089)) (node (lf 1603338648727339076) (lf 1117012562409242714) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473717) (lf 1130522266477199422) (lf 3473717) (lf 3473717))) (node (node (lf 1564823) (lf 10469605404) (lf 855785094336987158) (lf 1564823)) (node (lf 40136939708425) (lf 864793388808405050) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 1103473177566429196) (lf 15906676909) (lf 15906676909)) (node (lf 3375461) (lf 7453151213295266594824) (lf 3375461) (lf 3375461))) (node (node (lf 90068884532267569981440010) (lf 102259682132008) (lf 7453367399271520305184) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8412697187890150195264) (lf 7449731147) (lf 7449731147)) (node (lf 66528440295513) (lf 137999716401178) (lf 66528440295513) (lf 66528440295513)) (node (lf 102259682131979) (lf 882780300735184904) (lf 102259682131979) (lf 102259682131979)))))) (node (node (node (node (node (lf 90117) (lf 12482723851) (lf 7674755336560062316552) (lf 90117)) (node (lf 102266125508770) (lf 1116994970222805032) (lf 891800694129475616) (lf 102266125508770)) (node (lf 44535388905489) (lf 126456722931776) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905775325369) (lf 138001058578458) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81000833945388945089052676) (lf 102258474139672) (lf 7305676342096147333132) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 102266124582956) (lf 999900283486847014) (lf 11437512784544503578646)) (node (lf 136354006204616) (lf 14630469708) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326221) (lf 138001058676774) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346057) (lf 774704900767809564) (lf 747678908983590932) (lf 48929945346057)) (node (lf 106115288670369) (lf 954868679756480566) (lf 107764488405060) (lf 106115288670369)) (node (lf 130307497435301) (lf 136354743648356) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424567) (lf 1130534361105285182) (lf 3424567) (lf 3424567))) (node (node (lf 35736342732825) (lf 1144000075715411996) (lf 7453367393773962166294) (lf 35736342732825)) (node (lf 48933166964745) (lf 864793390150582330) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 134702523580428) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539301) (lf 738672811387830280) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 1026940568519524363) (lf 6493920523659648335884) (lf 1335443)) (node (lf 130303739076749) (lf 119852807847976) (lf 93469495066666) (lf 130303739076749)) (node (lf 1744981) (lf 1117002666804346952) (lf 1744981) (lf 1744981)) (node (lf 208915397443676) (lf 1103478676466827296) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 3288473613) (lf 1144016568389681176) (lf 7453376395475658784780) (lf 3288473613)) (node (lf 105016045559963) (lf 11543347244) (lf 8781650069469870669862) (lf 105016045559963)) (node (lf 122610379350219) (lf 139646433312844) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 1130534359494672422) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 7822194192156302082076) (lf 891794097059708948) (lf 102814874558611)) (node (lf 14161600707) (lf 116553870311478) (lf 7453376422963449479230) (lf 14161600707)) (node (lf 108203214782563847118569510) (lf 1130480481410842632) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227973) (lf 138001997692998) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 981870487788011548) (lf 8781587010278994346006) (lf 11476983971)) (node (lf 110514274869385) (lf 1035930175722324026) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 1103464382010146836) (lf 974899) (lf 974899)) (node (lf 3482023) (lf 828750301493461000) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 85767007469592) (lf 7453160222693544607756) (lf 11074117765)) (node (lf 7449600047) (lf 136347495612456) (lf 999903581887512638) (lf 7449600047)) (node (lf 121510599237829) (lf 8412697192288196706376) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902529086) (lf 137999447556128) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 125351037075480) (lf 675621314945531924) (lf 10403111059)) (node (lf 1564735) (lf 1026915279752052780) (lf 909828291610361904) (lf 1564735)) (node (lf 6241820701) (lf 9371972926716181774420) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 1103492971191943216) (lf 3162407) (lf 3162407))) (node (node (lf 10478164982626875768844) (lf 1026906483658768412) (lf 765702106673135638) (lf 10478164982626875768844)) (node (lf 125907571876035) (lf 704566) (lf 999906876395864132) (lf 125907571876035)) (node (lf 66527500755017) (lf 1130500272620437512) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 1130525566756962392) (lf 3490125) (lf 3490125))) (node (node (lf 30239724216359) (lf 9372062967922403770396) (lf 999900282681540634) (lf 30239724216359)) (node (lf 58829979623499) (lf 9150566947541339553850) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 1130534358286712852) (lf 2023603) (lf 2023603)) (node (lf 3375485) (lf 1071946880395362312) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760533807327459983364) (lf 327704) (lf 7305631306099873546252) (lf 79791760533807327459983364)) (node (lf 3959873587) (lf 139646433312808) (lf 1071975469576732760) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1117002666804592712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 138001998184518) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 136347495612440) (lf 747687708029403156) (lf 116558232961156)) (node (lf 139650863194298) (lf 1035922479409578028) (lf 936845486496284720) (lf 139650863194298)) (node (lf 7181475939) (lf 1144050653250650198) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 134704671424600) (lf 3440941) (lf 3440941))) (node (node (lf 8117414157133615939732) (lf 105563585773596) (lf 747680008495218710) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 17046683702) (lf 8781587038866296668234) (lf 98531217821735768159698950)) (node (lf 109412288176133265261609002) (lf 1103463281961631756) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490135) (lf 7674476113383164837896) (lf 3490135) (lf 3490135))) (node (node (lf 57727112241161) (lf 116553870131240) (lf 828759099197227040) (lf 57727112241161)) (node (lf 44535388872717) (lf 9371846814931498893376) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 1130512368188047382) (lf 8523800679) (lf 8523800679)) (node (lf 94560953106443) (lf 936849886690279432) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 155655) (lf 12885426187) (lf 8191291192222633558024) (lf 155655)) (node (lf 59926672416811) (lf 1026926274868150312) (lf 7969930276531855818784) (lf 59926672416811)) (node (lf 1513254010252492816) (lf 9371972915721065496640) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905573990584) (lf 1130512368456482842) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10470137988) (lf 5771804696) (lf 792710507210866700) (lf 10470137988)) (node (lf 16644571321) (lf 8412580083304722071596) (lf 8191210143922015158310) (lf 16644571321)) (node (lf 136354006204616) (lf 1144034160575987788) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260687) (lf 1130511269750145062) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 900805692213231644) (lf 882806691967041556) (lf 48930482233353)) (node (lf 869298094524989600) (lf 1035933474257109046) (lf 1071965575314260038) (lf 869298094524989600)) (node (lf 9003074083391570215076) (lf 139653412798566) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 1103500669115629636) (lf 3506491) (lf 3506491))) (node (node (lf 1297071879269613584) (lf 8486457122796149047324) (lf 7674737329858134196246) (lf 1297071879269613584)) (node (lf 44535120437257) (lf 7822320309438543102010) (lf 44535120437257) (lf 44535120437257)) (node (lf 17047609574) (lf 1130507969470382092) (lf 17047609574) (lf 17047609574)) (node (lf 3178857) (lf 7305586267904576503816) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 15435874315) (lf 7305577262904345001996) (lf 1089541)) (node (lf 8707709976289488486540) (lf 7114162216) (lf 972874287541846064) (lf 8707709976289488486540)) (node (lf 51133264076821) (lf 116561655005256) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 1103486373048336416) (lf 2007277) (lf 2007277))) (node (node (lf 5435957257) (lf 1035933474257109016) (lf 8191264172823892541452) (lf 5435957257)) (node (lf 9224227824150620029098) (lf 1116987273641558060) (lf 891813892698193962) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1026937269984608340) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 1130511270018580522) (lf 3195163) (lf 3195163))) (node (node (lf 14698111123) (lf 8486276978811053899804) (lf 972858890352525332) (lf 14698111123)) (node (lf 1613893) (lf 125351037075510) (lf 7969903271426765963326) (lf 1613893)) (node (lf 135805726941383) (lf 1130485978969063432) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 1130517869235929162) (lf 3211591) (lf 3211591))) (node (node (lf 15235113123) (lf 10469851164) (lf 6125039693076896153626) (lf 15235113123)) (node (lf 119311039013061) (lf 116560715481146) (lf 119311039013061) (lf 119311039013061)) (node (lf 811091) (lf 90169886597140) (lf 811091) (lf 811091)) (node (lf 3473779) (lf 7969714090555602108424) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221798021) (lf 1026906483658555416) (lf 6125012663782550487052) (lf 13221798021)) (node (lf 91880723694654925561987088) (lf 1117012562409111592) (lf 999906880422395972) (lf 91880723694654925561987088)) (node (lf 9003002018649834406084) (lf 9371927884122838220872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310388927) (lf 137999850700838) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 116554004594712) (lf 7010456383720266088468) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1144008871808516140) (lf 7305766433879904206896) (lf 69823350956087)) (node (lf 14832803997) (lf 14630469718) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 1130525564072607792) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230805) (lf 1144000075715231772) (lf 882795696984981526) (lf 121506572230805)) (node (lf 125907571875973) (lf 136347495612470) (lf 8781560015069509140550) (lf 125907571875973)) (node (lf 66527500738601) (lf 1130507969201946632) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 138003608305758) (lf 3244369) (lf 3244369))) (node (node (lf 88858040197222780681601030) (lf 954857684640038952) (lf 7453376403172240179226) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 136351925076026) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 1130491477466808342) (lf 1859795) (lf 1859795)) (node (lf 3473789) (lf 7969741112153366380552) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122436) (lf 94561624227864) (lf 792723703766319116) (lf 1122436)) (node (lf 2523186) (lf 94563100704812) (lf 7453250308979743342630) (lf 2523186)) (node (lf 48934106603593) (lf 1026937269984591948) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 134704671260760) (lf 3514795) (lf 3514795))) (node (node (lf 47830433718291) (lf 1035947767908483096) (lf 855774099086491668) (lf 47830433718291)) (node (lf 175926223028272) (lf 864793387331960886) (lf 882809992917844030) (lf 175926223028272)) (node (lf 15369789635) (lf 136354072559706) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 1103489673596534846) (lf 3211569) (lf 3211569))) (node (node (lf 1319067) (lf 7822320292945868685340) (lf 7674611229068567592982) (lf 1319067)) (node (lf 126457260597442) (lf 126450951569462) (lf 972891875701358672) (lf 126457260597442)) (node (lf 7315742797) (lf 1103466580496564236) (lf 7315742797) (lf 7315742797)) (node (lf 3440987) (lf 5682263782215928414216) (lf 3440987) (lf 3440987))) (node (node (lf 1333122667527872520) (lf 125351036895272) (lf 891813892027105312) (lf 1333122667527872520)) (node (lf 100344827939109294114897932) (lf 1116998268757835840) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798647) (lf 1103500666028621846) (lf 7986798647) (lf 7986798647)) (node (lf 1026915279751708683) (lf 8191210127429340741640) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 548875) (lf 119852807847947) (lf 999873891047030792) (lf 548875)) (node (lf 97318390292645) (lf 981894675969933352) (lf 792724804888559654) (lf 97318390292645)) (node (lf 6107603027) (lf 9372062987713613070400) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 137999044902938) (lf 1007707) (lf 1007707))) (node (node (lf 139275) (lf 7113981976) (lf 909828289194442764) (lf 139275)) (node (lf 1531963) (lf 8043681230626878980140) (lf 7969885243834116915238) (lf 1531963)) (node (lf 51133398212635) (lf 16643981388) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 1130514568285077542) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 10469310492) (lf 999900282278887444) (lf 50031738724379)) (node (lf 5033746499) (lf 109956263641142) (lf 111063023288394) (lf 5033746499)) (node (lf 65428391796839) (lf 1035953265735155812) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277119) (lf 1103512763743715396) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 981870486714236956) (lf 8781541974282720559126) (lf 1335331)) (node (lf 57730333810761) (lf 8412616119798322495546) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906513073) (lf 1130514566540247052) (lf 15906513073) (lf 15906513073)) (node (lf 3359083) (lf 5903651732698609958920) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 17046683655) (lf 8191020978444014092300) (lf 1409392645)) (node (lf 3288719399) (lf 14227767336) (lf 107764488896580) (lf 3288719399)) (node (lf 12544200349672429731860) (lf 9150539933640156676168) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1941693) (lf 1130512368859136032) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 109956934729752) (lf 5903633724897170210836) (lf 1204243)) (node (lf 9224227823600260169882) (lf 116559775957036) (lf 8781505956480817807402) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 125358553464916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 1130522265135022122) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 837755296490635292) (lf 6125039690877872898070) (lf 1286173)) (node (lf 55530505183301) (lf 139646433067062) (lf 7969885260326791331908) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 1130491476527284232) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342663) (lf 134703731245130) (lf 3342663) (lf 3342663))) (node (node (lf 125355869642914) (lf 1026906484061798428) (lf 7453205266386399789082) (lf 125355869642914)) (node (lf 972891882211819716) (lf 12482953274) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2023669) (lf 1103478675661520916) (lf 2023669) (lf 2023669)) (node (lf 3408249) (lf 765702105733611528) (lf 3408249) (lf 3408249)))) (node (node (node (lf 319495) (lf 94560953106456) (lf 7305604284502109274124) (lf 319495)) (node (lf 11215908654132547092496) (lf 868392) (lf 1071965573972082758) (lf 11215908654132547092496)) (node (lf 9003002018649834291348) (lf 136352864600136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443547838) (lf 138000521789488) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5704458261) (lf 1035944469373550616) (lf 6125039689778361270292) (lf 5704458261)) (node (lf 11732417495893935570990) (lf 125355869110316) (lf 7453376415266868084784) (lf 11732417495893935570990)) (node (lf 69825364451415) (lf 15435874390) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 134702926594110) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638229) (lf 837755298369716252) (lf 972867689532555286) (lf 103914654638229)) (node (lf 1026930679425286276) (lf 1035947767908483126) (lf 8191327255104513048646) (lf 1026930679425286276)) (node (lf 13282196222757367775272) (lf 1130514566271811592) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391829) (lf 5460866824533992112136) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120685952352403462) (lf 1026915279751708712) (lf 882795697656070176) (lf 88859811120685952352403462)) (node (lf 1663170) (lf 9371972912422530613306) (lf 1663170) (lf 1663170)) (node (lf 2040053) (lf 1103478675795738646) (lf 2040053) (lf 2040053)) (node (lf 3383707) (lf 6494019600652427411464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1638537) (lf 954857684640038936) (lf 972867688861466636) (lf 1638537)) (node (lf 34638307680295) (lf 1026915279751790636) (lf 7969786164642314584102) (lf 34638307680295)) (node (lf 48934106505241) (lf 1144030862041055308) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 16845668456) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044238889312262) (lf 15435874328) (lf 972867689398337556) (lf 10256777044238889312262)) (node (lf 106115691421873) (lf 102260353220662) (lf 972881985465417790) (lf 106115691421873)) (node (lf 59930430971973) (lf 1035947768177016922) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375413) (lf 1130514569895690302) (lf 3375413) (lf 3375413))) (node (node (lf 1269911) (lf 9371846795140289593372) (lf 7674638250666331865110) (lf 1269911)) (node (lf 44535120453701) (lf 139646433312822) (lf 1071978764487688286) (lf 44535120453701)) (node (lf 7315497005) (lf 134701181403148) (lf 7315497005) (lf 7315497005)) (node (lf 3277151) (lf 6493920521460625080328) (lf 3277151) (lf 3277151))) (node (node (lf 90067113590792198824411146) (lf 139646432886824) (lf 999900283084193824) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 981890277923536960) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 137998776467478) (lf 17114783975) (lf 17114783975)) (node (lf 442379) (lf 7674728314962298044424) (lf 442379) (lf 442379))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144030862041055243) (lf 5903624713299868942348) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 1117002666804314152) (lf 972868789983707174) (lf 130303739125901)) (node (lf 14295916691) (lf 13422395464) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 1103473178908606496) (lf 2056379) (lf 2056379))) (node (node (lf 647215) (lf 954865381221548056) (lf 101164465848332) (lf 647215)) (node (lf 11585104751532957909034) (lf 9150485875051465343020) (lf 8191327237512327004198) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 1117018059967332428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 1130525563401519142) (lf 3211543) (lf 3211543))) (node (node (lf 10404369013426299748362) (lf 1144000075715117084) (lf 7453376399873705295892) (lf 10404369013426299748362)) (node (lf 13624713411) (lf 1026930672914726966) (lf 118759604682840) (lf 13624713411)) (node (lf 61029808136231) (lf 1117019159479009382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 1130517868967493702) (lf 3440961) (lf 3440961))) (node (node (lf 11208532131) (lf 85769021210652) (lf 909809595080851478) (lf 11208532131)) (node (lf 99135754527523827993837576) (lf 9371846811632964010042) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15839396016) (lf 134699570495500) (lf 15839396016) (lf 15839396016)) (node (lf 3244399) (lf 693629116385280008) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000343173) (lf 774704900767711256) (lf 738672811656265740) (lf 10000343173)) (node (lf 4228243499) (lf 119852807929896) (lf 118759605174360) (lf 4228243499)) (node (lf 119311307530437) (lf 1026930672914841672) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975227999) (lf 1103500666699710496) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10134659219) (lf 1117002666804314136) (lf 828744804740546580) (lf 10134659219)) (node (lf 12953559213) (lf 9150539918246993887276) (lf 909820590197129258) (lf 12953559213)) (node (lf 6241869909) (lf 139652204838996) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 1103486374122078256) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 954848888547098652) (lf 7674566193072293806102) (lf 15944730714125)) (node (lf 55531042086981) (lf 1035944469373550646) (lf 7969930296323065118788) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1130494775062216712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293515) (lf 1103500669920936016) (lf 3293515) (lf 3293515))) (node (node (lf 125355869642884) (lf 9150620974244193681436) (lf 7305703371390492999706) (lf 125355869642884)) (node (lf 972891882211803272) (lf 119859250413626) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2007219) (lf 1103489670777962516) (lf 2007219) (lf 2007219)) (node (lf 3506553) (lf 891802895300214792) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40133852274697) (lf 5100601368) (lf 738678309214486540) (lf 40133852274697)) (node (lf 450611) (lf 125351439925288) (lf 999913477492162640) (lf 450611)) (node (lf 48934106488855) (lf 9150611991234194735176) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 138001461313598) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 704536) (lf 7305631310497920057364) (lf 117108525670533)) (node (lf 12953575611) (lf 139649520484396) (lf 7674755358550294872112) (lf 12953575611)) (node (lf 17114587355) (lf 125351439925334) (lf 17114587355) (lf 17114587355)) (node (lf 3309867) (lf 134703731900490) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 9150422815860589019164) (lf 7305658333195195957270) (lf 103914386137229)) (node (lf 56630687899719) (lf 15301640246) (lf 8781650087062056714310) (lf 56630687899719)) (node (lf 61030076801099) (lf 1130525561388253192) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539285) (lf 6124949611188743929864) (lf 3539285) (lf 3539285))) (node (node (lf 1884327) (lf 102258474139688) (lf 828753601639006240) (lf 1884327)) (node (lf 44535388921925) (lf 1144016568390074426) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 1103486372377247766) (lf 8523817079) (lf 8523817079)) (node (lf 196619) (lf 8191147077034557440008) (lf 196619) (lf 196619)))) (node (node (node (lf 614411) (lf 1026915279751708696) (lf 828753600296828940) (lf 614411)) (node (lf 65425170161703) (lf 7084387488397454164012) (lf 891813892429758502) (lf 65425170161703)) (node (lf 66526426865689) (lf 126450683002956) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 1130496976098770982) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 1144039658134208536) (lf 828753600833699860) (lf 13745439023113)) (node (lf 106115691323553) (lf 1035930175722176566) (lf 891820490707484740) (lf 106115691323553)) (node (lf 1603340847750594628) (lf 1144034160576118874) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3506485) (lf 1103503967247908926) (lf 3506485) (lf 3506485))) (node (node (lf 1826967) (lf 1026906483658948636) (lf 936849887629803542) (lf 1826967)) (node (lf 48933703852103) (lf 8043645209526441345082) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 1130494775330652172) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 7674512142180183867400) (lf 3391845) (lf 3391845))) (node (node (lf 102815948431523) (lf 981886979388424232) (lf 7674728328156437577760) (lf 102815948431523)) (node (lf 6375989319) (lf 8486484164185122619456) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264484952) (lf 1130494776270176282) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 954865381221548043) (lf 7674737322161552801800) (lf 954865381221548043) (lf 954865381221548043)))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217803) (lf 7969903241739952013320) (lf 155653)) (node (lf 12483649698) (lf 1144016568389681192) (lf 8781541979780278698016) (lf 12483649698)) (node (lf 12396576851988690042896) (lf 136352327729216) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708437720) (lf 1130507970409906202) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 81000834017446539126980612) (lf 105557411676184) (lf 7453250294686092181516) (lf 81000834017446539126980612)) (node (lf 11437512780695877238806) (lf 8412553061706957799468) (lf 101166210678822) (lf 11437512780695877238806)) (node (lf 14564360392) (lf 1026940568519524428) (lf 14564360392) (lf 14564360392)) (node (lf 3162383) (lf 1103486373450989606) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 85765531172892) (lf 7969786154746709934100) (lf 18143619751945)) (node (lf 869299194305118384) (lf 981890277923356726) (lf 936857586492899398) (lf 869299194305118384)) (node (lf 1099008066820260036) (lf 139653278580836) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359035) (lf 1103490773510832196) (lf 3359035) (lf 3359035))) (node (node (lf 35736342700049) (lf 8043735265026314502172) (lf 7674728322658879438870) (lf 35736342700049)) (node (lf 57729259986953) (lf 9150449853951027707962) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 101164466003980) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359079) (lf 6124994647185017716744) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 119853881704455) (lf 828743704692031500) (lf 1597587)) (node (lf 6936768500368374268044) (lf 622632) (lf 101166882258992) (lf 6936768500368374268044)) (node (lf 48933972369429) (lf 1144024264971223112) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 1130500274231050272) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 954868679756480536) (lf 7969885229540465754124) (lf 5435957261)) (node (lf 105015911276715) (lf 1026915279751970860) (lf 7305703380186586021930) (lf 105015911276715)) (node (lf 121510733439179) (lf 1144050653250650188) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408153) (lf 1130500274902138922) (lf 3408153) (lf 3408153))) (node (node (lf 120407060603027) (lf 774704903586414620) (lf 7674755343157132083220) (lf 120407060603027)) (node (lf 15235342531) (lf 5771984950) (lf 7674737351848366751806) (lf 15235342531)) (node (lf 108203214782563297027211302) (lf 1130484879457419272) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260741) (lf 1103512763877933126) (lf 3260741) (lf 3260741))) (node (node (lf 12013854883) (lf 9150566931048665137180) (lf 972859989864153110) (lf 12013854883)) (node (lf 119311039013063) (lf 102261695545402) (lf 119311039013063) (lf 119311039013063)) (node (lf 1007715) (lf 1130485979774369812) (lf 1007715) (lf 1007715)) (node (lf 3359091) (lf 7231844327605877866504) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 85767678558232) (lf 7674521151578461880332) (lf 13221601413)) (node (lf 1450033) (lf 14630469672) (lf 104464611344446) (lf 1450033)) (node (lf 121510599237781) (lf 8486484168583169130568) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902398014) (lf 1103512761327796256) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013723795) (lf 126450682920984) (lf 738675011216424980) (lf 12013723795)) (node (lf 35738356244535) (lf 1035922479141011500) (lf 936849889374634032) (lf 35738356244535)) (node (lf 6241755165) (lf 1035944469642133588) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 1130514568956166192) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 1035913683047727132) (lf 792723704437407766) (lf 88521223397525)) (node (lf 125908377182403) (lf 125351037157430) (lf 7674755370644922777670) (lf 125908377182403)) (node (lf 66527500754985) (lf 134702523547656) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539277) (lf 134704670769240) (lf 3539277) (lf 3539277))) (node (node (lf 56628003282983) (lf 94561624227880) (lf 7453340374375221149722) (lf 56628003282983)) (node (lf 58829979639883) (lf 9371927876426256826426) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 1130488178931875862) (lf 2056419) (lf 2056419)) (node (lf 3391869) (lf 828753600028393480) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605864921497911300) (lf 125351036780568) (lf 7453205258689818394636) (lf 79791760605864921497911300)) (node (lf 12550824099) (lf 1144050653250650152) (lf 122056797388894) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1144024264971468872) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3318163) (lf 134703731736650) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 139646433148952) (lf 765702106538917908) (lf 954848892909928580)) (node (lf 1581121) (lf 1116987273641803820) (lf 8781587024572645507120) (lf 1581121)) (node (lf 7181492323) (lf 125358956118106) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 138003608961118) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615939724) (lf 8412580074508629049372) (lf 8781397859094644441110) (lf 8117414157133615939724)) (node (lf 127007083520195) (lf 1035953265466703926) (lf 8191327257303536304202) (lf 127007083520195)) (node (lf 109412288167125515646877738) (lf 666609718919331852) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3178841) (lf 7969624018563054534664) (lf 3178841) (lf 3178841))) (node (node (lf 57727649128457) (lf 5771804712) (lf 792721502327144480) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 954868679756578880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800663) (lf 1130514567211335702) (lf 8523800663) (lf 8523800663)) (node (lf 327691) (lf 972878683709308936) (lf 327691) (lf 327691))))) (node (node (node (node (lf 286727) (lf 1144019866924613643) (lf 936823496263729160) (lf 286727)) (node (lf 1351139265060642858) (lf 1144019866924613672) (lf 936836690403262496) (lf 1351139265060642858)) (node (lf 1712328) (lf 9371981922920320254016) (lf 1712328) (lf 1712328)) (node (lf 2056315) (lf 1130514567479771162) (lf 2056315) (lf 2056315))) (node (node (lf 11543879812) (lf 442392) (lf 855785093665898508) (lf 11543879812)) (node (lf 2031801) (lf 9150449846254446313516) (lf 855775195645329446) (lf 2031801)) (node (lf 1794139) (lf 15301640268) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 1103490771497566246) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421454868) (lf 85767007567900) (lf 891813891221798932) (lf 10330573015638421454868)) (node (lf 1597507) (lf 105560230330422) (lf 936859785516154954) (lf 1597507)) (node (lf 1099008066820014244) (lf 16643981418) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522875) (lf 1103503967650562116) (lf 3522875) (lf 3522875))) (node (node (lf 1297071879269580816) (lf 954848890023739420) (lf 7969885235038023893014) (lf 1297071879269580816)) (node (lf 57730333745221) (lf 900822185827434554) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960209) (lf 1103489670241091596) (lf 16040960209) (lf 16040960209)) (node (lf 3228009) (lf 7674521149379438624776) (lf 3228009) (lf 3228009)))) (node (node (node (lf 872488965) (lf 868363) (lf 7453151215494289850380) (lf 872488965)) (node (lf 8707709974640019669132) (lf 136347495530536) (lf 96768029950000) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 8412670170690432434248) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 1130507970812559392) (lf 2007261) (lf 2007261))) (node (node (lf 3288604689) (lf 1144019866924613656) (lf 909804097522712588) (lf 3288604689)) (node (lf 9224227824150620029082) (lf 1144008871808434220) (lf 972878685991010346) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 1117009263874195540) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 1130512369530224682) (lf 3244315) (lf 3244315))) (node (node (lf 14698373275) (lf 774704904928591900) (lf 8781623037976501747732) (lf 14698373275)) (node (lf 42336097181763) (lf 126450682921014) (lf 7969930293024530235454) (lf 42336097181763)) (node (lf 135805726941351) (lf 1103466580228128776) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 1103500669518282826) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565667) (lf 136349911810076) (lf 828750302701420570) (lf 125905692565667)) (node (lf 114912455598217) (lf 9150539925943575281722) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 137999716352020) (lf 811059) (lf 811059)) (node (lf 3506547) (lf 8191075019440519381000) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7231862348606289805445) (lf 1035913683047514136) (lf 6272586616372495335436) (lf 7231862348606289805445)) (node (lf 11215841098488869093392) (lf 1144034160575987752) (lf 107763146227780) (lf 11215841098488869093392)) (node (lf 9003002018649834406036) (lf 125357748158536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310257855) (lf 134701584252970) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220629) (lf 981901273039798296) (lf 7305604288900155785236) (lf 1220629)) (node (lf 34638576148527) (lf 119858310889516) (lf 7969849220534656024624) (lf 34638576148527)) (node (lf 121510666338460) (lf 119853881704534) (lf 121510666338460) (lf 121510666338460)) (node (lf 3408169) (lf 134701986414640) (lf 3408169) (lf 3408169))) (node (node (lf 103914386186381) (lf 7379535384781250838556) (lf 891802896239738902) (lf 103914386186381)) (node (lf 125908377182341) (lf 139646433148982) (lf 7969930297422576746566) (lf 125908377182341)) (node (lf 57731139051561) (lf 1103489669972656136) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260753) (lf 1130534363252768862) (lf 3260753) (lf 3260753))) (node (node (lf 88859811084653856798556166) (lf 94563771711528) (lf 7674737332057157451802) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 139650460008506) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 137999716368406) (lf 1859763) (lf 1859763)) (node (lf 3506557) (lf 8191102041038283653128) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13422895236) (lf 837764092583575576) (lf 101166076755980) (lf 13422895236)) (node (lf 20669939732) (lf 954857684640120876) (lf 828759099599880230) (lf 20669939732)) (node (lf 66526426882133) (lf 1035944469373550668) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 138003608797278) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 1117012562409111576) (lf 882795696850763796) (lf 47832447000599)) (node (lf 175926223028256) (lf 900822184887795766) (lf 891817192172601406) (lf 175926223028256)) (node (lf 15369789603) (lf 139652607492186) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 1130511271360757822) (lf 3244337) (lf 3244337))) (node (node (lf 1319063) (lf 109961632350236) (lf 7969759134248457289750) (lf 1319063)) (node (lf 15436677319) (lf 1117019159478976566) (lf 8781623070961850581072) (lf 15436677319)) (node (lf 7315742765) (lf 1130488178260787212) (lf 7315742765) (lf 7315742765)) (node (lf 3473755) (lf 5903624711100845686792) (lf 3473755) (lf 3473755))) (node (node (lf 1400875) (lf 126450682740776) (lf 909828290536620064) (lf 1400875)) (node (lf 5436465227) (lf 954868679890862144) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 1130522263792844822) (lf 7986667575) (lf 7986667575)) (node (lf 94565113888779) (lf 855758702970912776) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 286739) (lf 622603) (lf 1071931485487693832) (lf 286739)) (node (lf 97318390292621) (lf 13422362664) (lf 101166211170342) (lf 97318390292621)) (node (lf 6107619411) (lf 954873077803089992) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 1130534358689366042) (lf 1007675) (lf 1007675))) (node (node (lf 385041) (lf 139646432886808) (lf 936849886958714892) (lf 385041)) (node (lf 34638576115739) (lf 109962706092076) (lf 8191246172719034187814) (lf 34638576115739)) (node (lf 52232909905947) (lf 17046683724) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 1130517866820010022) (lf 3227925) (lf 3227925))) (node (node (lf 10404224881745549475850) (lf 1026906483658653724) (lf 101165002719252) (lf 10404224881745549475850)) (node (lf 5570650179) (lf 109956934729782) (lf 972891881070067792) (lf 5570650179)) (node (lf 61029942616135) (lf 9371981942711529554020) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 1130534361507938372) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 10469687324) (lf 7674755344256643710998) (lf 2886000675)) (node (lf 48933703852041) (lf 8486403096093294919738) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973843152) (lf 1103496267310956556) (lf 15973843152) (lf 15973843152)) (node (lf 3391851) (lf 828747002958528520) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 17046683659) (lf 666609717644263436) (lf 4630618117)) (node (lf 4228259887) (lf 1026937269984591912) (lf 108864000524358) (lf 4228259887)) (node (lf 12544200348022960848916) (lf 9371900862525073948744) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1810621) (lf 1103492970118201376) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 13422362648) (lf 738672812193136660) (lf 1543675923)) (node (lf 12953559227) (lf 8412670155297269645356) (lf 7969885246033140170794) (lf 12953559227)) (node (lf 9224362949183415074970) (lf 126458065109076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 1130525563669954602) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 864776894657511452) (lf 6493974572352735019030) (lf 18143888236565)) (node (lf 42336097181701) (lf 981901273039798326) (lf 891820485338775620) (lf 42336097181701)) (node (lf 1071983720075411622) (lf 134701181370376) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424585) (lf 138002266128458) (lf 3424585) (lf 3424585))) (node (node (lf 1026915284114751620) (lf 9150611967044938924060) (lf 7969714100451206758426) (lf 1026915284114751620)) (node (lf 936859236700815496) (lf 102261695627322) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056437) (lf 134702523645972) (lf 2056437) (lf 2056437)) (node (lf 3424633) (lf 792723703497883656) (lf 3424633) (lf 3424633)))) (node (node (node (lf 581639) (lf 3624206360) (lf 7453178237092054122508) (lf 581639)) (node (lf 12953460909) (lf 16643981352) (lf 936859784173977674) (lf 12953460909)) (node (lf 48934106587207) (lf 139651399532616) (lf 48934106587207) (lf 48934106587207)) (node (lf 1148555359906676926) (lf 16443179172) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5704491029) (lf 1117009263874179096) (lf 6493974571253223391252) (lf 5704491029)) (node (lf 11732696719620923932718) (lf 126455380754476) (lf 7674737344151785357360) (lf 11732696719620923932718)) (node (lf 69825364451407) (lf 868438) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 138001461477438) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682645) (lf 8043618171436002656284) (lf 90170020659222) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 119853881704502) (lf 972886378143219782) (lf 1026937276495052932)) (node (lf 13282196222757233557544) (lf 1130517864806744072) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424597) (lf 5682227753418909384712) (lf 3424597) (lf 3424597))) (node (node (lf 1368226) (lf 94565113888808) (lf 972867690203643936) (lf 1368226)) (node (lf 1786059) (lf 1035930175990972474) (lf 1786059) (lf 1786059)) (node (lf 2007269) (lf 1130500273559961622) (lf 2007269) (lf 2007269)) (node (lf 3408255) (lf 828759097586614280) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 94563771711512) (lf 999889286625738764) (lf 106507)) (node (lf 34638307680279) (lf 94565113970732) (lf 8191147093527231856678) (lf 34638307680279)) (node (lf 66526426882073) (lf 119852807929932) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 134706147655790) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044238822162438) (lf 868376) (lf 999889287162609684) (lf 10256777044238822162438)) (node (lf 106115691421857) (lf 981886979388424246) (lf 999903583229689918) (lf 106115691421857)) (node (lf 13134568226422340206660) (lf 9150621008329054142554) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3391797) (lf 1130517868430622782) (lf 3391797) (lf 3391797))) (node (node (lf 1564827) (lf 954848888547278876) (lf 7969786155846221561878) (lf 1564827)) (node (lf 48933166964805) (lf 1144050653250650166) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 90169349726220) (lf 1941733) (lf 1941733)) (node (lf 3318163) (lf 828743704423596040) (lf 3318163) (lf 3318163))) (node (node (lf 90068884478223274941366282) (lf 864793387331960872) (lf 101165808025632) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 12885606464) (lf 5302214727) (lf 5302214727)) (node (lf 139654621749478) (lf 1130534358420930582) (lf 139654621749478) (lf 139654621749478)) (node (lf 139646432886795) (lf 7969876220142187741192) (lf 139646432886795) (lf 139646432886795))))) (node (node (node (node (lf 1204357) (lf 704523) (lf 738671712144621580) (lf 1204357)) (node (lf 103915728511141) (lf 1144024264971190312) (lf 91270471811110) (lf 103915728511141)) (node (lf 14698569923) (lf 1026930672914759752) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 1130494776672829472) (lf 1007725) (lf 1007725))) (node (node (lf 9961593105863934033926) (lf 12482723864) (lf 7305766414088694906892) (lf 9961593105863934033926)) (node (lf 11585104751532957909018) (lf 9371846803936382615596) (lf 972868785957175334) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 1144039658134208588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 134701315325990) (lf 3227927) (lf 3227927))) (node (node (lf 10537361555) (lf 774704901438930972) (lf 7674737328758622568468) (lf 10537361555)) (node (lf 14161584323) (lf 109958276907062) (lf 1071975470918910040) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 1144040757645885542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 1103500669249847366) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 1116978477548617756) (lf 8781559988681230073878) (lf 11476967587)) (node (lf 99135754527527676485877768) (lf 981886979388571706) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1007735) (lf 137998105378828) (lf 1007735) (lf 1007735)) (node (lf 3285391) (lf 738678308946051080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 85765531074584) (lf 6272568601973985820684) (lf 11074084997)) (node (lf 7449468971) (lf 704552) (lf 12349374568) (lf 7449468971)) (node (lf 119311307530389) (lf 1035937872303800392) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975227967) (lf 1103503965234642976) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10403094675) (lf 116553870311448) (lf 7674521155976508391444) (lf 10403094675)) (node (lf 12953559197) (lf 9371900847131911159852) (lf 999892582744703018) (lf 12953559197)) (node (lf 6241869901) (lf 8486529211176512684116) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 1130507971886301232) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 85767678771228) (lf 7969714098252183502870) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 116555346772022) (lf 8191291225207982391364) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 1103475376321282056) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 1130525566220091472) (lf 3375437) (lf 3375437))) (node (node (lf 1368103) (lf 9371981903129110954012) (lf 7453277323980437848090) (lf 1368103)) (node (lf 1663051) (lf 8412697184591615311930) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130514567077117972) (lf 2056439) (lf 2056439)) (node (lf 3539321) (lf 972867688593031176) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926016521) (lf 116553870016536) (lf 6125039685380314759180) (lf 40134926016521)) (node (lf 483379) (lf 1144039658134208552) (lf 114360215994448) (lf 483379)) (node (lf 47834326425623) (lf 9371972920119112007752) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 134703329083460) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 125351037157400) (lf 7674566191972782178324) (lf 85771907383428)) (node (lf 140200686117051) (lf 1026915280154820652) (lf 7969903263730184568880) (lf 140200686117051)) (node (lf 17047478490) (lf 1117019159478976598) (lf 17047478490) (lf 17047478490)) (node (lf 3326251) (lf 111063023444042) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 7379562406379015110684) (lf 7453232285785140805654) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 15435874358) (lf 7969930299621600002122) (lf 98530627489893313900199942)) (node (lf 61030076801067) (lf 134699302060040) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359063) (lf 6493884492663606050824) (lf 3359063) (lf 3359063))) (node (node (lf 15436406946) (lf 105557411676200) (lf 7969741125347505913888) (lf 15436406946)) (node (lf 44535388921869) (lf 9372062984415078187066) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 1130507970141470742) (lf 8121147495) (lf 8121147495)) (node (lf 10469212171) (lf 855785093397463048) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1155085) (lf 1035922479140667416) (lf 7453232280287582666764) (lf 1155085)) (node (lf 65425170161687) (lf 7379535393577343860780) (lf 909828290939273254) (lf 65425170161687)) (node (lf 66526426767385) (lf 7114244172) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 1103478676869480486) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 1144040757645852696) (lf 7305658332095684329492) (lf 48929945346069)) (node (lf 106115557171377) (lf 102261695397942) (lf 909834889216999492) (lf 106115557171377)) (node (lf 1603340847951945796) (lf 9372063002007264231514) (lf 1603340847951945796) (lf 1603340847951945796)) (node (lf 3522869) (lf 1130525565012131902) (lf 3522869) (lf 3522869))) (node (node (lf 1827007) (lf 1035913683047907356) (lf 972878684648833046) (lf 1827007)) (node (lf 57729796874311) (lf 105565599039546) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324327) (lf 1103475376589717516) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424613) (lf 7969660047360073564168) (lf 3424613) (lf 3424613))) (node (node (lf 102266125508770) (lf 12482723880) (lf 882793494874718240) (lf 102266125508770)) (node (lf 7449731143) (lf 981890278997311552) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 1130496975293464602) (lf 206716307161192) (lf 206716307161192)) (node (lf 102260353220619) (lf 7969885227341442498568) (lf 102260353220619) (lf 102260353220619)))))) (node (node (node (node (node (lf 286725) (lf 1144016568389681163) (lf 909801898499457032) (lf 286725)) (node (lf 1417261) (lf 981890277923356712) (lf 7674755349754201849888) (lf 1417261)) (node (lf 12396576851988690042896) (lf 139650862661696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905708437688) (lf 1103489671180615706) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 95118293049477) (lf 5100716056) (lf 8191120057635816423436) (lf 95118293049477)) (node (lf 1573049) (lf 837764095804915756) (lf 1071957877524906022) (lf 1573049)) (node (lf 16644776148) (lf 119853881704524) (lf 16644776148) (lf 16644776148)) (node (lf 3211535) (lf 1130507971215212582) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 837755296490520604) (lf 792714905257377812) (lf 48930482233365)) (node (lf 869299194305118368) (lf 12885426230) (lf 972886383511928902) (lf 869299194305118368)) (node (lf 1099008066820260004) (lf 15435907174) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391803) (lf 1130514570298343492) (lf 3391803) (lf 3391803))) (node (node (lf 10625612834976674545680) (lf 116558702215196) (lf 7969876227838769135638) (lf 10625612834976674545680)) (node (lf 48933703852101) (lf 9371810782835944980538) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538181550126) (lf 138001058463756) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424615) (lf 6493929528659879837704) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 1144034160575987723) (lf 7010429357724455305228) (lf 1597603)) (node (lf 8707709976289488486564) (lf 125351037075496) (lf 891809494249029680) (lf 8707709976289488486564)) (node (lf 46734814781461) (lf 954873077937373256) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056413) (lf 134702523744288) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 105558888153112) (lf 8781541968785162420236) (lf 2214731785)) (node (lf 105015911276699) (lf 1035922479140929580) (lf 7969786166841337839658) (lf 105015911276699)) (node (lf 121510733439131) (lf 981901273039814740) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490073) (lf 138001058709546) (lf 3490073) (lf 3490073))) (node (node (lf 120409073885339) (lf 8043555121041219354652) (lf 7969903248337021779988) (lf 120409073885339)) (node (lf 14161633475) (lf 119852807847990) (lf 8781541996272953114686) (lf 14161633475)) (node (lf 131407143526599) (lf 1103464381204840456) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 1130534361642156102) (lf 3342661) (lf 3342661))) (node (node (lf 15235080355) (lf 125354795368476) (lf 8781623039076013375510) (lf 15235080355)) (node (lf 114912455614601) (lf 1116994970222952506) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007699) (lf 1130488178797658132) (lf 1007699) (lf 1007699)) (node (lf 3391859) (lf 7305631303900850290696) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 981870486713761816) (lf 7969669056758351577100) (lf 11074183301)) (node (lf 35737416622121) (lf 1035947767908483112) (lf 936856485639094340) (lf 35737416622121)) (node (lf 119311307415701) (lf 981894677043822664) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544365527102) (lf 1130534359092019232) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161207443) (lf 136347495530520) (lf 6125012668180596998164) (lf 14161207443)) (node (lf 35738356244527) (lf 94565114232876) (lf 972878686393663536) (lf 35738356244527)) (node (lf 14832853205) (lf 1117009263874359380) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 1103500667773452336) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397517) (lf 85769020948508) (lf 101166076837910) (lf 88521223397517)) (node (lf 125908377215173) (lf 126450683002934) (lf 7969903275824812474438) (lf 125908377215173)) (node (lf 57731273269289) (lf 138001058430984) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178833) (lf 118755511042136) (lf 3178833) (lf 3178833))) (node (node (lf 56628540153895) (lf 837764092583575592) (lf 7674728324857902694426) (lf 56628540153895)) (node (lf 58829979607107) (lf 125356808634426) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 1103469879702585366) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 7010510420318724866056) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 126450682626072) (lf 7969714092754625363980) (lf 79791760605869319544422404)) (node (lf 12550824083) (lf 837764092583657516) (lf 130852890460264) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 116554004594764) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3350935) (lf 138002266619978) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747780) (lf 14630469656) (lf 792723704303190036) (lf 116558702747780)) (node (lf 35738356162593) (lf 1144008871808679980) (lf 972874283515314224) (lf 35738356162593)) (node (lf 6913024035) (lf 126458467762266) (lf 6913024035) (lf 6913024035)) (node (lf 3522861) (lf 16443179112) (lf 3522861) (lf 3522861))) (node (node (lf 8117414155484147122316) (lf 9150449837458353291292) (lf 7305676347593705472022) (lf 8117414155484147122316)) (node (lf 13423403202) (lf 125351439925302) (lf 8781623067663315697738) (lf 13423403202)) (node (lf 1941613) (lf 1130484879725854732) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 630578721601978376) (lf 3359067) (lf 3359067))) (node (node (lf 1333122667527872550) (lf 119852807667752) (lf 855785095008075808) (lf 1333122667527872550)) (node (lf 100344827939109294114947084) (lf 12885524544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523800631) (lf 1103496267982045206) (lf 8523800631) (lf 8523800631)) (node (lf 837764092583575559) (lf 999900281473581064) (lf 837764092583575559) (lf 837764092583575559))))) (node (node (node (node (lf 155659) (lf 954873077803057159) (lf 8191327221019652587528) (lf 155659)) (node (lf 1351139264859291660) (lf 109956263641128) (lf 8781623044573571514400) (lf 1351139264859291660)) (node (lf 1728595) (lf 1116998268758081600) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 1130517866014703642) (lf 1040507) (lf 1040507))) (node (node (lf 11544002701) (lf 125351036895256) (lf 882806691430170636) (lf 11544002701)) (node (lf 16644571321) (lf 900814488574951468) (lf 7674728331454972461094) (lf 16644571321)) (node (lf 52233044189259) (lf 15435874380) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 1130512369261789222) (lf 3326223) (lf 3326223))) (node (node (lf 10330573011789929414664) (lf 954848888546983964) (lf 936849887495585812) (lf 10330573011789929414664)) (node (lf 4765294659) (lf 1116998268757737526) (lf 972888582535184458) (lf 4765294659)) (node (lf 1892455) (lf 17046683754) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 1130525565414785092) (lf 3162431) (lf 3162431))) (node (node (lf 12953329821) (lf 9150539909450900865052) (lf 8191246163922941165590) (lf 12953329821)) (node (lf 48933166948361) (lf 8043681238323460374586) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960177) (lf 1130512367516958732) (lf 16040960177) (lf 16040960177)) (node (lf 3309929) (lf 7969669054559328321544) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 16643981319) (lf 7674512144379207122956) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 139646433067048) (lf 1071953479344177200) (lf 8707709976289488437388)) (node (lf 51132995510293) (lf 8486457146985404858440) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 1103489671583268896) (lf 2007229) (lf 2007229))) (node (node (lf 5436088337) (lf 109956263641112) (lf 8781559983183671934988) (lf 5436088337)) (node (lf 9224227824150619963546) (lf 954857684774584364) (lf 7305766430581369323562) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 119860995244116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 1130514568553513002) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 9150359765465805717532) (lf 828747003898052630) (lf 120409073868947)) (node (lf 46734143692867) (lf 7114162230) (lf 999903577860980798) (lf 46734143692867)) (node (lf 131407143297191) (lf 1130488177992351752) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 1130522267282505802) (lf 3260743) (lf 3260743))) (node (node (lf 125905692565637) (lf 139648446742556) (lf 7010483408616565243930) (lf 125905692565637)) (node (lf 119310502109321) (lf 9371900854828492554298) (lf 119310502109321) (lf 119310502109321)) (node (lf 679987) (lf 1130494775867523092) (lf 679987) (lf 679987)) (node (lf 3252619) (lf 720650714149552136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 85769020735512) (lf 828747003226963980) (lf 73735)) (node (lf 11215908654132681342992) (lf 15301640232) (lf 972886382169751622) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 126457259802696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443678942) (lf 138000119136298) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1946361877) (lf 14227767320) (lf 7969687075554907602964) (lf 1946361877)) (node (lf 69823216705591) (lf 981879283881033772) (lf 855780693203468336) (lf 69823216705591)) (node (lf 1826911) (lf 1144034160575987798) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 138000521297968) (lf 3457321) (lf 3457321))) (node (node (lf 121506572230797) (lf 837755297698627612) (lf 909817294749253654) (lf 121506572230797)) (node (lf 1026937276696404162) (lf 14630469686) (lf 936857581124190278) (lf 1026937276696404162)) (node (lf 66527500509225) (lf 1130511267736879112) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342673) (lf 134706147213416) (lf 3342673) (lf 3342673))) (node (node (lf 88859811120682653817520134) (lf 981879282806915112) (lf 936833391868379162) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 8486529196882861523002) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 1130494776001740822) (lf 1728691) (lf 1728691)) (node (lf 3539325) (lf 747672311913824264) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13422895236) (lf 900814488306286616) (lf 891802895568650252) (lf 13422895236)) (node (lf 20669939732) (lf 94563771793452) (lf 7010555472807673069606) (lf 20669939732)) (node (lf 48934106603545) (lf 116555346772044) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 16443015272) (lf 3178761) (lf 3178761))) (node (node (lf 10256632912558071889926) (lf 1144034160575987736) (lf 891802896105521172) (lf 10256632912558071889926)) (node (lf 175926222913568) (lf 102259682132022) (lf 909831590682116158) (lf 175926222913568)) (node (lf 1035953273856082082) (lf 1026940568922259546) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260721) (lf 1103490773108179006) (lf 3260721) (lf 3260721))) (node (node (lf 1564833) (lf 8412616103305648078876) (lf 7305703369191469744150) (lf 1564833)) (node (lf 15436669122) (lf 1144040757645852726) (lf 999913473465630800) (lf 15436669122)) (node (lf 7315693645) (lf 1103469879031496716) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 738671711876186120) (lf 3490139) (lf 3490139))) (node (node (lf 58827831877675) (lf 7113981992) (lf 936849888300892192) (lf 58827831877675)) (node (lf 5436465223) (lf 116561118134336) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 1130525562327777302) (lf 17114800375) (lf 17114800375)) (node (lf 105557411676171) (lf 7305793433487435923464) (lf 105557411676171) (lf 105557411676171))))) (node (node (node (node (lf 548883) (lf 125351037075467) (lf 5534689831825006821388) (lf 548883)) (node (lf 103915460059301) (lf 1026930672914726952) (lf 855775199671861286) (lf 103915460059301)) (node (lf 14698586323) (lf 109956934762568) (lf 14698586323) (lf 14698586323)) (node (lf 2089211) (lf 134701181567008) (lf 2089211) (lf 2089211))) (node (node (lf 647185) (lf 864793387331960856) (lf 972878683977744396) (lf 647185)) (node (lf 34638576050203) (lf 8412616112101741101100) (lf 891803992664358950) (lf 34638576050203)) (node (lf 52232909840411) (lf 1035953265466703948) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 1103500667102363686) (lf 3277077) (lf 3277077))) (node (node (lf 10404368996933625331722) (lf 85769020833820) (lf 7453367392674450538516) (lf 10404368996933625331722)) (node (lf 6644392003) (lf 981894675969933366) (lf 114361558171728) (lf 6644392003)) (node (lf 61029942616103) (lf 1117018059967381604) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 1130514570432561222) (lf 3375425) (lf 3375425))) (node (node (lf 3422904355) (lf 1026906483659030556) (lf 7969903249436533407766) (lf 3422904355)) (node (lf 57729796874249) (lf 900822187169611834) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973843120) (lf 1103503963892465676) (lf 15973843120) (lf 15973843120)) (node (lf 3441003) (lf 7231817306008113594376) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 125351439925259) (lf 8781316788803793485836) (lf 4630683653)) (node (lf 7449485359) (lf 1035944469373550632) (lf 111063023779914) (lf 7449485359)) (node (lf 12544200349672429617172) (lf 981894675970048072) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1126034063100707004) (lf 1130514567882424352) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1812111379) (lf 1026930672914726936) (lf 6124994653782087483412) (lf 1812111379)) (node (lf 12685107373) (lf 8486457131592242069548) (lf 8781541985277836836906) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 14227947604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 138000118644778) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 900805692213346332) (lf 828750302432985110) (lf 18143888236557)) (node (lf 55531042054213) (lf 14227767350) (lf 7674755369545411149892) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 137999716253704) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457353) (lf 1103512764146368586) (lf 3457353) (lf 3457353))) (node (node (lf 125355399856260) (lf 9371972895929856196636) (lf 828753601236353050) (lf 125355399856260)) (node (lf 972888033719779464) (lf 1116994970223034426) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007267) (lf 1103486372243030036) (lf 2007267) (lf 2007267)) (node (lf 3449251) (lf 101166076723208) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 105557411561496) (lf 7969687071156861091852) (lf 1122313)) (node (lf 12886352044) (lf 17046683688) (lf 972888581193007178) (lf 12886352044)) (node (lf 52232775721031) (lf 8486529204579442917448) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 12349374587) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 1144030862041055256) (lf 828750302298767380) (lf 83418980732527781374738436)) (node (lf 11732696719620923899950) (lf 11543593004) (lf 7969885249331675054128) (lf 11732696719620923899950)) (node (lf 69825364418639) (lf 16643981398) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 134703329247300) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638221) (lf 102265050841116) (lf 6494001593950499291158) (lf 103914654638221)) (node (lf 1026937276696404100) (lf 1117012562409111606) (lf 8781623065464292442182) (lf 1026937276696404100)) (node (lf 61030211084363) (lf 1103500665089097736) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473749) (lf 5903588682303826657288) (lf 3473749) (lf 3473749))) (node (node (lf 15436406946) (lf 1116987273641295912) (lf 90170691747872) (lf 15436406946)) (node (lf 14631395522) (lf 9371981919621785370682) (lf 14631395522) (lf 14631395522)) (node (lf 2007253) (lf 134702523662358) (lf 2007253) (lf 2007253)) (node (lf 3441023) (lf 7010555456314998652936) (lf 3441023) (lf 3441023)))) (node (node (node (lf 221195) (lf 981879282806915096) (lf 90169349570572) (lf 221195)) (node (lf 30239992635415) (lf 1116987273641377836) (lf 855785095410728998) (lf 30239992635415)) (node (lf 66526426865737) (lf 704588) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 138004682539118) (lf 3293449) (lf 3293449))) (node (node (lf 1237138) (lf 16643981336) (lf 90169886441492) (lf 1237138)) (node (lf 106115691389105) (lf 12482723894) (lf 104465953521726) (lf 106115691389105)) (node (lf 1603340847951945826) (lf 9371981937213971415130) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3424565) (lf 1103500668712976446) (lf 3424565) (lf 3424565))) (node (node (lf 1826971) (lf 85767678951452) (lf 792716004769005590) (lf 1826971)) (node (lf 57729259987013) (lf 864793388137316410) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941677) (lf 137999716286476) (lf 1941677) (lf 1941677)) (node (lf 3514795) (lf 7305577260705321746440) (lf 3514795) (lf 3514795))) (node (node (lf 90068884532267570048622602) (lf 900822184887795752) (lf 7305793446681575456800) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 119859653066816) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 1130491477735243802) (lf 2039929) (lf 2039929)) (node (lf 864793387331960843) (lf 8191237149027105013768) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 1335429) (lf 139646433148939) (lf 6124985642184786214924) (lf 1335429)) (node (lf 97318390243469) (lf 116553870311464) (lf 891806195714146346) (lf 97318390243469)) (node (lf 14698569875) (lf 1035937872303718472) (lf 14698569875) (lf 14698569875)) (node (lf 1007709) (lf 1103475377931894816) (lf 1007709) (lf 1007709))) (node (node (lf 1140957193) (lf 102261695397912) (lf 7453340366678639755276) (lf 1140957193)) (node (lf 11585104751532957843482) (lf 954857684640301100) (lf 8781623047872106397734) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 126450951569484) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 137999850209318) (lf 3277079) (lf 3277079))) (node (node (lf 12550643867) (lf 7379472334386467536924) (lf 7969885233938512265236) (lf 12550643867)) (node (lf 15235326147) (lf 1117002666804314166) (lf 130854232637544) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 1144050653250650218) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 1130525565549002822) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 1144000075715493916) (lf 7969930271034297679894) (lf 12013838499)) (node (lf 114912455614661) (lf 12482871354) (lf 114912455614661) (lf 114912455614661)) (node (lf 974947) (lf 1103512759985618956) (lf 974947) (lf 974947)) (node (lf 3309935) (lf 6125039683181291503624) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221568645) (lf 837755296490422296) (lf 7231799293808627335180) (lf 13221568645)) (node (lf 4228243495) (lf 125351037157416) (lf 130854233079918) (lf 4228243495)) (node (lf 121510330785989) (lf 109958277021768) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438225983) (lf 1130525562998865952) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 5771984920) (lf 7969669061156398088212) (lf 12013707411)) (node (lf 12684992669) (lf 981879282807259180) (lf 855785096081817648) (lf 12684992669)) (node (lf 6241869853) (lf 1026937270387376212) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 1103489672657010736) (lf 3244321) (lf 3244321))) (node (node (lf 51129505521677) (lf 981870486713974812) (lf 720658410730946582) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 1117009263874179126) (lf 936856481612562500) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 1130496974085505032) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440973) (lf 138002668781648) (lf 3440973) (lf 3440973))) (node (node (lf 30239321546787) (lf 1116978477548781596) (lf 7969786158045244817434) (lf 30239321546787)) (node (lf 50033081294923) (lf 8486484160886587736122) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 1103496267847827476) (lf 2023651) (lf 2023651)) (node (lf 3187075) (lf 999889286357303304) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 5771690008) (lf 828750301761896460) (lf 40134926082057)) (node (lf 417827) (lf 1144040757645852712) (lf 999917875538673752) (lf 417827)) (node (lf 52232641372183) (lf 1035937872572366920) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 138001863966788) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 126450683002904) (lf 7969714097152671875092) (lf 954848892909928580)) (node (lf 17114341567) (lf 9150611975841031946284) (lf 8781560002974881234992) (lf 17114341567)) (node (lf 1859683) (lf 136347495776342) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 138002266783818) (lf 3375405) (lf 3375405))) (node (node (lf 6936696433977169445004) (lf 7822284264148849655836) (lf 7674593214670058078230) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 868406) (lf 8191291228506517274698) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 137997836943368) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408215) (lf 7231754255613330292744) (lf 3408215) (lf 3408215))) (node (node (lf 26940786663433) (lf 109955995058216) (lf 8191102054232423186464) (lf 26940786663433)) (node (lf 42336231399437) (lf 900825483691229248) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 1103489670912180246) (lf 8121147479) (lf 8121147479)) (node (lf 1026906483658555403) (lf 882806691161735176) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 42334217805837) (lf 1116987273641295896) (lf 747674510937079820) (lf 42334217805837)) (node (lf 65424633159703) (lf 837764093791649836) (lf 936849888703545382) (lf 65424633159703)) (node (lf 12691760790363645214744) (lf 136347495612492) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244301) (lf 1130500274633703462) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 136347495776280) (lf 7453232284685629177876) (lf 18143619768329)) (node (lf 106115557171361) (lf 1116994970222805046) (lf 936856486981271620) (lf 106115557171361)) (node (lf 130307497681093) (lf 126459138850916) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359031) (lf 134702925938750) (lf 3359031) (lf 3359031))) (node (node (lf 999903581619568790) (lf 85769021128732) (lf 999900282413105174) (lf 999903581619568790)) (node (lf 44535120453641) (lf 8412580091001303466042) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 1130496974353940492) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457381) (lf 666607518621007880) (lf 3457381) (lf 3457381))) (node (node (lf 11544125602) (lf 1026922976333217832) (lf 7453376406470775062560) (lf 11544125602)) (node (lf 7449862223) (lf 9371927879724791709760) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 1103478676064174106) (lf 206716307161176) (lf 206716307161176)) (node (lf 981886979388424203) (lf 891787499989942280) (lf 981886979388424203) (lf 981886979388424203)))))))
set_option maxRecDepth 524288 in
private def p36524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50542fe546f8cfa51bc12654c78c4a165aa62c4591999530e099811680db00ec03654c19d26146c78b54bf8f8219f2a1bd43704994e4630c8dfb1c1a146c9eb8e0a8cdb16c431193910f4919163368644a97b010c04454bb8f821b52a5cc3a700d95236a4686c4a96f014ca5154b5813a020ca59c6850f7e19eaa58c039011152be3148627007200ec0b346678e660274333868e8ccb1b0c36486570cca19bc39886d2a95b1a2404e465f813a1a1434486570cbe19bc39686d38da60192a55c09d06be1a24a54c7af0e59529e36487750e6152960c98204a94706540e654a18c320f52a4fc31308be0d8aa4ec61907f20ff476293d71d81003603c820901460032a4dd3d71e3d52661ff81711d69525e70593d71c195256030800501dd524e040824b0cfa51be3e086ea8cb7249ca37865aa8e300ec035465ba8c6511c30c816f03aa05f40ba80270326066c1ec94711ca601447278e670cb608246bb546fa84651baa45d48b013952463d7869ca91f1a74a46c7af0d11522e34593c101dd522604e868d290f093ca42c6650de11b4e004835e801b08dc30c824b28721ba4006805100aa195c6e88de30da64f5c0fa855f1bc9520e03b80791bf952060cd947f808606c2a3ec7bf0d3151bea3781d4a8f700e4046547980a25162a3bc061286b0274a1a866ea8eb0f5471b54738f3a1aba32dc23d00f218641fc855f159e07d436a865b0d0e02740568df7092e38faa38c1791b9951be314862528d6089c00f808ca8db397c69b83791cc551ae30d81a3040951a62878362a8a70b940c34dc38c36185c17b82e2924f39dc6e18927040e186c30b8219043e010c75c8ed100f208c40be817902de3d346fa8e472852014405694231d46514ca1c946585ca0b8aa29c1df28a55126a2486c2837750e4a1481baa8bb1efc3614dc39b42249c0b78e47014201d4314862528ca3ae4116945d02fa05e40ba8f4d1bea385409b946901fe03e46e1546980a250a4a2b809d047207547514dc39b863584023806aa8bb3684493816f1c8e05d470a813728ca3ae43148625045a066c751823900a6009c05080750c3205f40bc83d91e9a37d479c94290172125ca2e54678f821aaaa32c92728c6084c73b54638c52189430d822b28c308bca2fc19d04091ca63df8728a8bb045c04e86ab28b71f043434927924e3ba2a2ac09d286a1aea493c16f124e3b4417b8256924f511c75c89271cee08246d080431c8e51546b0945b02660222a2dc04f015a08c403c817d02f23d346fa942901fe516604e94578d0a195c35d8188a8ab010c035545380d63582a28c69f289f1e74363544d81de0184a25c69928931efc33754438f821a4a493d4430c3205f40bc817502de3d346fa89271e724f5c793845f157d511e30d8200a88b199436454438c3205f40ba8f4d1c2a50fe24b943ea88300e403547958f8e1e52a1fc3d51e7150f6364809d0cca1a320ddc1711e9906ce0d9801f037550ee0ca81caa873092ca1bc09d0dd250d63df8684924f3854723942d0c52189c30c8497124e50ce0b2943182c650be020808ca85b04cc09a81371b863684a15c041011150a630c83fb07ee509e79393d71e71509673b942383360752a10c03f00dd507e010941d804e06c29cfc03f273d19b63e8866d0f871f0c31153878bb64e1aa0dc5890ca1500ea018704834f06940d385d08c0b174c24086048f7710cc335c7590bfe19ac3dd54198bae18daa0bc5db280d4fd69fa8704a82b1ecc37ac7c70de9504e3d985fe8cd31ed4334871b05d5504632b8747080d503e2f4835b08c150360d080288e2f19b438b540b8bce1912a04c66d0e2e0bb237fc7d30dfd501e30786448def1bdc17686690e3550163e894038fa61bcaa00c26d277b188c9de86f6a7ff10042ca53fd81da0a0a9fdc1c705011ea63d485b08eab1edc3aa53f98c2e17bc32846a78cd61a9a385c76f0eee1c2a9fbc7510ecf1f4c3b353f58fa61ec29f9c5d30c091d763e9875ca7e3186c15682af04ca07fa35ac6b527df1edc37b44ef8046009427753ed835607fa9f5c0ed08c54fa615e8636a7cf1754282863108954f962f382cb05014f8e23593e1882210c29efc19f033a4f2a9eed3cb27b706740ff53d985ba0ab29ebc32107b14f5650f8c710a9631aa9e9d3d320120df47fe53d3a78a40341c08ffaa7a3037401181b68003001c0008233039a4f3e12693cd8d861efc37442b18c360adc15853cb8c360ac2387c235049e0b5437487bf0e1d4f2630b93c7857618da9e2c39306f63ffa9e1c72f27831e7434f53bf8c461df49dec7b70f9106860cf81a10ba14eee2f784dca7730ec4036512981821082890d1292182116c89046098be218229dbc3ed08114ed61d7806ca76705c49d353b18176037a305c5d30c154ebe30b861b17b54eb620293ab8e524ea63df8746a74f354c24b8d5a87a30c6c1e853a5873e4e8e18c8368a7430e9c1b4539f875a01b29cec3a706cd4e6e31182eb0f8a1f1c38c5399857e18da9cbc4bd0c260f0c2b5939589364e4e311876727231f4c3e1538f8bfa13dc9c6c7b30ef71f1c3bd538b8c461b943d187caa713184c25e83c3093d4e1e2fe8643270b1ec49c1c7d30fa14e062e585c103aa14da9bfc5e10bfd4df620c841b00514dee2ff85a304d54de630a8263058a0a6a9bbc1a303b94dd65a184711631) (ReplayFast.packedGroup 6 0x558e0ba816b1c5a03fc05381771dfa013c30c95631b7202d4078845f1de24f5c779807b07ee0272ab1c17502d638b405381771dfa013ca0b8d8b00ea0274ab0c3f72abf5284779555d9d7a09e46ea5503826605ac0b98dcd1b96514ca81555b8472065403c86170d161b1c04e81d30a1e15fc2c594291e9955665868b82a8b7006c04e945b0cb11b6e34681f30eea1b6aaabc61b1ca6517c7525555aaaa3852a9cc19d2a71555614b8eb8aaa70f6476247238f5e1c8aaa8c19d0455553e34783610e671c54399554d8c360854100554baa0a5526a0a94f2a96752cc04e554780860864aa2c19d0361550e343809ca753027420593a90d095506053816b1c3954fe75282971d7954f630b861b05c51ed63da82eeaa7704cc09b8b551b0d54e630d82130405546e07d951aaa6f537c0c355358bee0a32a98c04f013e54c2a99c0a7013e389470c8b551ae154c604080632a5f536c33f552d817203baa95c24905dd54a60b58168aa4f0b2417555258c52189430d9523840a08b2a90c7750d1a02741fb94a11c6d1c1e3e38706aa3f013c053818701de524435f551d8f3a1b62a8dc1051b95541e3a787150d05515618c83669b4f1dd43404bb5843e095a5aac21f29791ed63da871a9203078c709489386f238222dac6290c4e185ca838bb516aa51540c089011b4e058c2da82cf1382033c44945b5aa0e51544808b551b4e2ed444985b5020a34baa8bc6190c2e1372480d507176a2d54a2a8b5f02e624041678629161a53dc16181810612189c30c861b2a2e04c40b48dcd0c522c34a7b82c303020c24a8cc043043e0232a8bc1731b4a185c00e811d1b9a270409e8d69043e0222a8ac5fd29db188c3d987c70f8924060b982790c2e0b3ca768daf01f22402a76c2cf0c2e508ca7689008d9f1e8c3675455aa0e2d7ca2a8df702e6372c13c8e1d2a27508c70c545582d65152a88cdd503ca37caa2acbb52a0e224ca2a80ed02da37122dac6270b6a171c449806b007a00fc2288b3d01a636b2a85c01d007205a40984b55aa0e2ed430c861b2a1605cca0b80bd026204cc0a28177112651c45aa8b5f0c2e0b3c0768ce096ab35a46e58def1a5601d4050804f16aa515630b8b49059e33825aacb0d0c32185ca2a8b7309a62d52a2ac6190c2e0b341678cfb09a251540c5550f8f3a1a2aa86d50d1b96042c695550d82060404699550b976a541c58694f714a654246e288932a1651c4697550b81fe380c6fb83031c02079470948938c2e224c1678900aa1302ec07b4bb5aa162ed46e2950902f63842a84c6190c362f04a8493ae976b542c0b986190c362f049d78617176a1374323550b8c362bf444f80ed1769541ea83950b1c0a186430d8bc1275e05dca848efcaa17541c30d8a530c2e0b8ca8581750c3618a43138e031b4e0be40b18959019e227aa85c1751c0637e40ba8dc31c02508c0238dfb03be01ac69755038c52189c0b5950304ad54262698bb4aa0f1834a6a55058bb617f2a81c21f02d11da63e38768aa031bcc13554ff8bc217f414081e105d550262bd85968e0b502438247b58f6e1ed2a7ece0502e637723a9c7c70ea553ee12e826ca9f30f6477954f5840a3aa2586c2e50c362c34a7a93aea9ef186c5868b829823014c30d943b039652946fe4b0d8c2e2c3416282cf18212c3630b8b7305922c3238bc2eb0e2e1c12a7ac2cb15f953ce12e826aa9e30eac2cd54ef89c253ae29e938ea82f186430d9416a9b3186430d802d005e362c6dc9417817a052409847d18fa61f44a0b46938d261f0433854d79bfa157c70653a7807a01aa6b6d3a71a5d21b611882331cf5214e0288d3f1d6e3ab407f838500d11f860f28e9e89ab21b426a817502f2511ca4186190c2e186c17182e502fa1f846e78e7b29ae3a6c028823129121f8e1fd83f729b11f860ea801f033601ac6b68e728c8f134c6f744d590a613540ba8619139e186c4e3816f0c52189c0b189030226359ca58864689ab214c30c89cf0c36271c0b786290c4e05d426a803b0082191c0b281131205191e0b78d2f1bee03fc0bc8dc489ab091443694cf02de01aca6680cd0fc21f8c30c89cf0c36271c30b89d90af60b0c306825d04da1bf4379871f0fa61f64382829b046250dc26a86469adb079469d8d37033606c26b3d4eb29de359c09a8d6ca9df04f409b8da6a9d736a46fb813b1ae153860568d7090db53ac0b7806b007600f4a70817502f221b4a76cdad01f23732436c61b10da186443b803d295e37e4089883aa9d705e4a2394eb02de5334a7894ed29dd53c669f8e211ba2077c07f8852a9df08cc02986170b16143c9e794a2a9ab0974a6a54ed83be07846af54eb848a531a2c1c0530d161b1c04e858303a553a60fa809d28b61b52a71d4e31aed537630c8eaf27ae3ab232bc053046e027434286570dd2186c30b94dca9cf1ebc36254e583be34daa71c2091c9d538601e8e18a9bf1afca6dc7af0ce5533e0bc865b299e535ca6d54cf80ee533aa6dc65b1b9e014449394db046e027434286570d76537c0b78e1ca9bf537c07f80f91a7651c46d754df8c36185c17182e50319537617182e504a1536e30c83f907fa536674993d71d1d523e028809d291e03d2a6bc0a9014634eca208d7aa9ab09aca01829ca9a71f4c38254d18a2e146c79154cf82ea37eaa66c0ad015234caa65c26b2993)) (q (ReplayFast.packedGroup 6 0x528c22f850f06da3b02a8fc0a704660942a2bc0a701fe0632363c17d1b863b943638e589b0f19cc3d786bf03191b1e1e08e0300ee03fc053804f2a7254ec7539457047202741fb94a11dbd073e1e086990d8e380470182f7039d1b1e34c80ff014e013c03b80b92a5a547c34f8133026e1e740e7868b0d8e562417b8d8716aa3962acac2550611564e14b82d2ab23536c376558f8c2e186c17282e32ae5562e015802d0116362aa7ac61b03260654a7a5573830203a41e0951702fd36e609a81371b7224046c5555b8c321372480c04101151b66016958a839f03fc05383c10d32073c7008df92a7237f411c89012899073e34c80ff014e013c03b952d0d3e1e7434586c7039e562234cc0ff014e077c119944c839f013c07f952d0d3e1e7436386990f7e19bc05386170db255cca2680610482001caad81cf2b1b143c2c5557383c655caac5c1370101556e75c95391ced1b6602780ff2a5a1a7c3ce86d90d8e1a2c03b80a70c2e065411c809d03a6143c12b858b040e07d40f9955b0afe0a5c0be8f02ab13185caab8195047202740e9949d0a1e561e2c58ed0ab0701e403d94dd08be2072369c23b04623af21e0c3c102ee1b4c74d9575a84639b2aa0c61707ea0fe478f8f4d29b314bc2c554178abe3cc2369c3c10c3653643698e7b040a067472546d38782505c3f186d302d6387407f81751d0e550408885b5009e01e411d809d0d0a1a243df87af0cde1cb4aba8e930abe3a8c74f806100c607941cb8e7f0b223a52a0bc02d005e35eca0b8daeaaef013c018839100c555d61e087e30da6013c30c93d707b23a3c186831b08be0d741bc8e8a8fc718643f154d98c32185ca6c956d87ee0ffc1fd94290b1614bcab2c3d51e2d54861218eb8a9b3536439687af0d1205ac0ba804f2846540c72d8e1900f208ec053809caa3751ac31285970a5e3ab47608e331de208ec054951185ce0942a6cc6d329b2508ca36c04f00ae186473393d707b2398c186831b08be51b41ae5503a8d6540aa34c6191de64f5c1ec8ef1004e0c3422f946903b95366a3581110b6a53642af9503a846393aa6cc6d3009e5364287949f284a14bca118e62a9b3185c0ee858b033639da6f0c1e51ce536a6027861927ae0f646f18027061a0c6c0ee8de10a1e1fbe1bc835e8da705cc0bb8def2ac605d46ee83c11b9e51ac6e8823b02d6372c053804f00f2027434687750f3e1a243d7872d0d0a1efc33781110b6a18643f786d31bea157c6f283d9004e19f428781d68da7013c30b858b0a5e143c6f18df3070a1b4a3f7c1732a2205cc0bb8def2ac605d46ee83c11b9e51ac6e8823b02d6372c053804f00f2027434687750f3e1a143df87471b9a066c0eb850f0cfa37d42978df30b22378c6f48385081519f631f8586878304442da816b02ee05d40b9804f0c32185c30d867d1b52372c6ee8def014e08fcab187ef2aca540c04e8d690d0a1a1c344802d0f7e1f043d7867b0cb21b146e695391ba206541e081d30262143c099858b010237d40f7863f1601529630d943b039652946e847ef82e605d46d48ddd047e05ac6e580a70cfa013c31483091baa077c17387ef2ad936a60b580572aea36a405394cd1c4936a6aba867d022216d40b58177009e36a40ef8e252aae556c3ce95769b5319f40b5817702e6013ca6c823f289a546c07f8da91c7e505c6b880752afe5484364557f8c3650ec0e59495a94a3882a26c04f292a1dd436481cb002a001ca2655758cfa05ac0bb804f0c3655fca6c823f2b0655d471f80ff292a1dd4364943b03965616a528eb4a92b013c33b86a12929560eabf94d9047e19f40b5804f014e027c6b894172a9a36a471080fb016a50eca2880eeab030ffca145575aafe19f430b95752b0227caa46d48d03a1560633e84d3168555d6abf867d0c32279aa6cc67d02ea05ac02786190c36536471680a701fe018433786730f7e1ebc34c86bf2ae955fe0b581e30fee19f408885b502ee013cab9955b0f3a05acabb8e42aafb186430b861b16b20b2457a557b87aa3cc2abcce3727ae38caabbc6c10d3e013c30c861b01fe55d607780b3026204cc0c455739ce654e475b5571813a0b5c345879d0e2555be71095391c311fde0538e428cfb05d43fb82790cfa36960f18f008fef05ac0ba8173009e18a430b861b1b963774053823f1b4a0c24aae81df05ce55b43fb82cf101955b60b9816b1b9605d46ee82e702ee37bcab19569813a1a143df86e904a136960b981771bde558c0ba8ddd047e05ac6e580a7022216d402786190c36559404e86850f7e19eca818d69005a55a4a8d8da5017a04c409980830102081c1ea94471bca37441ee855f2ad737a42c88df4aad305cca818d69005a05dc6f7956302ea377411f816b1b96029c0279565013a1a1c3e086590d0a1efc35d866f0cf604442da86190c3601840df83c1026204cc0c380812acf0b941038256878305cc0b58dcb0c32009405980bd07b2006c6d28de5078204f4041550382e605dc6f7956302ea377411f816b1b96029c0279565013a1a143df86bb282e36940828dcd2a062d52ab2c07900ea3744aa68d68aac718641fb83fb1bca4f5c6f1467d82d605d402786190c3609e4a6c8e2d014e03fc030866f0ce21efc3e086850d3219f4ab18099046608e475e8ea9288e553410282071b16008c04081330261) (q (ReplayFast.packedGroup 6 0x18ec31f82991bba05bc6e580a7013a1a1c3e086ab0daa1ce40fa83cd079e04e62b98017062a0c5c3368139022d06ee006817b1b9e06ec0dfc1e31be506ee006817b1b9e05f46ee81711b9606ec58686ef03860f046e28077047e029c02781bf0d921dd4346809d078a52846f241bf847e185c30d81cb058a0b2c50241bb801a05ec6e781c30782371403b817d1bba08fc0b88dcb014e013c30c861703760734287824b0b1637546fa851b1bc64f5c6f283f9013a1a1434387bf0f8219ec36a81bf1ba20a5c2af81f88497070c1e08dc500ee372c0538ddd009e18a4122830929ee2c146fa857f2799070e30d8193032a08146e841bb809e00340bd817d1bba0f046e28dcf02e2372c05381bb047e1b0c3df86e903860944aae41c382f600340b88dcb014e0f046e280771b9e05f46ee823f009e1b243ba868d013a1b143d787110dae1a0430c85c50b7a185c0df8dd1032a0a5c16a81f90b0237d42c585910a6e37a49eb83ed1bc906fe1e0817b1b8a01dc0b88dcb014e186c100954d040e1b646b441bb80ee08fc30c861b294a1b2436186c50eea1efc3d7868d0dd21c4404e82d3052e37441028201004e081c1ec824b1bca37541fc83ed2ad500360df81c304ee00340dd82e885af186436486c50eea1ebc350871101ea0b5c2698b4e85d309e42c187f7058603a41e0951702fe281c174469f8c320fe41fe957885d30b0c1e0861b02fe3b9476583030d8e369c57541bb837e070c13b800d04f2160c3fb823f009e02a432b81bb2a2e3d3403b823f0c360ba475a829713b50ba630c861b040a0804013820707b250e41fc8f308377013c11f82790b0602a432b87f700ee0f0434f82e9037618fc1ff95708377186c0dd955515e7081c10046578c2e162c287865703a11fde11f83c116f2304436486c30d8a1dd43df87af0d1a19dc374871105ae18fc70a87f71c0202a412847f78782013c2c88e0f1c2602ac1f88397013a000c03245838782078c70981e303be09e411f804f0c2e186c03b8af31c4a1fdcab78195052e2c0416987110e261ebc3ce86c50b06074cac68e4695e7077c13c81711d16281e17482972aae281c1818b06940f3a9ca9c8e5885d3186430d8af315e900360e182e91b4a0f041748e05037e38b40e180e904fe515c13b944f1daa0034a4a8f030c2e162c30c85c50b7a281c29b54958782381403b94f501d2013c30c824107fe4f34aae9495039a1b243ba868d0e620274a67809f1de6362c24b954d17fa157c75454958c32146c7788a07a7ae3bcc24b8a06a79b090402780a92ad100361e08e0500ee53d4027861b031e0c0caae80a904662c1478183ff2872081c1008ea9001a362ca5e8e5a960b08cc30b858b0a1e073432bd3cd04a10ba60df827f28ae09dc0e1816f05d254f432b8233047238947108a2384aa511a32bc3c11bee01dc02786170c3638a417b8e250152195c723858b0a1e094437687af0d8a0734a5194948cc7081471046579c4a0ffc32b42e983c6390a13bc1bf07822c1413f82771c0a05bc6fb427f82e205f47164277960a070c0df827703c63c040b78e4284ef03a40df8b0528ae0b940e186190c3654f4a278277046608e4120955d1d523c0c102954d004e362c2c883d91dea3bcc1ee8497144509dea27827f04ee53d405c804f0cc6073436487750e62533c77983f7092e0ba2a67c61927ae0f64778830d08be0fec1b146638c2e143c2c58f030a2e3c02174c077009e183434686630d62027408b80a90266562c174801b0e320c5418b87a78f8e1e9c2d8544fa9ea02e40278619289e072c36487750d4203d422f8ef127ae3bcc24b8b4ea89f186430d82330472090475e8ea91e060814aa680271b1616441ec8ef51de60f744f0469f809e02e434f8e37092e0fdc03b80572afe1b243ba868d0d62027408b94cd026654ca34fc6190c364f5c1ec8e33004e117c10280f51c421a7c11c944f2875515e77e816f1c7d2c160e18279160a545c74594569b4f01dc11f804f0c360a5c0898eb5040a0804aa68193040e36640e5809f005a02046d386c8a8af185c30d89f31d330b244ed4e8b83c63d2a5bcce1102e237da582c2792afa185c57982c916c52bce30b861b1602134c57941c3837e0f0430c86170c3637ec70e816f02e23a1c74d81c30dde125c74993d707b23a3c013845f040a39ec14b8af305962ee2377c6190c2e186cabe82c505962f120e1c1bf1c3a05c474d87e302de3a1c1e08dfb00ee013c30c861b038639ec1028201004e081c1ec8e93092e1b1c12a8e7f015208d4a4446c78c32185c30d8b0517fe0b3c5bd41c3837e38740b88e9b02de3a1c1e08dfb0c32185c30d829703862e1c5bd865d89a62de20e1c1bf1c3a05bc743823b02e23a6c3f1818f038639fc0e7c3031d05070e1e08dfb00ee013c0549489040e08246bd94bd1c9506feac79573037e070c6e18e82838755ccac781bf01fe029c02785c50b7a185c73f94cf0b163a7c29b81e51b0e01a4030957706e20e64015802f1d163a646d78319088e0d420dfc17d01fe029c1e0804f0c32073c36394570d7e1b043d7879d0cba19cc34e86c50d161bbca8f806103be070c0df8e011d9601dc05c809d00360fdc1869552aa3f03fc053804f00060014078951f03be070c765809d07ee5284762551f81fe029c027806906e2547caab8ecb0472) (ReplayFast.packedGroup 6 0x6041e0946b2906013c33786730f7e1ebc34286ed013a546ca8883f52abd1f8607f8d6929023732378c04f00d201841c2802b011a363a375c00d0c2e162c29781bf28d6015c75a8eb702fa05ec0f286c31d523744a88959110a5093e00686170b1614bc0df83c128d6520c02794a1049e3ad475b8ead1d5e05f40f283f50d8650da127c00d28d6528430b858b0a5e06fc1e09483009e08c4375817d0de2093c1738e0b1c1a0fd4a4446eb801a185c2c5852f078251aca41804f02723c7c79883f5286d093e118800d0c5251aca5086170b1614bc0df81810782520c02786190c360c2437882e7052e52241278b7b17061bb437583c50f5e1f0479a8f170ce61b540f2838503e6001c03246f1801a185c2c5852f009e3bf47808ef102f607941c28ddd049a03fc37880690eea19da139c2e7052e29ea0dfc00d0c32185cab686250b2e0f04006946b2906013c09c81bf0d86508c13946c38da608d47544273813a1a143df86e92a22396a0dfc00d0272185c2c5852f078251aca41804f2a7a0b940df82312ad106fe006953d05ca05e4a3580571ba203fc6c38852837751ac75b8231013a1a143df86e92a22094478082e52a7904e600694231bc100361e0804f037606fc0bc816d04e600346fd8e1d1d0e3a6c3f18077014e027434287bf0dd204e473f87e12a2104e60df816d001a387405383c11bf601dc139804f03763a6c3f1809d0d0a1efc3a381390b223a7c74a8663872e102a006c2730c2e04e42c5850f037e05b40dd83c1009e186c00686631c2238fc03b80a70fee1fbc5038ecb05ce2c140c981950d85281e30b858b0c3217142de85910a6e3cf49eb83ed1e611fde33181bb1d151fbe04e86890f5e1b1430d81c329465612361c2051d69198e13986170272162c28781bf02da0f0402786190c361fbc3318df7014e1b0c3fb8205004e064c1ec81c300f638323fbd4831bfa06540e146c38c320fdc1fd94968cc71fbc13986170272162c28781bf02da013c30c80770d86198c3fb81c307ee0fecabc47f7815202ac71285911c71198e30d8193032a198a361c0770fde003413986170272162c287804f0c3217142de861b014e14dc1ac93d70d86064c00a8195040a53741fb8497013a1a1c344868b0f821ebc3ce86ab0d8a1dcc08d81d1059e1362361c1c3039a0fc41fb86c31e561efc2c886e92a223b123f7c00d02720f040ef81e31c263b3c30b858b0c3217142de861b0a6e39cc9eb95391e6a3adc2c1c49705a70a5c5dd400d84e6185c09c858b0a1e06fc0b681790376003402794fd1c5a53d477e8077014e55846d281c284e706fc0b68179001a0f04314862705a608fc119823929fa38b47548ebd2a9a3c040b28d8b03c609ca169c1bf02f23a1c11d82351cf639fca9c8e4a84e704dc4894139837e05e409c82730482090c74342739d4608fc781413985a606fc0b681790376186c09c8ea31c8e3c0c7a682731d7208140ce8e7684e70f0470a8077009e50a404e86870f821b543558619052e06540f98207285a50fc08c413985a606fc0bc81bb0782186409c8e9b1dfa38441398eb5052e160c1fc83fd0db3526c798458384e63ad40ca83c11c2201dc0278619013a1a1c34487c10f5e1b5439681f90abe3cc49eb83d91e3e0c3418d851b0aff1fbc78742738c3608140ce8e6c82730b4c0df816d02f2013c31486190c2e0ffc2bf83090272160c03b809d0d121ebc39682730db238747438e931cfe18fc3fb46d9940e1b640ef9556940f18a40bc816d0612186430b861b032653d410295570c7e388475787f785ce125c5ff46d987fe013c03b862902f205b418481c30a36281c31f87f70db238dc24b86ee940f143c30d8ef11d520814406c02706dd1fde31f86d905ce19ec37746d980ee0ffc30c861717fe4f3433dc4971d89160e31481bf02f205b418483ff0782185c6fd8e051bee380431f81df05ce20349e64139837e05e40b6857f07fe0f0403c81391bf638146fb8e0103be0b9c9e6457f87fe0b4c1e0804f0c3215fc2da8583290637f4a6b809d0abe4f5c1ec86892722382c186831b0f5e382439687ee8b070f04a9c8df88aff06fc0b681392ade0ffc169804f00ee027434487af0e5a04e4139868b0f3a1dcc34287bf0cf606fc0bc861b0afe18fc26c84971d5e0804aa682070db2364a2bfc0770c363aa4100954d040e1b646c544918c7e125c26c427b8c32185c7548eaf0c7e125c67b4273809e186430d83bd07b2009c186831b040a3aac73d827329b904e61ff82d3009e01dc04e868b0f3a1c4c34387c10e721b5435581bf02da05e430c83d5027109ce28d87ee827301dc1ff86190c1a185c30d824b04e63a1ca7a8ef3092e157c5e081f519f60f341e782990c7604e2139c6190c1a185c30d863f052e2f1416c8bdb092e1254248855d0ab23a4c13d82730cd9092e30c861b049638b2174c55f17810b4e0df816d02f206ec1e086190c36029c054809f1bee38b471f8e471c4a35c4aa694a11c42092e71b82970abe125c5e041bf801a186c0df8dd1040a06746e641c3a87a07320dfc00d037637bcab18dcf03860f046e28077009e185c11c824b1bea162c28781bf039a1b243ba868d013a09de05480ab1baa16446f4424b801a373c11c81bb1bde558c0e183c11b8a01dc02786190c1a185c30d94a11bca125c2af8cfb1782)))) (q (q (ReplayFast.packedGroup 6 0x8ec04e824b0d0a1a1c3df87c10e8e1aac36a8663022a00540f981f9040e0b5478f8f4d27ae505a16ac3c1001a51aca41804f013a1a2c3ce8713033204e424b8a070c7e1a7c16a420b8c322de4ac08f1f2a82082a5bcc27d0b223c7c1f88f1a849704cc006946b0332214c0bc889304760a5c1e09483009e186404e86850d0e1a2c3df87c10f3a1d1c36a87130cc6092c78f8f4d14f738fc9eb8135026e3cc46e08d990abe50ac10381f68497224c11d82970c32125c503863f05aa29ec71993d7049529ee30b861b0306228a503c619284d198e0cc8139001a09f42c88f230cc63c6a449c6191de23bf49eb84971de5214ea6e84971d691fde2af8ef28fdf02e46e847e39d5208f478146f181fe51940c346ed87820034a35948303ee39dc736855f28d915762ac855d04e91bae02780ff01e106660cc800d06b217142de853103b51a7e17282568d3b186430b861b178a2ee424b845f1bc9197e006946b078216d4a6b8e14879f157c1e7465b852a19b21e3c23b2a41066609c86190b2206641fa83ef04ff0f5479541998272185c2c8858b0a1e00341e0946b2906013c30c819904fe3adc79f823b06fe027434487af0e5a0f541af83131e6909fe027800d28d60f04a4186170b16143c0cc838504fe04e42c8840b284639a213fc6190e961d3c3d787150e5a1a3c1af809d061a0c4c11d83d91d5d066609c83c1033238146e18e02833304e430b85910b16143c13f8f011e7e05bc0bc817d06fe390c6f981991e9509fe09c86170b16143c1e0800d28d6520c0278619070a0f1c13f865b1c5a05b46ee80b908be0d8439587c10d560f5476a8ef30606125ca6181908cb704e46e1816f1c5109fe13f9456878f185c30c84dd02720f1c77e8dc31dc90f1e1c281390c2e16442c5850f009e196c0bc83c7033302e40cc465b8c323bd4205874b0f5e1cb41af830d062653e21e3c18102720f040bf8dc31bb106fea6d874a8333013c07f81be827300341e0804f0c2e04e470081991d7a05bc0bc817d0cb638946ea8ecb0b1609f407f80b90a1e3b3c760838507f606fe22f80f127860d820ccc00d027218640cc949d1da209f476083f507aa3b120ccc00d28d604e4752823b0782380414b9483009e186430686170c36027434387c10d561b5439c81bf1d824f5c762824f04fa3b442af8bdb178207e40fb83cb0c7a124c24c81978332065c1b1c5730cd909f630b94d8849f08ec14b80170032046c1e381f8837f0f04006946b290604e4752823b009e027434487af0e5a18647678385037e0d7c18683132aa506fe30b850f0a2a561a0ddc02703a904e61e0800d28d6520c02786190c2e06ec2c5850f0a5e06fc11a813902da05c413e809d0d121ebc396865f049e3d2c6f9949f08be3cd41b1830d07b1093e0f28385049d197e1e0800d28d6520c11a804f013a1a1c3e086ab1c163c7c7568de3052e02e408d857f892e528478b427d8c3209f478f83f72ac909f630c83fb07ea55ea09cc1bf046a185c0dd800d0b1614bc2878139078251aca4186191c8638cc0f28385049e0fd4a3a424f809e197a0dfc1bb001a185c2c5852f0a1e04e41e0946b2906013c13f81bf1c4238b47218e331c7e08c40bc838507f6372c04e845f2a9d06fe09c827f0376003430b858b0a5e143c1e0946b2906013c0b6816f1bba1b0c7808ef11dfa0e1422f83fb0cce0d820ddc13907820034a359483009e186430686170cb61b0c0dd81bf001a51ac32d86c302720f04a41804f0c52185c30d827d049e027434e86891bee388418487af052e2e1c5c1872d0abe15fa127c3f9049d1a760b8800d04fa1a7431f95748d3b0f04006946b2906196c361804f013a1a2c3ce8713037e0b54a8183c1001a0a5ca118df884fb509400641bf801a51ac32d86c302720f04a41804f0c3206fc13e8e151c8e55540b681711bea3d3405c9429013a1a1c34487c10f5e1aac396811b092e3ce49eb83d91e4e0c3418d845f06ba0de478a427d809e0f0400681390cb651ac36181bf29061864586869d0ab2157c2ae824f013a1a243d7872d0afe09f46fb8b791c1a05b49eb83d91b8a382c186831b08be224c1ae457f849e013c30c863f0afa15fc0b88e3727ae0f64719830d06360d7c1bc8e308aff013c30c8f3127ae0f6478f830d063615fa127c6190d3e0ffc127427d8c2e0a5c30d8619178a04e41e0800d28d6520c027860d013a1a1c344868b0f821ebc3ce86ab0e5a1c4c16c951302da09f405c8115097e09d420a8bb884fb00346d48de484eb09f413a866c8d3b520c30b861b1c4237f4a4c816d02e202746e88eb50d121a2c05c863f0f5e1e7434e87730922537422f80f5058a2ee2127c3fd02e21b62105d3d71e6106fea3594830c32183430b81bb84fe38b47028f031d523bf40b695611bba027405c86870f821aac36a87390376157c24b83cf062a045c1e68cfb0032046c18b84c50c7607d414c820b0cd906eeab0809d0d121ebc3969468827318942cb81bf07820034a359483009e185c2c5852f049e081c375823104121bb40dd817d1e9604e437894a10cde3cc43df95410fc31a1404e46ed801a1f840bd95748377093c3758209040e00340dd81e51bc252046ce41bb849e1bac1048207001a185c2c5852f078251aca41804f0dda1bc479181bb07ea528479a46ed8dd608c400686170b16) (ReplayFast.packedGroup 6 0x3b42625c29704f22bd2608c63f0a3633da5dcc13301152de630c86170c360a5c31f8bc485d3186430d8f1f1d6a3d349eb829705d23cc21e7c313079d29ee30c861b1775249e12a808c85a3186430b861b177633b467481f105a23aa244fd48d01391fde12a82008e571cac3f7c7c10e711b6630c83f107da1b62378c04f013a1a143df866f00ca001c0e146ed9d4614647a846d587de102a34ec74708151a3e1ee8c828cf74eac205466384f2197e2af8afc827317142de8617027118ee1c58404879b01dc1e6457f8c7a19b22aec2792899124611a823f1cfd0f3605c8279291d0f1e28a8bd487833a6c7a685c50b7a186c78f853b06c7146c5ea43178a2a3a7a18ac9271e050b66016808485ab027434687750f3e161a13fcf390b8a16f430b861b0a7653045eb42778c2e186c5e642738c4a1652127c3ed009e0c4c1bf835e8233046404e424b8c4a166a105c20904e5066630d8205004e065e30c83d8827314dc2c541198d12536c032400d8782046405480ab001a380470794a10b22197a006c119015602a400686190c3604e40b78171032e52840cc820b0496093c77e8f311e9a0a5c174424f8332186c30c8bbb0496003408c80a90156065c1058199294204e40b7816d0c320a5c6ee8f031de6157c12794c51df1093e09c816f023202ac0cb824b052e3bd424a8ef08497003408c80a90156065c1058199027205c40b7816d28d6186430b8ea91d5a374475a8eb91d6218fc66784591d660e94625836706323aac1c88eb6841709f476085911e35066608c80ab032e528409c817102de05b4054800d28d6185c30d889310a6092c14b81990fc6082c798863f049e3cbc22c8bb8849f065c08c80ab2942082c79584951e2d082e0cb813902e2003408c80a9015606643f1946b10a605bc449829702da092c30d84970abe3c7c1058f430206227a105c119015605c424a8f3c833309f41058f1a832f04e40b8816f02da0034a3586190c36065c0cc824f04ee0a5c5e08bb105aa157ca50827e85ab3d3422f8df484ef186477e8ddd1e06117ca5087f71999093e30c86171d52374475a8eb908be18fc6674199832e04e40b8816d02de0464054800d28d606641278297294209fc24b82771d9509fe79c8f310c7e1a7213bc119013e04e40b884971b3239b45aa818f1769093e77e84972abd092ea508a0683333ad424b94a11d5d065e09c817102da05bc08c80ab01520034a3586190c3609dc0cb8199049e1644a9f824b1d95093e30c861b1dea3cf414b824b88be2ec20ccc119015204e40b881990417164476594a10cf5066609c811902e202ac30c8f3d092e09fa0cbcea50b223ac209cc119014e027c6b8800d0152389470c819b043e51fa08cc00d078218640cc81191c164f5c13e865e8233066409c83c1001a51aca41804f032e092c0b6816f02e20f1c105809d0d0e1a2c3e0879d0d561b5439c877305b209f4127811702321fba127c61905b24f5c306861709220b5412780b902360a5c14c8efd1de6157c1e783cd19f6006418a8317098a18ec1b181f485ab37d416a8f0289233aa4a6e8eb509223ae216ccde31d5a3bc416ac0b9052e046a08cc117023202e414b8ddc849f37746f2824f079d092ea8b800d28d60b541258199078e249c11e81391b863a9a16ac24b001a04e40cc820b032e0f04a359483009e027416a8dc302f2249c2ae82d91c5218649eb83c1001a51aca41804f013a1a1c3e087390d0a1efc33781971bb203fc2bf83cf1dbd15fe027830d00120d9c1b880628abb066476c42d9801a51ac75342d58d161e743b986870f821ce436a86ab2906186416c8119022e005c16a82971de23c0c9eb83cf1de50b56345879d0ee60b5224ac3a508190b6609982d505b212546dc8e2c892b186430b861b052e15fc5e28bc127ae18fca0b42d99c8e3c0ca168297040e046c00a81f285ab3aa475a8eb90c7e1362125c00d0272066410583c128d6520c027866305aa1d3c0bc8715078e07de347809c832f066409c83c1001a51aca41804f0c32092c0b6816f02e2224c1e3885304160a5c04e86870d161f043ce86ab0daa1ce438986ed0de24f5c3f18a07032e02e408a4197852e183425f81971e62125431f93af0aba0b620cbc4bf052e183430b861b0abe12641278bdb03ee07e41e5863d032d281e6f784971bc91f8e7a68497140d1bc630c8f1f092e3c5c0dd83d88ddb00340cc824b02e2186413e8f1f092e55921e3c3c7047608f4778827d1e050f1ea358ea91d5a09f41e3469f878e1f8a125d517049515fe0998e33026e363c5aa8e628497066409c83c1001a51aca41804f0c2e186c429820b049605fc16a8927047a027434287bf0d7615fc34f8def0de238fa34fc57f001a51ac0cc88530782092c0bf82d5124e08f409c820b2906186424b86ed27ae38dc34f8de48ddb06641e0800d28d6520c7198de30d3f03fca3c457f87820034a35948302720664105804f10a6092c0bf82d5124e08f404e86870f821b5430c8133022615fc53d8f1e8aff044c09983c1001a51aca4181390332082c0278853049605fc16a8927047a027434487af0e5a1a1c3e086d50c32125c2bf93d71c6e379409a81371b7a364c5aa942b040e1bb216ac139001a0f040bf8dc3033209f476c424b801a04e40cc820b28d6214c1e09483009e18640bc8893052e)) (q (ReplayFast.packedGroup 6 0xd646c0465789223a9473d8e211ba23adc02982e7015a09e40f086568cbb186430d8b7b0c2e2e1c32e8f3085d30a5c09c849100ee18a430c86250c3608ac35582e90412028c54087e7150e125c1e28e9b013a065436d46ab801a186430d8d6d1b3a348a347c00d1a864e9c7294667852e0b9c5c18b7b07862dda29dc62902720c2429d8663a88218a431386250c3608ac0b28663052e199c34784971c7e082c6cc468f8c32186c5bd8a8105ce08246b846678c32186c7128d811d9604dc24b89548cc718647528d7f1c423ad409b82e7092e258229dc00d0c32186c69f8d431a6635b414b8da4878f2a041e18a7e85d318a4312822b0c32186c6c08d99092e2a0413dd3a729c504e609c8273801a34bc9d38df8827304e40e7c00d1a964e9c72d417fa882362a09cc1cf02723a4c13d8de504f2199c79c85c50b7a185c30d829716022bf42be853315f504e60e781390b8a16f430d817f2a7208140138273078e0c5a139c1cf04e505fe0bf817104f6073c09c866304e60e9c70286630c52189c30d816505d20a5c29d855f12b218f6a388d668a77186c7518e471b4237d413c8359826e24ca174c6190c1a185c30d8eb91cf635fc6e88e2104f204dc49f8933128e18f44a5417f8b7a09ec0e7813906b2171430d817f05d20814013827306c60f1e29993a086c7003430c86171a7634ac6b08d6d1ab609e45ac42e9878e0a5c1748362878f3ae473d8dd104f237021b1c6190c362bf457a855f0fc509ee0bd81cf027209ec00686190c2e35846b68d5b0c7e33b213dc5c50b7a01ac010853306dd073e09c80770c2e16442c5850f039e3a4c79a8053047e09ec6f280b904f2199c14b819505a6074c79886c90d8a05c43ba87af1c6e1a84358871101de04540c1959285a709e405c823f00a6186430b861b052e065457a8b0103a6134c70486c884f73cac1ac816d02f637ec36c809d0d0a1efc3a3840b06e20e24a2a8f06839f003431486270c3609ec0e795392a9a08041028255003e1b1c1b1817102ca0b4c1e3806b1a750b4e36382d30226322a1b1c4971cd9073e13d859100ee00346de81cf02e20d8c1e082970a76373c69d8e951c3a014405c803907da02bc04e86870f821aac5dc81148a7700341698279288234aa1e0c00d288234fa1b1c6290c4e186c0b283c1052e0b4c29d82791d2a38741b18d7a8a77186c6e58de906c635a21e0ceb11c4239ec6bf8dd107ba04dc13c8938839f09ec2c8813906b205fc0e783c10d8e214c6f1829705a50f060c78255011d073e50383c1052e0b4c6f18279039d0f0630c8eb11cf635fc42983dd04f22c9a13dc61b04f654e4102801f00d60c5e0068d3684f705ec09c835904f60f0414b8317007237dc0bd8e008783186430b861b10a62d3c67682cf177509ee0bd85910c4e05b41ac862902ca09ec14b8df70c36366471f8f3d06c704dc1ee894e862f003430c861b1ada2eea169c6190c36304213fc00d1ada0b4c69f427b8c323ac46bf88530d1d04e609c827b1de60c5413f855f1d5254e472d427f8b7a3a1c09c83151de2146c0068d4b0b8a14ec31486270c36369c5ea849702263bf44dc817128e2058a13dc5bd0272171429d86170c3609ec7498f3929821fdc09c8f39298216f42e2853b0c52189c30c861702da05ec798863f04fe33dc14b81131d5e26f4aa6816484f704e42de85c50a7618a431383c104f605c462583632a7255340b283171c960f1e13c8dcc862f0f1c5a983171d1d2d4ea6883c78c32186c57d8b53022625121b1c5bd0b8a14ec30d8b6b06c63a3c73d8e9f052e157c1e34c4b8b7a171429d86290c4e186430d8ea31bea3c9c13c8f510a322bec5a99555022655340b2894484f704e430d827a8fef379413c8afb16de0a5c1648eaf0fee2c2a1b1c27906c60a5c6e84b6b8c362dac32fc2970cbd198e0068d3f052e198a608cafd18962bd20e7c1cf0d8d0f0609c861b02f609ee60883c11c1e09ec75a4e0f9c1608122bfc415272d0a5614a857e9917185c30d894b12660b2449a4c118b7a171429d800d0c32185c69d8d611aa235b46088d5a940f186430b861b140e37a46b483dd173a322c1678b269c17007c0354893a9660212376c35911261bb2704c7750d4203d2174cde305d21b1c5bc83031dd1378e24b8a0704f23a6a1b1c61b04f2378c6fa8dc506c5198e006861b1a7634ac3318d609c0b00e40374dc18c32185c75a885316b318fc5ac4b6b9d7218642e285bd0c1a185c30d8ead0a76370457d8b5316de2dac31ec2950932124c31e855b0aae19b2625c3c315dd2efe00686190c3634ec6958d4b1ada312a376c61919d10f0614b86170c361bb42af8bdb0c7e0f02376c5bd0b8a14ec7938f4d092e1bb2169c6190c360b4a376c6190c360a5c5bc86ed177d3806006806b1ab537ee79580af1c6d37de24b8a7a9bdf3bd40578e2c9bc3003469980af1aa909ee75c85c50b7a3ab429d8dc104f536f66de823b04723a1a6decdbd1d51377624b8ee48d2f1e7434b4dd987ea09f47784dd585ce061a6e2cdc51be91b4e7628ea50abe3b42361c6d30d863a926e2c55f1ba1370675c851b1cf536f611f8e7a9b731ca43374da9813a504434246679d5e54e4733424f809e01ec333824e9b4f3a1c18a86190b8a16f429d8ef10a3633ca6d2c2e716f536761048a808d8f1bbc3634d8fa93a) (q (ReplayFast.packedGroup 6 0x18f44d1427f813a05f46ee41cf801a35b40e7427d8072027430b861b124e0b8a125c09d1b86380c04e824b1b86185c30d82e31d4e095430c8a7b03de2b32125c09d02fa370c6ee41cf801a34cc2da86290c4e18640b28d23026e268a09cc7bf0d51027609c816b027202740e78272813b04e40b58629013a0c2414341f3816a03e4077409d827205ac09c824b027202740ea81110b6a382c04e946b001a354c69f81f30abe358213ac02506a907ce03d946b0c2e09f42c8958d03e5027609c816b013909ce0068d46813b04e404e824b801a073c6a5409d827202740e7c06b007618a431386190c36542a0bfc05100a6373a04ec1110b6a05cc0068d3b1aa634ac11f8279013a35842af8d3f2a7234da04ec07b00a6003430d85911aaa37841f6809d0d121ebc362817f03a6064c0ca82051a7d05fe30b958c827309cc0e7817f04f604e20bfc275052e092c0bf813928d6003431486190c4a186c6a1827f052a27ec5bd824915020b46a118226852b00349d9427f8272075400f946b04fe18a431281d50336089c0c7808884ff00346a18d530c521864312861b0456348c10483c7150d09d609c946b0496003469f8eaf1d4a18a431293a700d6089c01d8039295e00fc6d88d7f29c63aac09d83df1241092e0bf8139049609eca35800d1ac205c414a424b82720034125827b1aa5092e09c817f049609d413dc06b003e075213bc02706a909d614b8275001a09dc5da8d3684ef00341818d4684eb00342c88d550c32186c69183dd173a05c46b6424baa0604e20bfc13928d6520c0bf82751de6531c75e8e2d015a00346a5946b0d86185c13e8dd91de20154189809d0d121ebc396824b0b16143c780835f06ee4e7c77642758c5205fc184813928d609d47628e371d5e0b9c14b95170cb909d609c817f0c520c2413a95170c520c24a35866284eb51ac00686190c3634fc6a186671a6505fe30b955b02fd07ce0068d3f1bc235546a88d5f04760fb402a831306fa52aa0bfc13928d6520c006861903e6352c7798ea91c5a3bf41fb849704ea0c5434f855f104a1bb477883cf0e721f04343809d014205fa13acefd07ee00346a5946b0b2209f477a8def1de20b4402a8313013a1a1c3e0873907920f6c776820b807e01aa0f9c13928d607cc75782971e62186430d82771776134c5d941f3827251ac13f93a728d6186430d8e4f0b0639b209cc2730272073a0c5c5e70cd9061601e806e827306140b88139001a062a09cc139001a07cc1058d5b0c364e9c13a806a83e707cc09c827b05a63ad414b855f161a0b5a169c13904150a560068d3f1ada2de46ad427b9e9a082e24b86c68273003409c818b9aa64e9c7334139827207cc006818b041634eca20827a84170a54105827b288200346b68d5b0c7e186430b8a4d2a8e539214ac00d1ac24e9c73b420b801a186c6a193a7041609d600f80392a4a080a105c00d00d6350a0c5c1390c5206140f9862502da063c1058363274e089ca58418583e604e424880770c52185c30d8309030a3a4c7628f391c6e014c17380ad03163cc40bd8de529ee09e45758b11052e16047578af3291106163148139061207cc30d8185099e05ec169820104f6086470c82070d8e124c24c849100ee183417482e7015a53dc1e28e770ab6155c1ac8dcf04ea0a521acc05329110ba636384990c3639fc768955d052a2c349cb8aef0c2e0b2459942958d8e124c24c860d0c2e186c14a94f685a718a418484910c360b4c1748e1d1c42391c6e582790cbd0ba63638493093201dc30686170c360b9c05694f7078a3714028809d0d161e7438982e90abe156c2ab8e7b04f20f345758b110bca196a174cea31d7209e4ac942d38c361b4ca9f9558830b18a409c830903e614ec1698e7f1c4a363c7688ecb00a6061216bc6190c362dec5c184970abe3d320c5ce371e7201dc30c86170c36560431f809d17fe2e1c34281130f7e1aec0c542958ab6155c575829516210b4e3148139061207cc13d9441001a186430b8d611a6635b46ad82e70c7e2ffa13dc6290c4a186ca308200830b124403b86190c2e125c31f8bff11de061426c809d2a1e1dca0f9c625027207cc30d8205033a0ba40c98027092217142de86170b16143c169827b02e205b40068d3b1ada356ca728d2b00a61bbc0e680b904f20b5a174c1390c4a07cc30d8205033a064c00f85c50b7a185c2c582d306b2003469d8d33299a539402982e716090b4e013800d0b8a16f43128d4304f7166c9ce853683e704e430b858b0a1e07cc7498eaf04f605b40b88de505a63cc213dceaf032a014c7628e3705ce02b458281e11e6907ce30b858b027217142de862503e605b40b8820b04f6195c5df427b82e205b428784911d4a39ec75a8dd100a6125c05c82791d6e1bbc16b81e103a1082e09c820b05d21a3a105c6290c4a08ac00686191a7e3a9473d8eb51ba2125c13c827b14e107ce30b858b027218a42e285bd0c4a0c2429d817b03e60f0414b820b0caf00e41acc59b297214da105c00d0c3634ec6a18d331a560b9c13c8aea83e718a409c83090c2e162c29d817b0d8e143c24880770c4e189430d822b02ca195c14b835903e638741058d7a83e7014c0ca81f32946074c0f082791be507ce0ca80530d921b143ba87af0d1a1b5c0fc81f3078a0824a70809c86b3186c73f8e252aba) (ReplayFast.packedGroup 6 0x18da1abc5d3057e15dc31b434f869e00841ab4dcf8b8a18da6e6c31b06a1372e9f985bf0a0d371612d86ef04d537063078dbd8db61a226d8c6c907d1369e2638417089936962b48d3e9b43105c228429f85920a7a6cec25b05960a0a6ccc6850dae15926c7c5cb0a0e1414025831d06a11b7e36186de9b1716bc13647bb88da1eea6c0c07700f2350a6bfc4c91ae11cf6361873c9af70cac2254d71824e12c26b6c34727cd35a63aa84329acf176c2ff4d618d161d226afc4ed09d600a26adc417095d356615b86369a5f12ec6974d5581aa05026a9c46d1a75354636b86849a9f188c2ce85fe9a9718543e1825d29a60a826a3d4ed0bf5350e12e82a09a7f01ec03c8d329a7753b42ff464d8c9a0ab269bc181060d34ce27185649a5f104c24f473180a61cc4a549445295a00440e64d2b80f60fe43884d25803a06c2691c31907420d9a490c1871242020267bc0450115322e02381b698970d7c6dc8064982317540db4bff806202a40f2839100c92efe018837906be2eee6dc8062977341941f191f8970f00740454b8384f203ba042c0a5006a0f8c0424b7b808a02325bcc3b100e52dde2c7863696d72dac1f883fb26892dae9af83ef26912d66293852b0ba12d4e2658636964f0c9419185d0962351240e6427f84f209fca2881ca961b05640454b05860218da110c22101192c06393876b09352bce1d4806e95df0fc43884acd80460372540c2fd0c6d29ee016838b07c629c60318a23aa5e020a503c39500c619e4355840a93f704dc0c449a3803a01aa4acc27d00c525562c986369297138427d493f861e0d72493c04b06a12486a5f86bc913f1a5433f4893a6ce0ffc9b2479da9b61a54a48879d00c5214e12e829a904b0f8c04147f7804e06da3f3c26b0dea1c6417547e382b618da3f0c15d01151f4e01383528f9f1c440fb866f0e660194004835c8f9b174c31b47cb8c66166a3e4d3cf03991f1e21680d68f8b0c641b74799898a1e623e0c2990cd91efe0d081b88517174c14547b78cc21bca3d7c5190f5b0c3c1af47ab8072022a114c70d0c450896114863304491ea69df84fa8f4b1d9c24d47a3805e018c33a868d28a60a1a3d0c04301151e7e34681888f3b035c23580f08f33188c38682ec8f27055c0ac86368f230c7c18e85d08f1f1bfc379478d8ce64fbca794789a8de02023c3c0ff0cc51e16020815101151dfe021808c8efb529c1af467d87fe19f23bbc07529251dd603a88928387014c0e1477380a6227a322c60f0c89093e1fa824e8ccb015433241f9847607e231dc0ab0c751dbe1f8840a8ec708d4a8843cd847e0f323b0c0752a611d6630793868e9f011c9e842d980ea0b623a1c61529a91d060068d6c8e73011c0d847378c1e502a39ac39527891cb630d93d880cb013c0324061809e0182033c04f00cd018e027806280d3013c03445658c2215922b1c6110ac5158630885608937184c24d411580ee04520e5c0530395021603a808483eb01e40fa411780ee045a08dc07702350d7e02a835e810301d404043cb80f60f2a1aec05506b90d8602a836083a7014c0e941cd80a607320e8c05303a103d602880f481e3014407840f380a203ca1e4c07b0791020e03a80828c83183c320429b8c2a0a6a24fc613093d1276309849c85431854150429f8c2a0a7a14ec6150539190e30786428e4f1edc3d447218f6e1e1a38fc7b70ec11c763db87348e071edc38147158f6e1df2343c7c70d0d1b863e386e08d671f1c35947138f5e1e3234ac7af0d291c463df87e08e1b1c7c38e46fd8e3e1c32377c71f0df91b9e38f86e68da31c7c36846b98e3e1ae2376c7770edd1b963bb87628db71ddc3ac46d98eee1d0a35bc7770d6d1b5e3d187988da71e8c3c446c98f461d02363c7a30e6d1b163d1877e8cc31f4c33046c38fa61e4a360c7d30f091ac638a87a08d5f1c543c846ab8e2a1d3a354c7150e4d1a7e3ba879e8d1f1dd43c7468d8f3a1b0232cc7c10cb11a2e3e087208c471f3c31146898f9a188a343c7c50c451a163e586228ce71f2431145b18f5a16c2333c7ab0b6119863d285b08037198400d46598cb2006a1acc04f015204140ef802f026a0d62331c0b901df0144077465f8be2181232ec617283518262e986088a0f175428346558c2e1952328c6170ca10ab630d82ac8c9f185c32746538c2e194a226c5d7089912c630c84b08967186425944b58c3212d2257c619095d14162ea85048a1b175428645098baa1422285c5d50a15114e2eb8452889f175c227444b8bae112a228c5d708a1181e2e986068567186c15942af8c360aba155c61b055512de30c84b6839f0ef40e7465b8be24fca32bc32106cd18f601f93b48c1b00346ad45b5801a35622c1c00d1aa916060068d528ab700346a84557801a353a29dc00d1a8513660068d3e8933003469d4493801a34ca248c00d1a550f3e0068d24878f003469143c5801a34ba1e0c00d1abd0d8e085818886b354dc030431580ee02dc09a811485d3083c16bc6f905a71e8c37241618576089a0afc1610c6a057a14ac42d111107e603c829703f2045213fc05304f254b213ec6730f5e1afc0c441f983f25474357424b847e014cac9943b0d8a1ebc38841cf813a05d404e86170c360b8c51181cf013a370c13e8272839f092c2da809d02fa370c0b786290c4e18640b281cf04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc29c54c581521992625d44b00c519966258664a987011c07251b58676384a82bc46d08221192721d0571c8646d2a15c37f28dd4f4ea1593d2a9834f2c10993dc8e6b50ac8068735202150e661680d512dd50aea1c942aa9730cec19b8a0ea96f105c25843c986220f6c1e45219a432077c9134d61870e0f8c05283ef061e35849d690649ac30e1c1f18035014a11bc19e8d61080952ce2378475197113d62b784f49e7f17742708f3f0bf952be12d866ca95715bc9c750618a364182a53c4bb082610c2a52c2f70b35528e32093850bfd527e0d8850aa93b175ca4dc5d309055236a469542924300cc09e80a1124152663a98430a92f10842e85057827a04d482b549588be03c2a49d48107a151bea37838b07224d3aa41c13d2905523603c81950cb1520e0508082a903369c1a8547f8d2a1ab2a3cd3f30b82113244fc0330142227aa3ac5910a693f4e1198fd2a84f0df4a134fd384723f4a34cc2790d3151be9988397266951b62ba8f16a8d71ee4300546984821dd2204c6ab081151960a3808aa8c31bbc13854578bbe17faa29c381071a3fbaa28c16f0139513e1bf9314a89b0e54982543fa87e4ccc1cc9334a87f0e3c1c893549e0b50f478e838f1e0950f61bc838507064d02a1dc195038513f675c84fca8730e0c1c2837f26d550de11c94b6a8673ffc1ba8ff8a85b073c2c04f63a0060f7c7b14ea589763a92a15d42b072a0e5c9aa542ba69a0e649a7542989560f42a13c3771fe55096271856909ed506e2748506a82f34ac3374539847e157229ac5390b7e14d2955c383261146c61bc92fea0c74aac10492c0913f04f444f5053a0a646c409d9062a0a704f409a9052a82317546ec540b8bb61902395c72b07913e4e18983c89ed71ecc7abc6f504d53d567aa8f6d1ea604dc7b54f559eaa3d5c09d8f929eab04f409a8f54913f020c44f80d6a7fb4bec7f053d98dee53ea625c019000e312a9e8c05f0a8e0d6c7ff536585724d929e7c5750a094f3619f868b0ce14f26208940ea78b0aec12a830aa5f70dfc1c592faa76b15e49e453b38af218da9d7c0d3086d1f9e12d87e6a283116c8a04bbf861e2efa9d5c7b704d54e4675c826a849b5644126538d83be042487353878d160cf29b9cfe502023e22951c0f91f113e367c680ff020a42ea7c6d0d701f644da07ac1d328a203d27bdcf8d01f23dea950d37325424a5428a92a2a6e74dcc9ac851726b54dce28c851b26e51f6638687d8a6cb13240938162a6bf1bd4136534581fe041485e52b18c6e132c1a8521183c23ed28efcf9f03c23e828ecc1e303ca47627d6d1df1f5a078c908526b85ba47e615a8308a3cb132431b51e1a1c2434c0f18f6ca20f441c7b981e321f146be73d94faa1b3077c91250cb8af21432864c4e90a6d39de3178e76801319d4397837f06ba002403146658cca0732858c2b70559419e2648168a0cb0c3c1ba835ca0c309040e650518996112a39dc021004e4df4227469fa3ca077c8f04585834e07521e5c3cb0b0a1a7c39d50458652174281fc4ab27ad1b760fa86dd0d62161281cc5d1204b0ca41e94f518d0a1b5c2b04f4d8dae1db27a5c6c30de52346468884b01a62622468c0cf01aa23427a1d0ef21e6116c85a4f3f8f661dec27a4f3d8bde4fca79cc61b056a18da79ac5891e6317cc3274f2f86de0eda795c5ad04dd3c9e27184f49e4716842d18e869e3f168c2fe44278b56109c27d4f1b8c6618c4a194f1789d214126e6c5070a0a012c6e643eb8ae601fc34286c907d53c561a1834b005109d600e82749e1f15c4124821085db0b2c1764f07808a0242781cfc524f20de493d4f01819a09ba77ec6731df34fbc1354b119622019277ac7510eba118a779c2c30cbb17cc32e4e8f8ad63a3a778cef1208a0f6c81f4ef187ba0f7c8c24eed8bde181a774c5f10c0d3b962d88ed98db610c2768c0e302cd3b3e2608d3a9d97435c864813720493b1613686ef0f7a17fa760c57b0ca13af627b8eb98d8a1be275bc25b019e09b2759c25b04d93ac6868813720393abe16787589d5b40e4825827920a13aae37a94f29d53138c27b4ea78786126a752c41308653a8e8589017026e42ca74fc5ed27f93a6e208846f08653a560f783c3256245a413c926a9d1f138c0f78e8b87861592743c4331cff09b473dc6ef0eb539de608822c9ce71a1436284f49cdb1b5c2b14d519aa2158a725c6150d0d391e7258e4721b204ec8304e4b9c9646ba734c25d2801398e01680632a5e0b6272dc7270fad39666b486729ca736f42184e4ba19604f48284e47826a04dc8134e438276419a51ad577289603ba508ca35143e0ccc5084e3f8dea09c20d4c1a90356174271cc19b03ad38de04682bf011538ce03d83f70e2138c60f292849c5b08fca564e298082389610a808c9c43178c3214e1d842607f60ce81fc9c33426c01991148fa31f443d84e15a71a17f2709c4e309f538461ee83db2051383ea76937e97772eec1ae4e0ba062040c80b4e09805a0f740414e03808e038a08ac0b902291f1e01b87c68d270e3c216869300c5380605a80b920311a4e34980d69bf715dc0464df7809600a26fac3fd0a2a0d7a6f9c563058607b41554defa7de1c6a69bc2c31a6d37a627084f681cf1b043bc40e181ce00740704de5882e112a6f1c32106d1378638a87969bbb15d42cd4dd98aea) (ReplayFast.packedGroup 6 0x83a6e2cdc50c451eee12287baabcb328c597860f2a3d578eaf185710ade2aa2af1cadd0ae63262af0c56d0ad62a92768c2b9024e3b42aefc2a52bbb0f4c01381feabb74e2c10755d9804607faa4fc3290636527aa9bc54b121d0a96a9b82a52bab26acaea495f97ca13144af55d798de13144c655d5930e574e2628c68935713042618978854b0adc30d9537054a26ac3e684a92796173413283d300420c6c045822d0a0a06da4d5c9ab196e1844634856b2ba3188c3778b372b9f096c13555cd848a165aae3ceb904dd55063c087830dde571a4d5d5372a8226aaae0d5a526fd550615b82a52a6e5704aa086112abe188c377826b04b62502ae0c2a5056e5704aa0c5d51ab212a49e585cd2a8126ae4d58d0d01aa572eab9956f9e4655baa30d4610c45572611387a104551bde16586f6ab8f09b436d95c58b5e10d2ae0d5c12b87184431180d528c157062b58569191956f62b58569193556e6342833b0d8a3832adbc57b27fd4dee31186870dde1ecc9bd555f8ad615a44bd55538afa568a152c2a50baa557c6ac84a5095217541e983292aa6170c17090b0aabf0a94aaf8b490426409428355b5804a0f4aab1d57907a5557e27495418a0a54c618d83d2a957109c21850398c360b74aa08653095237062e1872c9ad314f42fe4b498b16165a3ddc4010b350a960f69537056e0ef45a482a50f75337e19d8f3e8f773cd43dd94e519be331c6378cc509c2177429e94aa99bf539466f833b0ade35a44df8b7101aa3acc6c5c6fb0dde1b6c31185a7086935a679a95b729ca362c79f956299bf3284adb8cde8f773cd46b487bb197d35a66b48cbd27a631aa6b4c611191a4f4c2b589b12a622d92152c61b0ba617bca8187cd054a129481c4cdf994225fc06a8d8a969307b41de8b492b7232ca5a4c1ed2a6e0ef466f8d6908d2196caaf94e519220cec2b789ab01aa3704670860f0c461bbc7598b489b83104421a8dc11a1d557e6468cff1a024f4e2b593d29ad307b46b494e52abe266c4e0897f0822183cadf555fa9ca0354648833b0ade10dc3ab86db0d8a1a242d284fa9ad334040f689a70c220354646856b1ad1337e0f69537077a5704a7295b52b6e347c4df8ca119be183c06a833b0ade1044aaf55b5a9ca56f406a8d8b1a3e3284307833b0ade36f66de84369b173c8c2ff87b30dea362cada55bd937e266c4e0897f0bbe183cade55c1aa6e0ef43dd81ed2b8256dc68147bb9a2e336c3dd89b2ab83269c681861101aa3c8c69d856b191956fe19d856f1ca556f62b78d3aab770c841e955b9a9ca32daadbc46d19aa539466855b58ea610cc21880d52b6a26cc19d897eab6b1e543088d330d0e15ac4bd55b3876600fc1dc55378992049ca9b4d3f9a7e194aad8c25b082a19b2ad7c46d132956b62ea8d58ab571844ad4c4e30ad2569e9df84f6ab4b096c7b555a38c22138c2b48f50ab43060c478559f9c7e17fa6acc61b1ab15056a0a8600ab3b134c24d46458bca134c322559b85761f326bdc4691af556662388cd48e171c2c1505597804a0084071559385860a02ac8c0d304d91ed63da85feab1f11b46684d338ad234caac6c54b14c5562e1488e54ab1316bc13555878bce0b2c3215403a806214aac2c6151cd156069fa8852aaff1c2c697557d8db61e02abdc3d92af30ca418d8504835706ac0ce8506aaeb081401383d8aae711b466a5571a80a190aab7c5ff29f31ecc37a875329f155b62d784329d0f11a4743556b9cf610caab4cf6b0c011bde37b8eb2aa3b183ca8e4d699b3235a4339556588da266a6b4c5ab1ad1558e06a89b8aac3134c66a555f9b7a10d2aaec5f10a61556e9f78270aab303540698850a7a713946cc4e3f9c7e1eca39ad3d30e694fde2098d2f27ee10c2aabc4d319a5555602581b6aaa7186c2e882a50ca5553e2a5938e8f7710443dd554d804206daaa0c6532a7f16cc31b4d439a86500ca7947d18fa217faa9ec7270f2e1592a9dc19d0a1554e619b93e28f7703543dd5537896216e430c8d588f77177c3dd55338dde09b2a98c0d52a3d54be0d7850aaa5b4fbc13655218e4e1e5aa8fc67327de3acaa8ec6870f665412a8dc0d301aa21226ccc6111b31545e1648742aa270354a88c4372a1f39ec138550b874a14d2a81c5ef0ca553f605e80e4a9cb18442b494e4a9f3362c21954e589c63662a1fc60f0bb634ea8ecd4ed0c010f2e1fc83ca87d713141f5477781461dda79fc53d1e7d39de3158e76801302ac004469fa3b21a7a716c0531c590d8e053836284ff08fc13f424f8156093a8dac5692369415e2ef9056a8571004a155427870a509aa1ed43d287d2096052882494f7029453d476f815e1dba3b1c0ad0ec51d860168760a9071324a7243c987da0f22709c033290538362b48e129bfb0b2c39b41f380a207ca16cc09f05b11cb615a872c833301dc03d8e0d00f206646fe54f78c32186c098802507b205d404e47e180821f82a7ac7e9011935c61ea83d3082e0c6c228482d87aa0f4c01383271ae2080a3f4c01f03fd199628d86648dbf20b42bb856700ea01e42ba87e90dbe20a2a72c1270965538e319863129c3049c25885cf27951ad635a826c9a7f170c15546df841e1b7c69f4e9b81a63a6aa6ec5c127e553662a085711bd1535e2a0857129ab07a46f4877b0d995346011801d036d533e2e68536a98f)) (q (ReplayFast.packedGroup 6 0x10960c585750aee18c43158567077a129479a8327105a109435c89b312fe26fc66f89b88d734f546508d170d722b92416c631105a538a193c61b0bde540c1e99025064e12c415385d0935707b469944a5831615d42bb8567077a1fa421289ab138226cc4bf860f098212924d5c5750aee159c4d546b989861ae24d5c4c31a0203544d595e501aa130ca5249ab81aa130c55444258c2226ac26094e1084910de73f8436884b062c2ba85770fd226ac2608567084926ae0c585770fd23264308856719b609c437789ab0c45336e06988429933062c2b38d6897e31844adc47e98c621fa4a714be5825a0b8425885c10ca52c0e2348f3c9513096c2f58660936f2ad4aa98ab6936b3ae41384975890a4fca4afc46d08ee30e2496d5cf16c121060698840884b06cc46884248f7717fc3d9877b0dea38342178270884b09c4377862301c236aa1f3ce7f1d350a962e98f3883170a941de818b1e6a3264ae1842507ce25d44c6898b127626242b584e52b9e1be436286d709ee158429e857b131e12a62f7864e87cf0a940c58c992b8610941de83e7157231bcaeb8b3d2bc601fcae786f905a61b243dd43e7993226dc1de94f50952257c5f88a8917ca2c0c03f825b07ce1be413544a9a9ea56ec1de89b5125a12a465ec4c519790f9e27186c90dae45241f34cbd8c22568c339857b27de193c2f795cf167d12a62718b23095231c2496d4f50c223cd41de8c6b197a3304262892c94eb15ec7a849b5a9ea184479a86d909c626d426295a30af6195416195cd273526d66368b23136317aca7546d9a9ea18446358ab5197a2ce4262807f0bd61a2436c83e907ce1004af0497b8bd614f4a8a4425854a062c64c8f3514ea10944bf89b9128e578c4d9833b09c2096c9c884fa884b0ef464c8f35084a53d479a897b19b6138c49c89810953096c2f784a904d525ee308897b136226d4260892c99b713047684425a9ea10944d594f50c2219cc76893ef2bd11096308897b1362250c26084e50bd6096c33994af1a764fbc212826c993313244168cda94eb0a9481c95e301aa130c1de8c991aca0cec6c58eb314ea529603f95ee9acb578c0998b2f1d661bbc1e98623004e009401081b901ca36aa64cd5e302662b7464c8b6700fe3acc37783d30c460094010809101ca35929eac0d50986572a35cc33b00fe1ae281cc2a520714526adb8560895312a437c5039a9ea35a63088c6781aa130ca3049b7856a40e2496c4e50d0a17bc254c6d70c9e15ec2b042a38bba35a20c5d5df19b6062c2548987054a570c0c582a52bbe12a42628c7319b6575c25c95bb0c3624b463885d30f9a3ce44af83d3004e008419381b90962319c1518b2302e60b2c8a4924308be4902496cc6b09c618842fb85db27aa4e3a254ccdb1355062eaef8cdb054a062c2548991124624b4ae18988925b0ef44c6856d0c1e1a1436b93ff131619cc38a95bb09c6568c27b857b2a6e57644c744a9854a062c2548ab918de01fc66483bd0ae6183c31186890dce1b643ddc2110f760f9a254c2a52b86062caef82a5077a56ecaaf94f50c2226dc31186890d0a1b9c36c86d727fe559449684a92b4615ec2cb824507a60844013807f03aa14d463644a9856a186c1de8cc118d632f43e6807f0be212a41f38607055e1004a52492d877a53d430886850dae4ffcab286870faa1a2436c86230dce57c4ad1857b2be601fc1f3892d042157ceadd8c6d2bb231c2af8d5bb198232f45f883d306525574af98b38aacb56ec1de8ab515762adcad185f10af64094298555fa9ea26dc2ed955f0e8b184434486d90c461b9cab2807f07d20f9c20095e12b4608442bd8744abc30cac34387b31a7617f4234838d076630b2ab2c5f718d64f54ad5555fa9ea184434387b3156a4dee2ed85fd0a96272a4dbc61129ea1a2436c86230dce31cc55e8cc300fe568c4b2c3e7042215ec496c4010e8b09142cc418babbe336c1528745031625fc4e0892d12ca570c4d949658c1e15cc252c33b094a26fc34486730db61c5427d85ab09c210c44dc84690cb5129630786890ce61b6c38a84fb0b565594218418b854a570c15295df19b61d149bd955f0c2256ec30d83bd0d0a1b5c4b282b5031653844db89b527fe174c3e689b1094a12a42f893cb0b9a260e2c2853683171844aaf86730e2a25ec4c195e11272138c213825b03152596308955f0d0a1b5c34387d52b760ef4af894e1136e25944da93ff13620f4c2f883290a62250caf9c57b2b0d57c6308955f0d0a1b5cadd83bd130225ec4c195a327fe0f4c2bd897d065255729bdccdb26f557a6ae78938a6f718449bd94e1134d4dee308955f0ce61c5431186ef12f609c49bd842d1c1953862b595b899b7132415c94e08e8b0a94ae182a50e8a578c06a95bb077a2aa4af4807f2bde346430786890db21b6c1f483e706560cc42008c590766336c2348411086557be19d8d8b07d209bc36485a90d0957b61e99045864e4112554d5e315522b74573833b0c1e1a2436d843508222b1aaf5cd8b04e157a6af195e48e8b0a943a295c3a93e0f4a3a2c2a52b851ae606a83e90e7e1d143aa86b9086a355420781110961578630894f528c15766812955cab87570ca7ac5692bc1527e0138021293d4ffe272857d0ac13b4619d86110d12568c36c857b27fe0f923f4d5d90fd253d476855e780fe) (q (ReplayFast.packedGroup 6 0x573ab1fca25097a2912b1ec4851e7958ee2f6825b0f6d58e620a85ed0cc158de20b95c2ab23096cac8563584b658c4b19c40f0d6958c612d85ed0e4d58be0888162aadb19cca0087552ad958b607d9174ac570cac27d54059bfa5014ae7562989c6158a6eccdd92b87049c15c95c31afd259630889649bb3105c6ec4ea9ab9e3ae47545627a7223aa2b12c6130c2233ba736c68509c639b228fc1c70a3d578eaa98462a08b41141ec4f4d9e9a15829fbc3c307c926ae1e1833b294e4fdc3ab81110dae26ac9e554f5a9ea578ab11d3a707695886593836e9cff034c73f4db19b621db2aecc505009606c29c2c61b2bb13bd62088ef488f311e461c846f1169190e2ff93850c85587e2bd84cf0951031e06380f6ac231d9c24e447988d611e446d5605890a182a6ecc12709920ae46ec55f9ac2201140b355d3899e15842bd84a8aac33c54282541d809650741a84c878046009c2104689990e0ae434495e52ac10f9e06983e6aac31a2464393dd850e3bb26ecc5cf083e4dec00f95f88d130ae43448c872c124f7468786111bb14f76b048689190e0ae43078dd98c3615d4ae693dd0972096477e4689aba60444093960d2c121b246ec956102221a2437696052c3e2d3c12d940101a6239ab0fc6890dda587aab0c6c90d121bb4ab04dd9ac1a3762b0fc41327121274b0ec4d318ed581664a960f19d955866578c69271210546544dd98d121bb465b8ce91a1e104cab04c879bb2321aaf7c60f0c22347a6ecc4c91bb1321e64395d30d9257bcaeb867327de24b2643d6052ba61b24643960d2ba632bcb0d8cca884b11ec2125605ac0a5824ae986c90c265866b0c961b8bbe354ab0cc67327de573c5a156179c1e50fc5b156158aea506aab0d56109395816ae98a9f0c265744364c6c92c09584e1958c6f8aea143254fca9f0ae615ac55c4a9f98de15b454f5611811a059ab07c41327115836309861119d1581663484bd195d57a669d85a11ca54f76b0293dd0a0d564e30895929a9f353c37795e904d53c7e31186870dde1ecc78f4c87990e15ac2b68aa0ac1358242b5960b8ada2a8ab04cc910ae62b5a78fcf1f04d5581e2f085dd167558162e684ed26f557e607195f8ac070924175560199d657fe2098cb8a7ef12ec9fb495fac02257caff5601995232e42388c2aabff314c2358cd6abfb176c2f085dd16dd57962f795e5194557ee244844aabf30ae4156816f02c557deaf982acabeb57d423a847d187157d645a847111b557ce1328267005157c617392089b83370465148e191c20f0c45f55ef8c26184467c4d4f8f7a353aaf4c5a90b4634eaaf2c1772b85578616e93f0abbf177c2f08b42abb30aac9f685d099470b743294ae78f861d9c9c44aad95ce15ac2b68aac95cf2b9c2b98ca29be713942be8df31c41575eaeb856b0ada2aaaaebcae50ae63282ae9c4cb1bb30ae42ea861b1bb1321e5678573190d3c0620785af1e0157362ba87cc8bc7170421d93f2891f123c2f155cb86ce14daae1c17d27e13b160668ec49e033c0422855b9969e12f459455b7834206c2acec4152b39556eaad86e2ab27183c3098cfa8fd3184c3f4556f89d21422ab2c11f0559557e0678270aabb1bd43af55538e3e1daa5b9c5db0bc22dca66fccdf0b3a16a4762553baa0a3d5e9c787b30b5a3d5aa9bc5a3272154b62b786889c7f38fc30054efabc633a46488b5f29d7184c25e8dc4a9c715dc6ac54a58aea558aa4fc5711b891bde06781830ded062e0c583d4a82733ac25e8c929e574fbc79553d589a6335a9dfcceb097e26b29bdc1ff27954cc664a84bd19d9452693f81df1fc540e65f384bd17ed3d4664684bd19c93b462b484e31da13b6615781ed1b313b462ed954f148938561c9838d07024cc2661c6730d6b4fbc38a826f198613ea0a0c25b019e1ad40a04dab80920d4a0c5c18b1ad3105c263812d096135962ba95c299bf34ec33985a32a59336e54a84711581331e4da8e0c99870cac0668450997b26b42628c92993313144894c6b991a13144d34abd992a13144d74ab7898e105c554c04b008e11424e0c575293d26de124939a936715d42ca4881910207fa3f3c2cb0fcd26c62b48e151e4d1e0676c878092f715dc2ca4965a77e3c9a440c4ed2a7520b625d8ce88e371c5438d4641822207b49e545e38afa178c32047e98826394a3a2c25b0f4e504a36cc4d319a11b2625d84c119051ae625d8cec894b11b466c442581a655ba193ca79159603b4440418b87aa0ef40c585670c5618c42bb85752b7610942528f35064e20b436486b91312262c49d898f09c626c2364ccbf198a2cf466385eb29dd1ae635c8c71197a330235cc6111e6a1b6435c84c52b4615ec32785d90e8a2adc4bd8a6c8d732a7c6368b230bd626ca252c425196e062c2bb87e9084a261c2528611031615dc3f484250aea159c1de86b912ca1b242b38b2304b6574c3088efc92cb1844add85750aee18cc2b383bd157a2a7c55d84c50d0e5394ad189b70e0207b42bd955d0a6a17340de8a6d0556096c2f395928d73184463584c50ce64fbc59c88d11d651296212818b0c2215d42bb8567077a129435c89c10d93131403f86852b460b4c3648964938356ec1de8c730bb626ceae987448d73159c2bb8575094a184455e8a9f098a1a1c3d9937a894b56ec1de8cc318d62ad42ed84c50e89) (ReplayFast.packedGroup 6 0x13b42824d1f9a3e2ba2b26cbdd058a2dd2a01d2b10aea500c286564b86ee3ff2b24d2b118dd591e264841f024a59161e984b49b3b573c3c78d9cac8704842585403843e49d2587c1ef28051f5e3eb8b0e9d3300bc03143cb8abe0f2a4fac9f3140a0b1450649dd93ea3a644ee50d99f6e436490a4d1f9a3e07bc5ee564186fa0e5c7f052b1a5622deab1dd5fd1a754ac6958821f259f15d493a45998b16166293ac40d0b353fb69678fed03be4a327edcf9108be3ffa7e6cfdb24ea07947e64fdb83c2078c7ed49f585960b3c4fa46438bb6190aa51c5db2945298e2a28a62961f2e141678b0ea563011495856379a1e58d664a83c319d94ac615f85750baa141c2e284eb256158ae143860aa5374d4c28c929aa5933fa496481df2509585e265937d0052036422648a3858a228ab08cca909a632bab06c8e72bc7134c46d55df84d21e42ae3c04901c51f5e16582c915fd1c0e38187d6ab8702fc06085d0905b176c4164fd59d9e49b40f18fd4ab7313242575403a9e60b24a0155b384ba096c57b557394aa071c6845565897a1912aa7c41f09613b3e0f081e51f89229e2368ece914b229423688a508f6229a5f6d573196d22965f68475114954de23b847d119553be2f0960c955f2abc236847b10e92abe557847510e54fae55d8ac908de21fa762c5ed082a0f0c25e84d31a02554c24d4df3877256cc0354d7b89c61582680c4d31a01332630786111991340620a93ea8cd319a49bf4cc385ba0c242c7865097eb0a1c3034bf18dde562256bd6110f8520b62f285e716951d1620a8df28d130ae4170956488571a242158bf48d73132c22646b591e211d4668464188561a246808ad316b618442b68dc4885f340cac78cb288571ad432085cf04b20994133842f1a1a2d7c13586ef0f7a10ac26585e12b8217f42348549089a112ca778c50885719042178ad70ae22d7c2158cb71a1e183c6e295e3105910be32082590b9e1d14265842f08d2113422580cd065654da217c6b9085e1d1427185690c22190412c85cf099635ecadc8cc28d7310bc3a284cb0c8209642e78127096a577c76286b8885f1ad4271861117e210bc6754bf1ac6e1d163a28bf10856553cae195c1166e12ec5a755c38ad21844b0b554fabc61902a9bd5c71c1953be06d83410051538620a89cc8d73132c6b846418c821ae4b1b868929dd4e3e25e8c9095cf184425e8ae69da354dc27b46418ad2538427186410bb6553c35c96371da228f42ed856909c6553c20a84d3272e2892320d4e10ad2138c3208ac10bbe553c4e84641a9c2138c30886b92c6e0ae4ae1864129c2138c2b486110d72132caef938f2c1a14f45a18b5d082a3cd426793971651570e35c84cb1996177cb068b4ea9c31ad435c963719d6138c308842f99ae105421746b98d722b5c2b88bf10856343c2ed953b0a96294a4d5c5690c2219cc9f7871529c11ae635c874589c615a45f895df2c551ae63a284e30ad22fc435c85db2a9e28cc2b486111a7612ecb1a46b98e8a2fc42158cbb0d7226aa3a2d5c3081e2fc4aef84e30ad21844aa7874513d158d62148caeac57553cb0ed61d146512962528cbaac3b11ec43156198a96295a526c57114991f462ed87d0a8d751ac27b560d8ae24cc42078d7b8bc2096c13586f90dde1b143de84fb1af617fa646d3911c1929363398a2f8e2a4fbc138826b019a16b4b158450935756ac2a582b9149a26ac5174bf18d6a1a2468186b5191a2fc4af2c4c119252fc635a8d0d2aba32345f88c92abc7173cae155b18dc21c62aaec5710ad22b92646c6b5197110aeaae842b0d1232cc5698d010ada1844668961b09823232aaec42b0d6a1a246815507aa0e1012a75c17d1e6951ae362946a925b152c4f147bb8a7a152c52847458bc21d12217cb612c7624b2215c6b529d610bc3dd86110ad210acb0c47bb99aa2d7c23695c08857577c214c7bb085210ac663442f8d6a343466b8b610822138c2b4861104b617b421794aea9d732dc65c8ca9280a138c2ef938f0a7a32d4170865ca9c338342168270a80b15c42b48ab8a75718446e2503988f611b446d4df38bda03b46f94dd9867637626f9d5e30939376619b8c1a8f4b1e943bc46b58d6a1a245facc8d15a634042b68b5b1bb253ac672446384da557423146b58d6a2b5c6ec960d0ae233a464884bd0ce64fbcae78b5e8d6b376427185690c220ae45fa95e51be640e49d58b4318ee179c12d84bd0ce619b4a70840f1952132c35a53ab89c618442f2841509a64e5c594933184b64eaa81cc4e30ad218446658b4f0bca096c81c93310d9209ac37c86f30d8a1984706840f0656590c240844aa07312e426590390cd910be2718611082219843bc86f31c1a10bc137533184b619cc3369635207310446574df3ab6233b235cc6b9197519062b4861119da33649988c95082a1f0c1e187670c812fd62b48dd90c22138c9ee8bf520720ae46f996412b7212f4b0e9404ac8318443e18dc50ece2ca45a19639878656726f9c5690c222d3cb2295cf0d9258e437c86f30c0a197c36b93830b8637cc6735039ac8233b25fad03917e9190624f864129c9590627186112b632d8cb208cd897eb301c5fb8bf5160e1794ad856459b8a2d3ab1cc4e30c2256e412d95cf0df21bcc3628e0d2c8612f4b1c8c76ac87320c1998c40ac83096c20a85ed0f6e)))) (q (q (ReplayFast.packedGroup 6 0x138c19d84f507861e9214dc2cf04c60a6a753c4151d4d1df6b7391ad0ef9030605e80c109615ba62658450adcf04f43be504b827a04d48254c0da5da146493b4b81847e0742585cc0d17020b3c58556e5832607fa332c3fd0cc95b8e22d9628a79b00c418883df279a5b8604f8064adbf07b40888297055e2eb238bd379058a1c5a912d23d21bf48940f09214a1b70b7c32947d9866613d2176c7d905d9431e863902aa09f413c80f50cf86ce008403750cda062433c09b90dea18f436c09b90cca09f431c09b90d28efb417c09a904e832b06541fe877ca35b04ec8d65373807a56da83fc1df20fd45f69b9810b01fe45f2b50d6df02165a82b6fcfbd02023e0a427c3c3109d5b760168080adb702e407856d98172045ab6bc2bd02c95b5624683d0ada703fcb4750c381fe430ab68c399070646421e2d4f707895b2e18983f506bd4e6601680629ee70074b65429d84c60a726bfcd7f27323dcab67d4850ec506e60258029068a06e2b66c07900ee4132193c32700fe2ccc46480ed19015b2e0128352abbf009c01295de8d531aa434156c98af21412b63c0af03115b164a08913038e26a2b61c1a303a95b062f881daad7f05b40b156bd8076038a398c0f7003a01ba00cc32106dd004e398835f002600640e1535f980e26bc0c188f882c315dc0b04f578f960c22768c0d326bd167e7ab859f1da13d5e7ab85fcad7702a41268064ad730fb420341b9809606e272dce5b280d5a8e30c96a2ad6f4df4225559585765652b5ac5771e7159fe236967f1acd4d8e1fb83f107fe4d8a6cec5e71b395ace24b91b6ad63146c28b9308a98b08cca6256af9a2e5ab62b78ca08233013c08c52b1805e02dc09a80a7022e4ac403156ab88b25982832c3fb20c95aa61fa831306b95a9e1cf9454ad4b02dc08b4a71871e0f7c5384693805e1a4a85cc42d067935fe08280ff217114962928d7f050952de26394b68a47071c29156a389921f32b50c0ff22a535fe22e86608c9b170c2e081271afe0ae4326569f890e3df2b4ec2c52d255a6e093969985720ab2b4bd4e308555a5606a8eb2ad27097414e569181a642fab47c0a7030e537c031568d86f24cfab45c4cb27d15a261a393cead0f03ec07c8faead0b185412e86609e031bd430a825d0cc21a1c25c8f00ad0715dc12a8596ad0303b48b1567f8f661d4c9f0567d8aea59ee1a38f16acd714bc0eb400987de0022b14c0f92cc12dae2678b6a9af715a46bd548b8ad258a2830c61728213c9e2b48f26824b1324092448b8af2122a5e2c60f17892f6e3078bda9bcb131c6f247a3826a1e8a3cec0fd0f3919f6121867c97770144a45477d8a361df483046eb871600c4031400581fe00241bf93c10dd6005c0028bba9cff3a6c12e8e7ea9d753ac32e565b80920d42b25d1111fca03ec8be5371808a01240af5353a87a3fd4b259010a01f4dc49a98385201d59262e085c3019556b64aa8734aa5313ac1a28504a983596c28647e989761fa29ccc10501f23e1a958d4670ce114b629685d0a5330b2444146419856130460d424faa52059a0f8d29925620afc12786412cd606b40f881af099659226e6c3d70139190632081f10512508413984cb0baa15d49cc9298891713b40d68506849f07c426595ac835706ac10241f1a53215d4b26941b035a06bc274946d0c824ac46e680710522122c1a883190a1e5304102895f081a4ab49879097262a4c1c7f2873507ba093c61081f11711530693a82bf284614dc2e1811f298159e60b48165017a380ab26c5752cdd304eb268c12acef05bc0af567587aa0272ad6d2990aea56b2b39c4ed227959c601481232bed59be206966d8b161652b35c575045a142c2768204aae30b24ab894f2accf12f461243e187c21592b2ec1ef04194a8e12b92749f1b3e347d192a31ee959560f794f309ab3d2c2b143c78a7613541e3565382ee057a5edc6150c222f6ab1bc6150f192f163098615178957960bb84b4974b15cc2b68ba4abb3579465c554f9976130464a522182fa0ab2839d22b20e608249104125824a553a94cd299259d511e627854514294a663208256a27b15d42834641857a4ac42ba85d50c82132c79c913d04aa4a64b2f513d8aea132c0c7913c89b327041ec44d5a88e135410484d8904b00d4412513d8baa0af431b85c52cce57642854641857a15d42ea913d0c8218dc24581852ca9576615e816502d2594439c487f8aea594a320c18f0c81067e2e6819f2bb1190689e82bd256215d4320887f04aa4a660d688a1840a08aa43fc95f227a3494701913d0c821324958815f022205cc0c2840d07aa122c7be887f253258da43fc8a111fe21fc0f78d42a53315d42ca857b2c1a528a692c0231a491906b2e8640a00b4a6480281df25b9190625c8640acd3012c282566782ca05a4b2880bd02ea012404e831b005159965c88477175544f689e85752836162a89ec575081a16527bed13d21be3df407f90beacc728cc0e38cb4acc302d4078565f84aa08ba89ecfab1f1e041489e4fab81f203ec7d54b6b87ee2daab2ec28d2789596e1a884eb0a0d596612a8205044d595eb04943e83eb157c0fa565592be16d2b29c25524e94fee12e93faaca3009c0ba964f832e0272b1bca5718aa58dc47c805f200957ee26595faac934df4afd5403a7aa33aa958d403256215d4b2480430362) (q (ReplayFast.packedGroup 6 0x16e40b5816f02e235ac25886511b12365c31f849719f506ee12a8ee703460f2c6088207013e06ec7314c118ba6175c52cc2911c0636d407d816d1bad06ee10f8255037628662e982911b0506ee10f83cb042639dc2e9825507a606ec1ef827785223b5a0ddc5d305223b6a072c04101c9068e12a81a3014e027c70b8bb51add068e6a681a31dce175c12a8207043e06ec50c8e2f1b1a09dc3b08133027a530c6dd4a19842639dc3bac5d50bae19960258354879709540dd41a38346087e12a821f0377174cac541a384aa068c0dd80311dce18b431785d7079636546b9838b042609dc73b80630cf21aac3b78d970a6236441ec848d095635ac0b292b12986358a298c3db2d710f2e7738255040e35342e9958b0062175c13b80630ec219c4099813d297e530c0428dbe84ef175c0828e031b6906ee2e982911c4d068e027825504ee068c70b8e2f176a084c0188e771c3e1644722823d1ade38bc2c88e45040e0f4c71a83f907be1dd20d1c2771a9a164477385b70b6609542bb8207079614cc29881bb06ca0e940d18e5d1e162ed40cd8c11021636340238761027a36ea0d1c04f0062068c10a821f1c9a39d4735823d2b76042c732941700c5068e2e981a30336304402383d3052236d47718edb1b060414018813d14e1068e02b862f0bae081c735822d1ae6042c0d18761005204cc070804c837706ec1b343cb809e0f2c71c81d726ee009c0c98e4d0b2239d411e8079040e0f4c732855f07f253a21e5c2771a9a164412a8665176a084c73b83cb06d2422c2ea85d31d1a318450c854b18ad0f2e2c88d4d04ee19941098255176a39dc027820707a60f2c7888f4f1b363ccc74e803107be0fe4a3443cb8ba60f2c7898ea11b3e3cdc0f193cd07be294429e8a2c8797296452881e31d1235e473c8e91047a0c441ef83ca94b3013c7468517074a3a5c6bc8e791d22042c9cc823d282d19962ea85d71cde39d47248e5d0a2e078c52c8a37067628a213bcd4d0b2217542db85b30bae0d3c1cf853104ee075caaa8e6f1cea3984724824103c6199213bc5d50bae007c13b4f098482078c3784ee78ba6095414885d529a239526dac5d3052236d241cc85d01aa20e2503c0ab140d290666e854b14813a3674685170a323c92746cea10a2a3a326a6d07f1dce35341b885d50bae0d3c784507f86e21032773c5d304aa0a4483f83911dcd41fe12a907f1a8b174c1488d44a117174c1448ee69cef009c0108e76a0ff0dc40394d4d86e235341c4838b00e635726a6c3710baa175c1a783711e220e5c0398d4ca0f3005c1ae4f67a47a48540f18fb685630ac47aec1750555262e42680d313153d6e7b390791eba07847ad507983c6079483c4f67a11641fc7b352999faa4b228efd29911091a7e34f91df1f5d47460cf81b2a20f2de43954a099412218a881d1d103c63e7287cc2c905962bda504ca090306244a848d10721223dfc0ef9102a12343e40f08f708e575bc4848872aabcf15bcaf356df8ade2a3ab18c37f06e63fe2ae2c3892699533e06a95c528012b9e2b58ae6a8df13a42c485f328de14c29fac39f0a094cc62f09330914f177c453537f882211b4219537981aa5bf2866d37f27ea4de2721ce432199337e0678cde85db0bb46fe4f4d878615ac7a6849aa8df51b42ba96a70b2943e60f181e521f1484e10490e6a423170c2e685308d5f00b42aa96e10d5e19e28d4c0fb2211431e0168776a18b0e14a374eb19d62431282dd05b235204ec868509183c60794909449d882a1272831c3dd1b51400628c9000a0bb04ec82e5053a0c642427dad053218d3ece7d98f5904123ed27d8c5c3299d1cae9088fb086bf0c4c1fa837707be1cac1af5547856a0abaa99c027004a09a2a97c5770f9953262b58611082a0f0cb1887970ac1521e26582bd20c14e3e308856b098a1a1a754c5691d5126c679389b10f06168ca994d3d8a96167a4b1c963097e2fda674d38f19d134d62bc834d2a5d222644480d5107934c60cd966a9a4315bc2cf48d58bc2217ea6495ce8ecb16b413546818e521d92068c8db10be034423d85d719510346084810701fa033446a80d301a25c443408d209a5b09dc0db4d218c5a18bc69881688d030b942eb85d30c5e5c4c6a28d3505f20c0c6a48681028e551c69696df1a791a066a082350baa34d40d98207026634840518081290e1a02b89d3a71cdd5c462e982911bae05b471348d581a62352698d4411a6136e66dc96a8a9db53b4151570f8ae2167ab86d4bf1c255c2e3378060ae1336e4033570799ee0edab82c39f1e215c0e2708a889ce7138473946eb81561baa4b2c56912c9263e4d680d5197123562e985d711aa033c4c74cab88f623ca42fccab2e06217a655c5d30bae32ac65657038baa174cb8080d311c55c062a58cd090bf174c2eb885f146211ec5214cab8baa175c655854b14615bfeb0688f8ab333144acc8d0c854309740f782a08a3f17ac28f4dc182e205ac6e056fd89865002b7dc61109c652bab7cc61527355bde2eb82bf16a51f4e00f87d2adeb15e4283522182ee4882b79c5d50f2615e45bd56f19f8248740ef922caddf18c43198164addb066c6454699a3ae48748aa8fc10d324912a9dc5db0ae254eab75c5d70c32131c31b56e7895205f49fc56b78c6218d4115564f89965ada8d6d64f063602723d2c4bb0826) (ReplayFast.packedGroup 6 0x40ca0e4ce17203e014c003902f00b603d411f94ad29ce004c815827903a600546cf8bbb020240c207ac007205e016c009902b1c2e407c03d8077013240b480c832102e605d40bb9017204e40cc07a845906ce0ea4818400f8386406c003902f00b6385c80f81c900ee000c007901902e605d480b902701fe312c5c141c98386406c003902f00b6016470b901f206a078c36586f1206608fc8138e0b00d219e40e2c6ab0edd070e003902f00b6016470b901f1ac605ac0b78f532032409c03b823f0de2078c81a405b815619f202cc50f002640ac02d8f5303860e8c8148059002640ac00c8007205e385c80f80530eea10143a38711047208cc80e90212046067410981fe8387004c1b6902a80b7143c009902b000e40bc70b901f00a6070c02d83691bc60c64816807b1c2236a20e1ce17203e08fc0e481c5204e382c3b983f280b7143c70b901f038640c402d903503c60d84001855c8387004c8158e17203e0e8481a902903c600c408c805980f61ac2009c007205e385c80f80530026405c0bc817302f605b481390192066406c11f8077015e01647a9837f1b2d016602c807281e70dcc49f4059800e40bc009901702e6406403b8e17203e014c0b6901b015e05e4813823f02f640cc1b88d968027001c81783ef1c2e407c0298059206203cc80d80af0026117c819817d02ee409c80c8e01047e09e403b94ad177652a407f8f5300e60dc41d790350f5e40a2009c1c3000e40bc079901b07de02bc00983710cf5004e003902f01e6406c1f780af000a004a0e1ce171afa407a079c007205e0fbc70b901f1ac605ac0b8816f1ea6406481990270156117c1e64059800e40bc1f78e17203e116c02c901b1ac605ac0b78f532032409c05583cc80b3001c81780af043e040470b901f01e6198c3c34007800e19f2009cd951ea5001e81a8e17203e078c00980a7203605b40b5816f202e4064813827900b20ff413f86a12782001ca2286750b0e143c5c04059802602a481180590b2240da009c79b1c2e407c0f181c3205614641c28013047e409c70586630ee7512c03441c39c2e407c0f1879b162240b403d8e1f0386382c8138773202e38d61b38e33804a03da3b9c23f04f21dcc716c50f06d9382e0b78179203603fc80b41c3962240b403d8e17203e078c36590330f36070c81b83612062382cabb8e279a4640a2705ce17203e014c3378e0b1c650d8670b901f03c61b2c819839906c1387e588902d00f6385c80f81e30d9640cc3cd8371074a40c402d836180d219bca6d947d1c5a409c0bc8175202e11641b04b119c2e407c0f1879b0cae0dc41d2839f205200c458890370aba382e1198e1e8abb016c70b901f00a651dc03b901902e605d42ae4b1183c6090458841a9835208123cdce17203e078c04b86cb20660fec1fb8df720551b2e70b901f02f605f40b890170d96409a2aec55d204d1e1e13c90268d97531c80d46b1803240b233ecd631ea5198e0bc817502fa405c70094952065161e030806701560e441c2902f20524e9481543fd82da05ac80b866320310fce0b7817902ea406c3c3901686c33804078405ba062382c085816d2035016681a805b203605b402c8e0a80b7042c818805986c2016c80f80591b76405a1b0c3fd07e60fe4815902f205a07461d2865680b7145c0f1824100b6405c0b6901b014e2c441b88385072240aca2a902880b7090407f901b02e205bc819902704f2074436586b10cf9016607f901b02de409c0b890330c7e0ffc0748e0b0af601442c380ab00b640bc32a8e271c6a1e6ca54836100b228741d2902a86c3117c1b0458782de409c1218171206618fc1ff816b203201dc0fb86b10b0d38d60b79027048605c4819863f07fe161e2c38e278a1e076a3c3c7872031387e2c890229c2f508c80e41c3809e090428b81c30e22001cb854df7ab7640b26dfc0ab0231087e10f86ab0d4536ee0ea802301ed36d68188d9f8752433a07ac05104f203d4a56948f29ce00540e940f5801e004407a4d9ba89201926cbc3f1275136560c2901c9b2308d43884d8d80f208eca564d8986424e726c1c7911bed35f628c90348dbb08f436e4d79874650826b7c07928752c4628b8f09000600445884d6b80f60fb4378455da02e382c2ae467b8cf60d826b1d3a720393536b018def04d529663088a589a8b21ec67dc57311852f5e2b7887096df11ec659477d8efa3b2a585cb0b17ae0b145b74b7f96d2302c1628bd2961333ec58482cf16fd33ee16582c915f12bee58582cb05922bea451c8a3112922b608381012175228e45188ac912b477c44a4c13a3e23e8c08191368faf1f5c6094b7da1f22c1c1678b7c9823040c084810b21650ac615b82b0924740ec104914491af556446b483b9076033c0698922907721cc06a883a97831324b214a598c2618545e04a199c2244623bac775224a0f7c817477587c60f6c816440b814a0f741f6950701010f2e1878df484ef59ac297880c8347068c12a8d4504aa174c14893a71ca903ce22d80f2843f0fbc1bd840a8377174c2eb84868347353410f8255143206ec10f83cb042639dc0d18ee704aa081c3ba8a5907c6174c13b4a598156174c2eb8a591cc506ee10f83cb042639dc2ea85d70cca353410f83cb042639dc0d181bb1b2a30441e98d90982316446cf82131afa157c6cf862d0b66))) (q (ReplayFast.packedGroup 6 0x46a47ee5125825e446620f80caa1f301dc3884001846602a400096baa1c3307c6368337192d093605481e5049a2ffa6b5c1e3072e35aa682cb1916ba0d6c5a144f989c213e236cc6d91a0942eeaa485faa1670b74845c2b50555420e3078dc4a0ff4c7cb589284a0cb484c003503b82e2194a81cc2e325e140de0b9815ea06b05d40af4061805e029c0828060a05f0de48175033abea314a818cd8b04d940be49f80312e1140b603c8075210526462bc899109163c52299c5c30b9a14ca815d55d15be15b468b50298c66585410e859a8fb314fc27087d8a04f133c9cb44f98a8213e2811ce7b1d491c1616287052d3940862ee85450bf9253614891f09133253406788989ed304047b44991a042141246bd55911ae033c4c850219abe06bc286501f89165582499c93301aa2bc24c2c98501aa2332710d1af1d492dfe9c18e2092a34384b43913e88f711ec634489b91362544069883e91370354067889a847708fc11d926896132c245bf501d8d2612d2230c41509a6118280dc5e10bb62d3280cc82d0bda2dd203ec4cb00f90f9601883e4839708fc0e5501786fa58c27d5c56d2cb93e4e2a5954a9aab130c6aa4e3183be38c27c4c3f51f2508f62db823c81e70fbc07943c7a8c60f1a7a9c09f2731058612a81609e9f00b4b704f3f81fa5aaa79bc45720c93cce09a96a49db715dc76d4d5b898e356a792c3b100d93c6e03a96cc9e2715dcb2c479d816a1e7238ec0a70e393c2615c96709e0315a4b134d018bca3402773c571041d3b8e07e8faa9db70aecb2f4ed7856a57825f2c4db17c93b2e18c832308a13a9e15a95f69d4306cc0db819d2d6d3a46023940c93f702844fd4e8d81ba03840248de49d130824b6e4e7985e618da3c4c0a30f110f2e1bb83ca85ab18fc16a4e77a7fa4c1211ec5bf0b9a171411e4e758a7a317a736c73f045d398e26496969cc315dcb7b45238a8e148a72ec5eb27f539560eb8e3909da141a724c59528463916b5385349c4f15dc12a873f2cbd387e2f890c92846506a70bc3bb0f8a0ee238dd4d90e3654aa291c5ed06b6148a708c2631d3d382e066962e8a3f138428f4e018baa4eca66fc591061133662bb93c6992b151c0e3929695df0aec57742a39e7e0cac15187b31e021ec25dcc07f098a4e2c1084b2788e254da23cc4791856233c2398ca8942f3494a614a11aa662c9a4c5c2b9024e4dea491c9b51bd123be17192f291a7476c8ac80ff1f8920ce2f095148f470fbc20346a9806a0cf435480828ebf1a1431186c50dde1d7a3b6c5710ef61bd43afc76509ed1cfe0d981b70aee5542002c3ef00091c8608387c68e3f0414958471d820a1e8a372c53d0bba532a349c13102ee12ba340cff307ba3fc233ecef1230513462688561144d16c649191428aff2c9c1b34561942213441988a1689a352e4508447f9316035406788d28807130ca8941f5842607d21f4c3fb08ae0d74340847e87cb0e3c1b1c36329be004a1cdc0b70d25059e023804302cd0cd602781df046651da196c56f0ad63462075c2bb0cf901f666c8c950afe01f4688848118a901f668789af098e12e431a846900fa0f94676856b2b260f0c20a83e909a2342c272835b0bd203ac24f811102262f345b180ed08ca1d7c37287950aca07b49e582590b6108f6593836a81d717a41ad84e5106a20cc2b5876b0eda1c7438f87210dae11942b0856501d608f452b805f0a8e0e6c1ce8521065a0cd4201948c87d31054753876b0e3e503c68543e588d223bcb7f88fd082a3a9caa9940e80fb343c4d78443098e12e4318856b1e2e58d468283330e7e0f941f4840100fa01fc56d8d7d03220f549af8bb88e7f138c39f87150fb2153452b457f9a1e131c4d78cdf192a5bfc477857f11c9337e64a856b097211a466f4a1d943a152c62e4c89a6be06448f84ad1991215cc5684df7a80634426dac5771e3536a626e817d0cb9367e12e94ca9b2f15a47364d95867632326bec57704aa166a27ac33b09e91e660c187989adf0afc0b14d638aee166a655c025004203724c2c0d3019e26125ddd4b3177611ec6544c4b995632d2296c52d20ed304e3198304977752cc66b4b81a2f6443c07d8fe296232c4447b4b53ac962d4c85d81091f112d4e08180fd1ee92c4681c88ce95df095418248a3847235ba44bd17d18250a8612e8569054207bc107813b04dd22562b9807f098a576a3d7c347089e172c9e747ad8d2a035a3cdc57b2d051e1e0f7829a8de3152c51e46dd88da1a82365cb5b0a9627a2358c08d02bd1a86208833b098210c233ec5772dd519eeb0c8d048cc70ae430d85d716a5161e44a88a305960b3c44b455f857a0c222aec03b15e514b69168209244514a60ba967687fb02341f9c02107a50f360578aee839709e40e5436186e2195a13fc55f0db9087e0d381d683eb00f4aa241c987de0dcc3d641c5875610320e1c4ab07b1046e08d80f5891a0f6202dc5290a59004e053810b00c5003e11e81f4800f19f40078007205e004c81583950716389c81840598752195a007c007205e003c009902b07da37da007c007205e070c80d800f1ea60164813817902ea05f480b8e012066016c07a903108b203c40e286a281eb003c7a980131b3e40aa02dc013205604046da4059800e40bc02d8059001e3d4c07a81c32036385c80f8053047e072480b817b1b2e) (q (ReplayFast.packedGroup 6 0x133c151c111296d044e15188b90826044a254c4c717c9104e2f7829985ba328c0b881772b2a3b5a089c299054622dc254841302260a8c1ea88b9142a31340d9935f10de573c12d86f90de61b1437f94d90e16138c16f93f90cba15ec6228c3d2992307a089caed14d224dc60c8b17162a2c4c58e825d03de044a209c299054622e4a7580eb189a1b9436e841289530a6430b8e6108560a6415188b7095121be534886f15262a4454c8a8f01da0f0c8a744a98c2e0a6473084cb189a503c5c88a95188230e458c8c51183609742f684a891770f0c8ae48b9a7ba0a8a209d40f1836313c6208b191872314425e83c3082a104a45bc4db2a0605d4a5b46e595da503c5c68b8f172a19b620a8512895307bc27185711d1e0f0c3cb96332a790a8e62984a905460b7432e8c4d1632313c12d86e48547313436e88b9189a12a414c82a317222a546208b19116e105c2638111145e12d43cb83bd18463142151c29901d62e3c151866c916f098c45b8ef30e8522e645c84bd183522e658c85e1281e40cc69d48b78dca313a385c8b9187e317c7798e9e8c9f175cb45411387861054089870b093d12a6254864f11752166730842a8f4b1b743d28c1c854713842ee82a28c9f12a445b864f0ade22ba327cd3d10b112a62548be1030604cc0c8903309122532254c4a9182e0a6430b8e610856314c8198b911d561ecc3274a9789c653ba254c96d0c2e0a647308c2d095230ac54b4c2da066353c6294c2b8ae63072614c5b102063eca613c7790d86522a060c0c11d19308e0f78d32983324dc25f8b16982f25b42628c1a982b05a4022822097275a845c991d5020644c25c9d6a11f39284e0bb8a1285f70bec81d4b03882a118a53aca7516060f741ed908e96074bf41f190928d031a047b183db07c63d8253ad095261a0f7c97f4a1382ea194a507d5df06a5118e2f6846292cb05ccb5f4841aa6615fa393c0d51081190616e85a1831e157a24dc5df2a290a6661585a1160619042d082990e4e126a3e0c5411bd1126e320940f18763074a1c84110f4a396214cc5a10ba60a6473185a1189a1904a0786dd09361044adf8a0f29d61d7c2a08c4e8b43257c3208c4d0f82305c2b7833b0b411f062088c1b0c82257ca0795be8f4b15ac62c478daa1e3a6a177c18305dd126e60b8c3f093630da393cc39082231442b487268eaf0cec4b44299ac7a0a62393cdd9281e2c0c729441d896610741e9464fa8ae30e214ccc2b05323134327895f1bb21b742d0d40f1ca6168469d8c528dbb15bc2b48c208533313414c864112be376436e42998532313426486170aee0afc31b834f12be120c6ec8f0a8dbb2a542b8940f084f19cc7298dbd0e2a109a333c183019e4f62327c4c312d917e637f8e108a27138412d8a892a0112ee75c94d8895315c4b6f441389ca17e214cc29918322e2460a8c1d184215a425d940f0f190a6614c8413185230b46188513204e0f0c25e8667095117e613185eb0e4e2c043cb95d288270a6420985f90c9e19b6a758c448c9f17e4623833b0982284c2a089648bf30cec2b7941a8827310c20985f91e6a133c9cb8c588bf3310c20984c118ae316427285f9204e12a22fcc3c30ad6503c53a42998532305460c84bb183a308c610856928764ce42a58a0e8a2710546134299a81e0a646218c29189215bc26086730eaa1b7461b42998eae12f43e0856f053230cc5c994eb185d0a66a758413281e193c2fc8c6318c2138c1e1856f097a3664ad18ae70532144c33646678af6568a2fcc56f281e17e473a464f88260cec2b784bd281e37841e184e30f4a3c9c62d84cf0ef21b142bd864f0ece1b0c2ec960f0aca0a643334de1a81e39cc62f4c5b878637825c9d40f29d91f0625e8757281e30b462d841318b215ac1e18ae7272e133c79a8c570bba13943e093d28fd305f4327475797262e645c78b8b067615bc9ca87e889370f0c25e833b08263cf423494a70eae1d4436b87671af6587c24d543b8bbe305aa15c0b128b517e627183c308260cec2608e5312ca2b9ca7285f90f814ce6a0793391a8d506e58187e8a67311b460b51c9a6864ce424b91c88d430244783804108a113d627a957d0d41505e16e865ca81f18446285395971a11b45c54f5f8c264e52340c6811ebd39ee73d8eb299870ad46618f3880134f04004540d88223b92231c0ed04b6118a6d0c4c71b41500eb169104a207440c8eb53fd8d3e04f47ad53fb87de0d729e6c3f529894f1e12d83e6a76715aca8a53a98ade54529ccc4472b8d405e80b900d2d1a4d3a9c5c5dd0bc227b24c1c4d3022626522e4c5cd0b8617242e78982a02f50ac80b8ffea6bf05ec0bc9502a5934fcc2df8508a563132c2294d6d8b7e17042408d6ca52f175cae184411d211e3e3c78284a09313b40cd85069bc33c9c6f08d7a9e6305f479882e29d634124758505b9342265426989aea093416c09e81352091488e84d813d23e9484e1d193a2a3bf0ddcae251dda6824d541b9936aa0ab01d403d9054a38747cc84c81372385466615b82aaa037177c80d518fa6fa1142588cbbb162146268cc918907ee463a8ccc3fb07ea46628d7c6190ba23bc620f841d005119f6778867d20860f8c8ca5129888244a28d4c043036d45f6307861517b9352e2b78d4a9fb73f6c809477382061dca8a1c10323b91dce3b980f0a27f) (ReplayFast.packedGroup 6 0x24e2150c2a107d62a8c2148a9f27562ae2214c429126259fc492442984b65a5406a8d6708da362c2b58ac687d729e45368a6f08da26a2150c3eb04b6573cae086ef27de198423684290542266a330ca9f1992188a214c0d508da001c818807f0ada31f21f5c3eb1276251c49c893d0c2215b445343eb88522a7c59e8b230c220faa214c0d5000e09c403f8d8b0ada2cba150c6110ada19ca136c26d054210a42a58929098a2a92214c903098a2722150c2a10a9631aa150c2a1085227fc48a44298cc2178425c861f152e10a46b546619456131448b42a1920a13144f0426da9ea0a844a18aa304da19842a5892915ba2a2c9c7825b0e021c643d994ff05860b2c32e8ae08cc3250c2f0890313a62754b7d825b0c2236f49bc940108d226aa136c2a1128609b42a58929112a096ca0080cf10f509b645b84690542250c2f0890313a624b44ea86730f86096c27193ef04da4de433089ab819a272c6d394e1139d22de15088b7128729cc2a589c4854317dc15082890366023c4a195cf0dde395c311494383662b9c2a58b2b1356250a573c90513c226ae03f906c85430a844d5854b112a37124d5c92d0ce6527c9f789151d6e219244ac6150c2222545b348b7916e383c496c6150c222d9ca0b8a00916f17842a58d3b0c2a184445b8895a82e2f42150cb4d1a9e184431186fd0dce19cc9f78469135624b4150854b1656250c44a826b04e253cc0f685af04b2033457c8da7056a2d449e5811115cd0a86308890513d62784150889504d6276c0f6825917d30ad45eacf5d279526ae30889ab0a96319c4a149ab935627aa5d1c9f30a962da25b3c60f0c22563445b492d925a2ce25a6cb670a9627ba596c6150c222f5258dc5df0bc22d1a571c5730ad62b8a553cc9f154e2cb2343c7530d0e2d343088cc4954f2a9c5f48b1b174536f62ff8edf0f65190612a86409acf130c06a843699b70b7c2c54b8da0c207c2151cb8d054617dc58c90332b812ee65dc8a8f0ad62a625dcc56d0ae630821f5cbb907d609146de4c1992e613146124a1da81e37124fbc2e325e627746b349dfab9e27a2151cc190bee0a8c14494eb03e2153c5048489032257d48f842a3a03e0a8a4cad0c5284e3fbc1c48ffa916759047f183852609152698383851fc90a8e15185492c1211c4a7585f728da0cac0f88cdb26ea56644ca8c770c223daa2a4d5c10a9e27a223ed04903610a8e151847108fa22ca151d0670856277c2f085ff0f661c1c2a4854f13a6296c4fb82a303de28747798852a0cf15242a789df13a6296c48a86110ada27fc70749df8a92277a7b5c3eb098a0e4c7074b4d969a57a26b3d5c113e52d06ae08b40969b169c21849a99ace16bc4d449af969a130c4d74b4da03617fc3d9875327c257045a64d679ed6359a813c28d15dd39167228594a03f54d45774b1b83de43324efc9eb0a9e2c6a151c2a30a9e15244fb89df14b6274c16781ef2b02359a4efc9df0a9227aa7cec0bd2ddd3e4e692941f036210840d04f638086011c0b448ab89d2432418c95ca90af215c2a288aa9e4f28242a2897c9a3b183c3088d1c9ad7287c262890e937b15e480f42f185e218da48dc91b0a8a26f258ac01d069a35aca9485d50a0a172c2e285bf16293b7e3088687271e582a75cc0d92dd121be0b9886e9ceb2ab469d4e7386de37ca72cd6091a7537be6f78c61098215146474e539a16151452b4e4384aa0aec0bc816d0611389e6f7846d19a6151451e4e1186de0ed2335c5ff0f661bd4ac4866a9bdf32d42a28a32975f18545d74de1839e3b7a335c66b086137662368dd918ee33542b58c669bb356bc4c349a99ace50fc3d99499153d25f64d4818311e524ae495857312f92e365c694469b7b10046ee4d6b8a1a141c699c34d1abd067e2e6819e9a2b3f94888810523e130260c294210a192f3e0c880e1222247c423f85451411067e0cf850695df4f140b78aee971b153c2a18a5089df13bcae14a918682585a505cef1096d27fe2628a268f772e343dd89ff0a8a3024b7c8bce93ff27fcb7c8a0a836b009c01081b48a7b14f42a5856f1451297e52f8d1494831eec5204a3796de28dc520ccff0a8a293a51bc53d0a96290451b8a9110cd1b6636c8ce49a2b29742a28d14992f325c2a28a2694bf14f42a58a5e948317dc29e8a409897063c15e84c9024234ca5c6c7bb18d52dbe62585450a7a2dbc43249f7971a27da699d4312dad34661e98417098e327680e80bd0969326615e906698c313045124c5fa46218fc91f4c5b8576389a62ccb7b049d315e635854b188732645124c3fae0228f21e3d42d078d30f6489854b134d30ee321867a98670d2461983ba986f3e34b7f4c338076113a618d4f528c113ce37894a30cf50cb619684f3193930b611f8d6a8de31bc4519854b196530aeb08940a8de3563c23686f0983b18cc2cb4c0b8c56166a506ca0d0a96302a60dd17b01fe3f8a60cc54f0a92293a5cac227235208aa5c6c54913fd287650e854f0a92297258ace9108a122ce459854911b92a4606985df2b3d2536067959e926f15cc5dc491fa9e637bca9348b981b2463a45bc60f0c223462437c0bb1c851c2e48f84c5151d1c16146931a8dcb18c42cb42a38546044c62a42a397220a8c62646dd9882134c61c42a39f26285214ec2cf2706534c39b84cf05460a72209c2ed0e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e7c1d5930725324a0468a851910cd0a762e585cd0b7e032c0cac17b02f2194a0b3c26d0242122c1518991004a0f4c2fb828900b6076400e837102ce389c14e821300d60dbc2439307261e3f9498e9281255a0c4c0f1819489e7099c49c429d98de0eac91d405b8852122c2ea857706e2143c274946d2c2a4fd49cf83ab0b924e0414e859100b64a64b0e9307261e3f9496393cd25010a762bb8e48824309b42fb9027024229020b3c26d0aee165a090c5f705120a8c13694eb0242164437881672846542c29989390539059e13694eb0bee0a241518167112a0b8c91841678cc20e9491d412184da53ac151866b02ce15ec2ff84c90242133c27945ff854609b433581670af653ac36485ff10ae1bc4196491f840a2e52196c2e3112a2d9c2fb828905460a7432183ab17464bac2f0832c90af53ac2fb8289057e15dc08f93df09e62e540db8219007a011c0af816d090e2d4cb7f45ff8de217dc144826d0cd60afc2bb82272d86437c2ff400180023f722ffd4eb203617fc3d986f513bd059e3788577057e17dc1448857274e53ac1038167112a0b8c14e92bf1fba4be41d58237049a4baa0b3c6e5057e059c39f81b7043209941584167857e059c0b58f6290af081c11396c32a1614d486f96a7074e587442b48ef8bc217745b2446d88da2d0a3e8c58725e50cb61968d3a8f5f04b4505466b84da0a8c335891f0f5e1f42453c2e112291f46a7585f71c4e0a242438bce8f5f0aec3d7466b84da0a8c2fb891f1322229c00e828f00d60384335891504ce0b0c0bc91250bee121c5888c8916a65bfc3e8466b84da247c15188a713220074477808b0cd5247e48f85f7051e1bc4243819123e228242a5892a9273084c158492b81c22344888491fa03e09b248ac2b7004a007409495f691df389c72988a5a0360a8c13685ff0f624e0c2fb828905c62644012836f091607644529407181a133c48d8991003a122c778802502560f4c25b48a58d9615144ee466ba8da0cac5ed88a5048a19ac4778dd9197523be4d78b40914b17dc144946d091615dc0d581d5045640a49cf83ab253258744fb466b97b6575433588a51bb2247c5d5466ba03619acae08b36914f2644012801d091615dc15d8255011608ac10282db02523a9a42bd31d258e4c047f2823704991ed60c584b28f5f2644830802507a6107c26646cb95f62c2a343c5bb0b91198690885352d860ac214ec89511dd09b6330826d05460a7433dc93114810a76151826d053a19842eb86170bee19ec3d785752d120d1c36581db0b9a16fc2768c6f08d20a3c0c89621114e21ecb1184450762349407b8f8d10ae218c7938ecf0f6919ee151826d053a198452085d70c2e5a241a385cd0b7e13b463782df21b61944b10891502e2588c31a8cde8cc309b43308def1286389c43d842b135619ea330c94304da57540478e2704da21ec2ff87b30cc217dc6b28289127215144958d3b0d0e184476e8d8507be327a20fc41f09b6271e09584b68cf72cb433d8d3a938b3ed428c8947a09e412c82e91aa928719844a3842b053a185c49484c9097209b443d8e27128626ae2a28939ab8224e24a1ca591285251e14e86610aea17544a38ed71e7204b42664947abaa09b443d8e27128e151472c89a98c2a18445004947abaa21ec5968943925634ea49cc9e3138a27bc4f286110ada354a43dc5dd16350a76151829d0f5e24c443d826d1ca524c62ba892d89965a241a38b150b963ae46af492b95c62a8c2b68c9e90f709b4713887a9237555c673487b84da37bcb2b47af84da2902330c26d146d0a7633082a30f5e1b2c234829d04da2af443d47af853a09b452f429d8cc209b4151829d08d22904365d689068e1ebc276873918dd0a7636582a30cc20d1c637968909da09b4afe891509720a7248ac575114f2c540d846cb84da315cafe829c8cc3198413686cb2baa21ee48d8aad2bfa58ec6de8a631a391b2e13695fd2baa0a76a1f829d0a8a1b2c6de8a2b0ae62752365c90d0ad6245a33dcae3154d19861368e2688531714139939f279d0a764958ae31b7a327a136d4eb054610a4b3e829d04da10ac5ed84cb10f630fc23a888d11e22a5c47a429d84da10ac15184292cfa53d45ed84cb1a9e198433d86cb0bc217fc3d987070f620a7414d8ce903de21ea330c6cb0bc217fc3d986f50cc22f1c54b8914885353ac453826d085610a425c954f0d92107430c95c104b65874557892916fa353445249298aea17549f448a78de2229a20ecb2909822cda090c121083a2f0248ad5c129e62bf2453c26d0856229c17188950cf617dc0d982890c861f442bd8c5e914f09b42148c4b0d910c161468304885310a4136842b114e1624798865c914f10a4136842b17b624a4b0488a52c3a2abc124862327361bbcae788a688530a8ca75891528da15d41a5961504da10ac0d890491c8a15ec6258bdb125a10a45b1492dac121f0c9c18c2b2c3610a45a14929922a09b4215946d20360cac5ed89a91ce92456a7a86f11a9d22de4a084c51651229e5be8b6285ab0ffc16a48959612229c2a58a0d112a0b144f948a793ba152c5844895940a152c5e9487b93a2152c5694661938e152c5424429ab9e1bbcb0486228543501455a856d197d09b6151826d2cfa53aca36961506563c1c50b95d505410fae1f58b23098a24ea1f5c4c30982) (ReplayFast.packedGroup 6 0x18043d98905271e2782453c8592b82000449a80cf1c7d216621295c110b1229630087bd0e1a1ee436782492a5607ac0828e3e90b3000421588a513d218043de870d0f721b3c3d986f51c7e53cc533824910b254aa452c0010c021ecc37a94f308562baa42cc10503d51096ae08859084a00042fb828f032247d40c1894090b357045834425914a57042fb8867083a21642b58425164521662fb95c1114a0004433841d10b1229600095c113d2228c452856b1655229669e8b5a9147138c2b4946a912b036c06c8d5e90cf0afc2658b8d034a26441a3848b035e22e242cc61123b1215e2f095a50bf5213e1bc8fe89087044c61a47e98ada15ac53547cf82e654240b686b08f93185c73047bb974a2a1a3cec9a72b423002236c09f08d91c3e2ef901888c3179423046f1813e3a22002c0a700090c7618e91288cf70094b23466b82263172334c07720a919860aa844501c1190ea7b85ff8c52189c01c803b049d172602a87ce8987130ca67453d8c223542299c5692df513ce3078e5a866b02a419a446d806a29c2214c2bb1e25106e017879c881718446cb439b82120e6a1b2c0ad1b210cb625e8f4c85a354244b242b180920d52151c0012a290a7607d91a484ff3184519426d804e0c8c9c0423182f205b418341938bc2279208ec46d166d016e2ef85e1168901368bc81031fb9000600082a300b619ec000826d009a016c2bb82a30326264400e83472a5201ac708404d84da17dc81382a30002016c136820706e217dc144811d03b629044c89689068e069400e85bf0f4201ac026822d8b22085e3f48650809b064494c8a09009904762fb82890002016c2eb826d0aee085c118827f048a0874b7583d51bc2255408e93a70546016c1a3826d0aee54a40008f2f08d2229403e411d823a08b213fc231054617dc14482170f42000471c805b04da081c1b8829d14820d1c0d78191141201ac026d1e320be3e8c8ed91e9006a0132118c21705460004136823109e62644520423184da0adc15180012bfa016c2bb95c90b1607ec372819313220d1c58a841b231e112c06684692b3d08b644a87ba842f0a8c02d8193034b0d1c637419380022902058c2e70e1d013611996ba800309b40008d7d00b615dc151967b29d6143c2eb85f70512013415f84cb034a064c44a82e31daa02c20c9c05b04da15dc331804c81632ddc05841678c362162026c26d000235f42fb828900b615dc151967b29d6143c1b8804d112a0b8c9788167016208745da821328465bac84692a924ee0f5403a80a500a608e497783ed20c502c69788577040e1f2c95f8121123e02c493b819304660b420b3c26d000235f4a758167009b000402d826d0aee0a8cb3d804d045a508c49c85cf04ca14cc0db8217186508b613682b70c36000402d85d70aee0a8c0d28231011608b40fd937d00d6085c1dd83b9068257cc5ac4231854609b415b81a500b615dcb7580011afa59eca75801d069203dc10b83bb007606442fb8289046228242a5923b115a23c2118c4dd23e644dc86b91f101fa5bfa10bc26d29d60a8c15b804d2036186c02d85d716ee15dcb75857b2cf611a403e94a32dfe253461e41a584da15dc0008594809b09b42bb859b000309b4a75805b0bee013400082bf0996069430c83d5051a027457782e2834b15dca0c4001809a0a8c02d826d0aee59ec00082bb04aa247c00f808b18b5000602682a300b609b42bb967b29d6143c10385f70512225417180010b224be40d292770a6a0e9cadd92311fba4bbc5da821303c60fe484692a9013e228a0d2d6c303aa4aa4013819307a64bbc1fc827e8003013413694eb05c6016c2bb82a32cf622542fb828918ae143c1038371257e06943d0908d0146000431a8c1d042e15ec954832d046211a415881b70326066c93b82d183c21f22158c349008e114a000c7a1257e15dc10395c90e7e5b0c01e929900010696026826d29d6059e171805b0aee0a8cb3d88950bee0a249184001800249da026c05b04da186c80f885904da0adc15194eb00b615dc2fb828905a2164433096eb034a0d941d296a7074e56ec6d48533056224e410a81fb1ece01349be8029089e04a4a848191112e059a026c04d2a1228240c888972dfe47ca168c2b70aee59eca7595c92d8607ec20594d1036e00f40238ab725320b42205c5772b925b0ca75822f21be33dc480808b0f56368400e82d19b5228240c880f7186e47ca0b3d6ff23864c44421884f108d047629e8c970ad6296c2a28d1280b70a8c13681671322009408e805b0bee121c739429d85c61514365927703c24afa0b3ca37023b17dc136805b1afa0a24151850f29d604744c8848b2c2a007401283d302ce075427982e300d62c442438fe5261e4a0498a92f3015630b20b3cd6304d90476378826d02ce091408e857b29d6016c6be829d112a190c5d1866914190a76136805b1afa53ac2fb866b02ce068c151811d1cc60f5408f857b05120a741618c3a853b0afc099820706e217dcb4c82af0b9208541b295f30056121c98793150816425a0d2d6c303aa0694158416784da016c6b14121ad860b4208ec05b12f609b202dc26d0bee409c151866b04da04844c8802507a617dc144805b02ce389c15185f7051210a413682bf2822164424581d9132217542bb858b023a229c102822b0f26057414e93cf27ea)) (q (ReplayFast.packedGroup 6 0x147a3bac4f10ee9229e26388a690cf131c43346438c2e193a2e3cd6d0c0900ee03585ff288200f400f95250076189c2e3803f08a236b441d861b0406393c72f861900420f5c7338d7707be190c6fc813b12fe07bc4a748ef8c262c0216ac24305a921c609989848183131c0608da68b4720ec2b888d088175104a38815e8327063caca405b93a6000420585f700b6095416f830480b70fac000840b00b6312c000842b29ea27640c98afc80b70fac000840b00b610ac5e386b5217511de23b85a28817274c4388161128a310c51388ef03da5a0c2bd8589081626a49c593a91455289e1f58a4f128b21c412a8edb0f560584b61894491df0b746e0959490e321c41f594f51a7a5c3c4e8487187d6274c47783eb18d621c42f08b2b14e62be42b9963690e30fac5428d9f10e123be16e8c6b0cba53d476b812d11de5894a8a49d3a03e274a4ecd4f51a79274e00083eb144e274c4ec953b13a1274e1f58a2713a65c3c56d49d387d6274c513ca272a0a1ecc37a95cf16b5289e46a8b6890870cec199884293b32764b878a5c93a754143d986f513a634f2182c2bd0609274eae78a26939327244e94b4d92aa1caa5a0c0211e5d29b66a28a6d17ad2cf615e8a70965b131c09788a69647183c3088ce096371044b4248958b962254b744b1587aa5142419cd47282a20ca570c5d51b9e141a419d4f30f7510c62e08a1288530d2c1a18f0887d70fac21288332ce610a21f5c3eb106610943209615086120ce1f5842515c20af42fb883295fb2964b1f951495c3585457e86c907d610ac52c80012c122b8257ec3eb0992109430c89289067132c0d28b8c8863162cb4143eb90660004b0a84312c0e2bf41f58b23167a18449d94afdac2a20cc21896070002217a4a2c5f715f910c62188833023b1ef408e45a381aa168a218c8330f7a0facb0a80012c2610c22d1cf2329f217ea218c4310f6617ec2d185dd1ace2512218c6f50ea656242184b0b85be2bee26d86529067069441984250bee2bec76d816104aa3814b618afd851a436257dc001122627a451285e10bfa1ecc9c78a52916f110c540483380025854b048a850b3a17742f088b710652a162fe87b30dea573c13588b70b525452535ccab1a31281630a8a04906720cc5ae4a278ade15c453549c98ade15c44e44871974215cc54247bb8f762e9443849d393a615cc5134aeb80d63d9a573c1e324e52b065608ad893af2464516807f13ad083610695b12c052b8eade96ae95c321eca8a41938bbe064a56ecadd169617a45b64add8bd617b466e4ac190f211d45604abda3ae455407f8fc09573587452a4ab786b6325255accd508ea23d2557c2f920752a9e65c833b192504ae0959118954b0f4c64e4aa389f638342708d1a953f4d147bd4a9781ee2c44b4f4a8b82ee194a543cd7f21aa3e8407d913494ff03ec0034a7981fe42d2533d06521c91e463c89496939f13045d5496f8ade188a1bdcb7d06f5254653389ac8eeb56f4b5647578c1e184c67e468183fe2f5233ec7750d0203ec33e45b18b6203ec7d9451d92a2273c7bf44f792d61d5c4b740e789c2147407384f694e318648f2437b979a301c1628b62866f29c470a8337267e0dec99a4a71a3ba477c99d837d26650cde1c38375269d0cc65388cc106620cdc64d4a7186660cdc638404d809a4bca536c57119f5299e0c18c0494c7184c30a8bc294bf13746fb93189237246c6854a4188ea31da51bd3a30e69286689f9178942f1864b3a429da2560a748084947928e09e4723483f907e0b3c4284a0d892e401a4ffd20d06fe480a4a8c951020a430a4d7c9ff135e0e641c683931fe525369a9943d28a62532505d3fd212128060e3884c8eeb1dd450c911693ff26bc4ff838f070e40324ffcff9072a4cfa4d7c9af13fe0e241c5901093ff40241c8936a93ef132c1a749cfad0e3e42285c57509da142a495c92b263524d649a89ce9397272c7e24943a06657d44a149f3892e332a4f0d281020645624efcdbf0232027c84a49d593aa145c28c930a93ab49ec28a928692f725ec7e485151fa1273e983944f1fc9272e93d837f24fd26be9a0933b072e3fd24d5c2f703fe422a4d3d21b1f7a077c9154995932a077ca014995a20203ec8b0497b8a2e400211fd2f522fe09e494142398472090411f92b28dbb1b7462a418d814e06324bcc995202d2536a1e943292574aac7f448b3916624aa48ece77123a46c47f1494391ee11cc66b4935926a3f8c1bd8fe0926b0e0ca26492b9fd24c5c1bf9308923f28b41e18a4a923b4bec1b98fde91734c2c9438519263d1b3636681ea915b22b425e84c5134122b64bc84bf190504fe310952b049204fa453c41710ce0c6c25a48a5a9e62bd2451ccb709823242442c5ab086915667028fc485373abc2ac829a910726445c648718ad629fa435c4c11545219e20b9644884b1ef444684250f7a11d45a1485988562eaa42ac56d0ad621c23dec00111a9109621295c116bd109600086112b82109444288550c021ecc3de86e10e1a2164435856d049254ac8ec8867107a04fe09f821090cf5704212800110b218043d986f5085653cc44148598002570421286010f66216441e938f110d2166ae084250c2217dc00088a3111e219c20e91d90ad6221a212c001114e57042128859115a18043d986f5114a557c48e48ad8002) (q (ReplayFast.packedGroup 6 0xb547e282d9010a41ec16a8fc5013e013c03a808124fe234c8ed817102de05b4941927722b21bc41b883a5075649ec5b3927908be0c3c1ae94a9295a090c11a928712171644936486bad4e49ea378c081079b103493f41fd841249a40fe921485ab020493f8b7918d64a0446991db01fa3222042d4410109020604094410102021646991db010a1e1487d408591a6476c7e280fb191102060429279079a1bc47e289e11a4641ec46991db02e24a0c37883cd22b2021493c8fc513c203ec87d844702de49dc0408051014a01d47408e83250a0b54070815302aa2dda378c085041649e216ad28713aa0b52330d503090d101e1ee81f6879b234c0b691da8103021493c820b1f8a0204129c3972509020690a8253026641ec042927904163f14016926d014a012c1e68671297e1bc40409269040e5512180c0bb2731094e942808524f2082c7e2926d20f6029446991db1faa0c041cb83cd121619dc33c94850d5605c494183f1080e01fc0c882e504a50c061b8926d010a49e483d80750802234c8ed8fc51faa00b4180817107422d9c0b789df046a49da180cfc511a6476c16cc16d13c107de0528c4a810b02141b8838b00e63f12042d07b19220b6446991db18fa0f8c05281f7040e541c04241f791a6476c63e83e3014a101c3a486ab297e209446991db04ae0c04740816f24ee3f1402780751d0605ac0b691b703ee278409d824321f64a1c3308b7685b332447e2926d20f62a441f1867f05b2081c104886b24292a469368a911f893246035803d242932260b6915898fb0fc462fc1712505234e4698fc518be456407c8c6ba8e243ea354c3e30d51317e0b988d31f8a317c87d81072502303e31e9279236e43ec09a817b00e60dc41d883a924fe2d9c0578c0f18c3510483d4c5f91a63176a388fc491a7015c0c0810521f654244694c4baa0e020a607c3e32a0e20925f3c45b00092f6638f91b6971b46dca14927c8aa7143c00085529523536c1e64747826e46da1e6ce311e9d000e027874b0e8e536c1e6800300c5273e0b991b6921f0e1494248a387324a12435d3db24d11b260b99158883b41240ea427f883a1b244e7827f040e575421588a3185e243a364c6c92baa10741038c4a883b21ac25c86c90c3257541ab95d90f7a10724e7ca9117cd243e4e78b9e90bb243c067885c88d711ac9e4496b881e12d4b0043c7878e0272162c425181e2dc41628bd8910b132c4968b8c84df09bcaa086fb09f61b6c44248b18ae619ca106c2c904191c9e393896b019e22c251bca37135d31664a480d5167d2df65be89a698af172c2e680ca8e6303b43984a6786e20db2398c37106da46440b695090e62480c89181051ffd16c62d88a66959b007c56649ff98ae27fa358d3710d61315e62b838506fa3ea262bd201072e3e9a621c6bd28ce02e408b8c3f891a137224cc4892d12121a029c021004e186c30b800d00de075424c8053294202742c0942d05c6081403d853b05ca3f4c18b941f040e05f40b7860d299a0fdca4447379d3e30e2381c5e705021c0c39b478f84b6071c3c795ce987b507c61dc4e90be2508cae54c379e2e348c70f4c3581da30e2619c56d2ca913562b681ef09aa53ea617c24905af3eac16b94f2985b250cb448b10835b06bc0d68028985702d407749ff93fe3eba612d5f3056530460538068907f20fc41e4c079fda301c0f281e324dd301e7eb81e11f8d30069e784eb07a52f8e02a807b07ea52b24bec97d18052f5e02580452a452f4e2658c5925612f460d9923c979f3f9c24b8f94978733d45ab81c714952ed61b4894c83fb10ac0fe4b6d96da0ddc1c88fa689870cec261484190820d9a538c0431c6e1e846fd8a7083930f8c9d681c88c770fb41ed863a8f470dcc3d14ba5a8fa1ca422f83fb20f252524d1c9a301ed2df65be8ba5175f3eec22d8f82974b48640ef9140974705bc0b89502974304249c68103216d2e567be8c11172a3b8c0838f80972b30447b48f6c96ff11bc5194b7da44e116c8a249f593ba27d257ec0f7018e00740128afc841b09241064b6da3ee0e147d24b69ad861caa500c5912dcd210e500883c8cd7044c335884318490a76848829d16d203f40848f8703c23e125b4c9951f9607847ec429d853a03f40848f90950f4a2c7f581e3265d245e4f480ed1479113ea6e844e9223095c6ee490d950e1474848869f03ca078407c8f84920f43747d480fb2275240e48b89071222240c4868e9512092d9e93d83fb25052d962a39354962b172c69a937c960b15d42ea8b050c322c52196c4e506592d669bd863509692d463078613199d2cbe11e93a30a092256699889493770f0c92c4919923215044dd4a738ae229ca595c11317c528163078a0490b7216c19d885c960332ac7654afd86a6113a57cc4e10f511e063078bae8b4b10442f48ee4884f109c2d285a70f0213ea435c86b1565253e27890e10676253a539c60f14e52a462608bee950b2a44b2749d38dea1c1c4e94a738ce63cacad34a5d85be1942515c0bd2b8d289e2de953e93b3009caa6447b88f623024e9d4fb1c165a4a02dc1b300b526a66f48b7f0ef1167e00089a90b3e15a446a8b2e935300046904435867610d24c2c1131849217e03f8f0e8a9717842a5885e92ff016c212494f866630ba4a2c07f20ed1e36069878c908713c4421451f8a82) (ReplayFast.packedGroup 6 0x18f4037d27f000a43ec01980811f8a29ec93c82531ea601bc33c83dd0d5649f429a927b014a1b5229ac3a10cad094e93f82531f8912ae00290fb0102598434d816b297e384c8ed446d800a43ec09d80b70cde04e408b439b800a43ec8db813b1f8a027c05b808124f229ec1cd927f250207447818f530cde106e09c8117091a0f521cac00521f658a434d94bf1c260f7c06f414982922de47e24149872a49ec00290fb083619bc33a87290d1a0524099813d20f60f2e1f9808a829302040e29279250a0f2c943859124da0d440a4441b814e001487d802f24f602044878062872b001487d8081236e02dc09a8b791f8a00bc05383950d7e1af4a6d946700c6045cb6a8f02872b2de47e280a7000a43ec8db81350102062218dc31b007e0eb4a49438d800a43ec05b9159071a3f14053841b07361ab43c29278871b00148ac90fb016e02049cf92790f8e1a44a3e96e306bb362493d4351815a3752187c45f0d910b660c2913c858f0f741a8804520f509f600290fb010205c40bb91db236e04d40c441bf8dd606fc31d41fd871a4a120adc031002505260ba927681e34e7c7e240e59af23f1206fd39f24f102ceabb9284810b12ac1ea406f9ea6027c5114005800a02142ae80f124f201bc0408e811d0602cc8ed815502a6037ca38860b25023a0c740895525322ae206fc9551e4a300494c80de81674a1400280e520f6157409980f124f209f41b88081029249ec18780b325023c947e28f530ec219bc10387291bea4a1c2c881fd24d9052609983a5074e4a041f28fc481cb0b1c2ae40df90b62192042c06f010a02ec07280df008e4852072c0f124f251c47e2803124fa09f41b880810266039483d8f53013e0f7c51140e5810a0394940817b250649f4002827d074a49ec1fa928528e23f14078927901021f840a8814923b646dc25980a7092e2efc43089d50b224a62072c15b20f601bc04280e502b641ec163c0411bf61f847408e830fc5039605d80e482b701bc042947101e23f1493c927d010211b40999215008e4ec2042d15924fa02140599280810b03c493c800504fa0dc40408f25074a3f1493d83f5058e0214b54902f20f61cbc94c8f672782056c5aa42c7800a09f41d2927b07ea3c947e2928500a201ec078927906e2117c94182d9026604dc08ac03100a2020405396d32aee19bc09c871102fa49dc1638177022a46da16cc00504fa0e9493d83f501e249e47928fc500624a1403d8371048e19bc39496cb13aa05f493b817123b60d9448540b388d201bc05942479f8a02040338f5325323d9c5aa907a81e3001413e806f075603c20adc14905b103c694080b38c162c42002c00502b6317a002d47100090126394947d06ba005c0784005a3b602cc93c8049000a2404123907a800b3f1493f91db02b64a0c0599279000a4a0413e8371010204cc29a907b029246dcb63839522b22f9c621927b29d61f1229ac0af01023d4c3388675297e1a3470489fb17190e560ad830182f64a0a0adc06f02b6456405d80b32b8e49e20adc00502b64a02123c06f010253f43a3884880071dbc05780810e961d3400194db0d1a3d4c034818d20f6091c90a8b5524d9056e22c808111b504de0b891da81670cac002827d28e20eea004cfc50102536c29a4005a4fe002462e855d0102001493c806f1d0604cc53d907b02b605240ae8395090d00168ed80b3000a0c048ac400584fa0e8493d83af1f8a02bc1b8806f0102001422f848725063bb43fb84dd091a04cc03794732db228ac8db40b384fa0e8493d83af1f8a01248ed80af06e201bc06f94fd016602ec8db9159000a117c24392831dda1374246886928e6045c09b88af99ee41ea434cfc501021fde33a85359ea601a483d92992a323d9a004d27f04fa0dc403780810a6a49e402483af07423f1493d87f702e2037c9d892830166456422f800929291fde93f8fc5015602040998151028a41ec8db8f530cde19c409c94bf1c1249f49cc80b30f0b5b5408b453598ba01bc07080810266054429a455d80de038229aca7b20f50e566da87cc84fb09f40378479250109f6242806f810214d493f827d2502157445a8387072a49e47e2804900dd18261f88a068abb09f429a80810aba0d1c3c283a30c1223c42cf88f68c13182470b4785a50a09f4940808124f61e14305800111c51e1622b845b250605ec8ac455da4fe020493c8de507664f5c93e83db118109f622392790a6a49fc21180810aba0dc43fb927b061e09f4a388fc5006221a4375427d888e49e41f1907b0f0a010448091db026609f40358fc484fb02bc040827d0dd51fde240844724f24a143fb83db2b7649f23fbc0810002231a2aec44724f214d493f842301021fdc93d855d0cae3f1493e838b00621bac1ed831110d11fde2239279088a14d493f83730fed21a69c386708fef020474188af09120f8c83d804112020d5c0464535881a14d43fb927d24f20204434907b07be2302434c53511a63794434804112021f2404648e191c22362469c53524f21fdc2409285242a49f40408e810002231c47f83df078641ec53888ec8fef0f4c29a9215008e30043fb486981021374b7f92828a6b5a9c20683ad088e4a1400080810c1614d42c8929910d114d6942860b0a6a2754378c0011a110b66b6d91b685ab0e0c22d80859b723d4a040c8d323b6)))) (q (q (ReplayFast.packedGroup 6 0x228c7e280df007e4a040fe800b807e4a04941800521f6002c7e2802f014e004c33a868d04f9002e0079287023649dc191800b067e08d411d926d03ea4852005c03f2502000c93e800521f60144005805522b249ec1a8927f1af249e421683db06290d4602a927b2502001487d96a7074e0d9c93c873b085a203a191c0af015a0c8a19fd283001e4a1c08d9277000a43ec19f813502910cfe001927d00f61c4435d808106a25b1c191d26d0b2249fa007c11b24ee00fc940800324fa01ec00290fb0486003c93c832320f600cc050801706ca03c4027833e86cb0c8c83d8017001e49e401f92812d4e49ec1aec38125090c8e01f832306e203941e64323823649dc121803f2502000c93e807b000a43ec1918fc5009e00bc053833fa86a004a191c00f24f2046c93b82431af249ec02a8323273e49fa191c00324fa01ec04080af28b2070e0998cf6801f046c93b8243007e4a04001927d00f6001487d8081065610b409c8fc5001e0144005805522b249ec180907b03860c541ed87ab24fe4ac41d3880e862b000c93e8311000a43ec01b8081067a1c9434b80d7026a273a180c3df113d003e001927d00f600fc940811b24ee090c09c8fc5000a43ec00781c320f602841ef970d2a85070e1b88e04801f00fc940811b24ee003c05080ad20f649b4a8c9214801f000c93e807b048604e47e28311000a43ec2168037010252b4aa18d2b0d2a1c8ca5d86bb067a0f7c83d80390f5651ec099820706a21f1c93680151c4a003c9344139809e0e3c053943502b5046e0be9282822b02dc8db40e581ca4a0201fd283007e045408d8139002e070c4e542cd8ec60d94374413986464a0a08dc081000a43ec941811b1f8a00bc05380630cde04e4a3e800324fa00fc93d83f500aa01ec1809159016a03bc388817702fa46dc93b82cd0629046e08d81152841005e00290fb027a005a08dc11b06470454206411b800649f401f927b0626045493c811b0e9249fc05785308387381483d411b800a43ec01b800324fa0f3434587ef07b60f2419f848d09e2044c26e4115822a0dc4001927d007e49ec1fa805500f6001487d808107560ebc93f8fc5015e00bc03180090cde1ab4a3e817d24ee0d946c6817702f646dc8ac80b7026a0c54b69871701dd04561b8800324fa00fc93d83f500f6001487d927902360ec47e2928502ee05ec8db9159026a045208dc03f24f249ec08d814982ee46da08dd27f015e001487d8081023604d4057879f0e99046e001927d07b61e8a01fc181000649f40408d2324f2125493f80af007e0dc41d48fc50dd6021633c86ab0a6100fe1b68ee9007d0166af284dc807f0d9c1918021000a125469184832dd2022c0bb907b0efa005a001c00521f600fc04291db000641ec09e801703a2000c83d808523b6001487d813d002e052401f400380b23f14a3d87ab0006021400281771ade03ce26483d480b3020408d927f2a6249e437586750d1a000c04291db015e09f2001c08523b6046c93f80af2a6249e4040928300b2062409987ab1f8a0e2c0014059aa6249e401f80810d7e536c3758fc501e6016493d40f38d76070c040953124f21afca6d86eb1f8a52a4941808523b600fc00280f3061e2e94186cc0f22b1070ea98927906e20dcc32b927a823702148ed803f03a20522042c03f023610341b8849524f654c493c800521f602040b8816b02da4a0c5b391b722b2117c05b80852929046ea989279010249fc0e18fc5009e02ac375866f02720c341ae927b06424a140b6915902e205ac0b79283236e28d493b83f121f20b3408d435d99120c34040953124f2070c7e286eb0cde51f418dd49518bd0c3600290fb016a32220e1cc61000a00fca9890fb02d646dc09d801716f20e6a04fd49508be02163518733127d00fe1f9953124f2001487d8085236e02dc01f907b2502020404581330f8e106c3484085807e41ec04281330795021604f84ad007e41ec0429281178205ac3d58cf723b63f141f29278813f02149419281000a43ec04083d127ae0f6493c927b061a10b41ba83e8807f00fc8ed809f2506070c04291b6838700fc8ed809f2506001487d813d002e4a040bd838c807f0ef40e1803f18bd070e0e18321273a070c6bc92792502001487d927f002e0f8c09d91b702da456418d903f25050c6e22c84aa838701cc940800506e2070c18d9279191249ec00290fb18be07de79f93c31e6d070e93d808124fe02940b6915902e24a0c1f78ba50d39027e1de803f000a43ec9408081014204f400b818906361afc93c94a91e6e0d7201fcfc5013e4a0493e800521f63f140178081007e182493f406f800a43ec0b6817317b2476a01fc00521f63f140178081081a0dc4031866f0e5254c494092791e6e56ec93d4017a4fe029400290fb006602040379281007e49e41c3842d104a1aa433f80170f5900fe037928124fe001487d8033007e49f41ee83ed03ee03961c99284807f102418c806f250249fc00290fb00660204072928307e2281c7e293d7007e0e8ca4040e588120d8418c80e501023d4c9eb81c3091a11b48db440980de001487d803324fe49ec1f792810102281c1058fc484a70fbc29a406f80de49fc052800521f600cc129927b0752195c93e83dd07da020c204868284a749fc00290fb00660fbc12992790a6b0f8c1b981f684a7) (q (ReplayFast.packedGroup 6 0xa01cccb500720c2416188cf166e17acb31825b05021c0437a8eb329e63adc0668bab130e0b749b28cbb2c221c0a01cca33166e598c71c88cf274e32a40b680ed22c6455c0f28f84805300e46598571005232ec307827f2ba100e6037820700c628cc59b80391969018e2f8961500c630f2037ccb90f7a2cda014ccb7005232e4000806f04ba0b5c7808245196615d4a758cb509ca5024619406f805232e40008cb70c2201bc5f78bab05ba197465a84e5166e32e40378bef05ba197465a85dd1466573cb31878f26621be465486d308ba1482014c0292c7901be65b806f040e21644c3856d0c2209fc5198249119e08a417740818002126a037cc2f146500a601494eb196900a60378cb30aea17bcab18c690a1e233c65b8ca900522acc4c8848b03ae107c59b8195195e598c07688ba80df143c4678ca90bde28cc59b819503b61504b3196808093450c7cf4029995228cc02485d90be232d40148b36809328cc6548207119e018c65a85e90091018e9f985752c2a51b4274834b074211f429b4049966e03b43c74039995217b4014c78f01da233a00bc3ef0391004e917926703ca3f0a007cd090fae0022005d6b11171002660692f6800b05dc62b8028800700248ed8017001e49e40058039073e49fc001927d07ba41ec67b8e83063201140408c911f8a0dc400290fb005e02ac0318671288604cca3291b7016e035c2118012802f02046488fc500720dc400290fb005e002c0079279073e49fc05580630cf21aac00196b924f9003e01c8371000a43ec6488fc5005e00248ed80811d023a0c90a80170ce23d4c033824720f64a64021800e802f001487d8017250210b40408c911f8a000c93e8311007200bc1b892150012476c3459443067a0f7c83d87a10266051c08a87c6802f00e41b88c911f8a002c001927d01020e941d0927f002e49e201cc3cd000649f401c927919223f1404081be80735154005c00923b605b40054013ade60d52005d27b0012476c8ac800b08be317a005c00b000649f493d80390d361fbc7c480132506125c8db800902d6476a01fc2a9040900e68ac800521f60204b3040178dd602ac0424013801204da005c00521f6456405a800324fa49ec1fa800923b60204005927f002649e41ef907b002e3c0c04f8c5e802f001487d80b5000649f41fa808100721eac9dc813325020dd422d87c700921a42009d159001649fc93d801320f6005c7e2863d2502116c00290fb000649f404096610d461ccc1ae96a8802f000c93e8081038a0b549404013a2b2002c93f800324fa49ec1fa800923b6001487d80811d023a0c009926d273e3f1401780a9002e071494040178706116c03180490cdd004e67b8045001f08843c9400b800649f400491db07ba0f6c83d9279008a33dca328133236e001487d80b50012476c001927d00161a6ca338117092e317a005c00521f602d493d800923b6020418d40098102003c93f8017015e41ec005927919ee04cc0c486bf007e003c93f801720f6002c93c801319ee011404682bf0012000c93e8e8306320b1c1a984cb1c01004e00592790012004ca2a803f8012003c00b907b24f600fc70289ca807f000c93e831329b652a4007927f015e001487d808127f6025474c8fc48027003c93f80af000649f43a593b680170024007801720f649fc001927d010206fc2ac40098016003c93f80af000649f41fb800521f602041b8800924f6004c93c803706220f6c0df84051f8a1d2c1d4872321724a02009c00924f60dc4007801720f6001487d83a107464a047e281c3002500261b8800f002e41ec005927f000649f40408313007e49e4004928108ae4fec397868d03865b1a01fc00324fa0c4c005800f24fe02bc1fb808107b606fc2028fc50e960254a5493fa80130dc4007801720f649fc0578081075e002435f81c30311003e001927d000a43ec040800f24f200dc01f806f081a0dc41d883a51f8a49ec053806329b62f8a037d281001e49e4001927d000a43ec005806f236e02cc03d83f7007e04e47e2817301bd02ce001927d00f6003c93c800b07ee00fc09c8fc5000a43ec216831101020dc41d383e924f501be05b8135092e1c84a3f8f32807f002c059803f1f8a01bc04a90cf24f50256005800508ae0c3c22f830d250101be1d383b124f6115c940403f812a001487d800f24f200dc001927d00160fdc040803f081a0dc4031866f00de039493d406f86e2001487d83a525023cfc037915881cb2efc5d2915901e249b42c889d5250901be001927d02e65acc03740b381664564078926d0b224a1c12180e481e308d4072c17924ed02ce001927d001e49e400290fb001658a401f8fc5072a41ec702800521f602d4001927d07ee02041b883a7013e49ea01fd3c10cea02540079279010202ca007c00f273e3f14942838510d5003e00780f1000a43ec040802f014e2562009c02f06c5003e00290fb026604f4457400b800649f400583f507da49ec93f800f2d4e49e2007d283007e000c93e800b07ea49ec0079281000a43ec0728fc5005e004c338868b085a0c4419e83bf0e3e0522072d283007e000c93e800b07ea49ec1f6927f074e515493c817b01bf001487d9281085a000c93e808122b202d4702830120f5003e940837128aa07f493c400b807e002c00780e524fd003e01f92810016) (ReplayFast.packedGroup 6 0xf5c1b5840913ee2532204c92900e60d5c4a6834f1b5609f21ebc2bd0c1618643138053064a10141eb807305a20be42c0950d11c1101603985b487f303b41ad847314ce4634a84911e87eb534470143f394e629a21f6c2bb2a5d0fa61e9901c87bb510401e8c5a87a32c041b343cb82de40ea08ecab50c22167c08e83cb00021ad478f95f5068e11a41f585f70ace15b4b3d8ac12d1206bc27583cd80d63cba1e5c27f08d200041e58da71bca033419595f5156a0d1c4d886b487970f2c23a8ccb097a29021e5c8e7097a23021e4d4fb00b90e6e1cd8ba101fa3e0a1dfd17501f63f621cdd0e71ede077c8714049809244ca1cac05f14890cce594839b16b60e541998b18873722342e38b1927e627a42e085bf0be22d0c68293e716ba11cc9d18b6486670ccc2b783bf16be323466395b30736059c4a043bf84fe00a41df8469084d0efe79e8b630c1e0ebe31187a907471bbc3b2439da9e601721cdc0cf11190e56446859f16c227a432f8b5d0a820e544a080cf04e21be43628b290ade37a21cacb5f284a1e0c37794f302ce0172079c61b01e60d5a1c9c0010bf90e3627095cf0a823af21c3c4f1036649421c1c54110c5046e2b6811a838313a40e0437b81a621721b2c9b506c90b565b682d486eb408c75943658ae2252a1b1c4c108690cf625e833c86bb031407b415b871e056a1a8c87b15b90cfe12a89aa867b15ac9fb425388f6324a01ac03504a50c9630c80531b9900261218579064a002419cd46d2c2a387c18c8c3a864b01742e38bf504fe17642f785f106f60cf419c8325160d0ce6a7986f30dfe39745298a570672289219ecb5d191e342c68383398ad6420a192cb5f16c615f4ab8400984860a1c00441c589ca1692004c48b03b215e400184250626182c77686070b8616fc89e8505064a0714004837b23320cbe1098b48838b0b8c2c581c48013000c97b800916ba29446858c0303c21f9a192c3a1165d0c4eab98b608487090c24582bb0af20a144c88313064a46b41868e00864b090c66d968286275a0c2458aef0af24f3c14685c52b36336c186c01d04aa0aecaca8915161a2282142c40d1af9090e6be8aef0af251b414696a71c3d08de13f8477005107ae7c38f9103c23e0ca118f8483d315ac74541c18be222ac284413b8aea24b40f840a389c615b412e81ef29e6350c64686f90de600dc16986d729a63b9c7d585630aca214c051813b07be090c1fc94b4816b17549da405d80ba27f40f481c1179607ac5e380b52cfa00a205ac1e913fa07045e581eb178e51b419594eb179a108c13f80b483d7152c57b41c183d2017432f81c083d327f45e48313050a22720e0cbb30602227205ad67f176501764fe830d17960c94b328b91067a2f242a185dd0bf61ec43ae87b90da61b1c36787b30ea609fc014880110062ecc9bf835b08d64f8c82b832f067202d402e823703d20e740f5823303820fc4a154237816a2004401805f18561a6c32c825f2ad101761ad81c70a4607a40f38521046e0ffc02e84e728b50cf6192830d17965994014831b29d651b40f8832b0806255a186c31b061a0c3c5e4430d8a1e0c3418d4325867a2f2c5c889fd0a9e0c9442b8af6864b0c945e5833d86360c3c16e4325972211c45d9432384921db4366431b93fa2bdc5c88bc7173e0c56199856f0a9a13f4ae743139796151446a8af6850b2bdc0e385eb0a1e56cc5d980ed050a1c04768802905bb227457b8bc9062a2f1c5d980ed13fa071c2a0831b06260b7472181db22c50c6e5d98bc915ee2e441ad8730862b2f2457b85750b8e2e445978bb306b627f40ed8c948627171c5e3848113fa2bdc32d8605179217bc0e3854106f60b8cb60928c861f196c2ba8c36861b2f2444e89fd176615d45c88c0906da4f42180c02904fe1e32177c0d31cf64eba16eca830976573a16ad20323fa0de47d742c189020b040b394132c6e2f2a160c48119d6120416093bf0c2619cc9f789ad1d6e2d82163c0cf13590b0624088f7058223c42ba892d11b6177c23480010bf61ecc42488f5271e2302160c8db0bbe11a400085fb0f661deca1288f484fb0af45e94247898254e4abe87d8847705247c94229882e363a106c2db084907f6499827083eb0354af541c983920fdc1ff934a83934d241fc935a838b24e42cb41c39f4e06fe07c8f8a832b26fc4d283c313010526b348506828f1a4c3be4139a40a0b9c9934137ab9e2cea08dc1ef0419045e5cc8c63153604562728c3281e33f6cb68838308b24d62072c2c12821037e16d91f880170a2400540d793aa41fa059cd0914860d6c50d400b8006002c68440af8992538c2dd82e12d3502ae77a8e9a813f071c0014085a74e4f3cb1183251c2101be025835309021992031c5cb0a02114201ccbed1a1900a6519802915662cdc03182bb010a32d4b31806f1966150412a803903b64872037c029156615e465b88cf1952021465a84e50c222cdc12d85eb2cc600a45598063057601bc07682850e021bd43d38eb7082a261cb518cae810b018c037802915660aec59b8a3304aa15dc32d859b29d611a45bc88cf197632dc6548e4318d203b47628491195e54bc264898701c2572406796c32121018e037809500c632cc59b8a33196a15047548cb680c70214031806f012b17c45fa408580de44f42df8bf480c72cdc71c9663050e))) (q (ReplayFast.packedGroup 6 0x118c74f8d01099e0b0ca818a5681c70efc02080e3077e218c0678917217d0efe020891285bb0104655824f0563131c74684171bca2cb4552424f8026218c4f4822384fe4f1c01440e381ee05b422b886e8083218c009804116fe132ca3c94710026218c0208473142a197c528860b00260af406d80cd10c601042398a150cbe04ac2e380e305f205145278a8509c2009cafb82dd29f61bccb42840f082a41444538a4481c727a41118013057a132c16880db10c601042398a150cbe171c5428027049e0ac422a836f01c50ac652784e1019a2a243798eb2849f37240858d2881c744e40858f8a8083010407184cb0b8e101449440e380522894009865b02560af443184110982038c74d825b0ea2076c4f683bf0eba088c23291610a324692095c5e90bda27b2071c4c107cd010615e88630026010407180c702f205cca84835d05a20ab435c84b913f239fc50f40e3844601042048ded079a04ac730886301c65a4450f412b8082196c51483cd044637b44f48863002600840958a1f01a642fc1fc96bd05623cbc50a40418446092c6f683d7008204ae73080db04f901061eb83cd0496088c0958863008215841a7918680830084125865b27e616fc1ec80472d7a010412743d9972a510410590471932461c1ef83d9232d0f5e1e6824b0256218c1eb841b2b8e082c5ca441b8446092c6f68e61081306cc8a943d7879a092c09583d707bb537482843d790c6038c0358b94879b092c32d822300460074012961704ea461c1e684d0849703dc721824a877f218c063817902e654241ae82d1055a1ae425c89db1cfe278a125c01d0f9d088e48b88628257182c15e88630026174c17282f9060605b409583d701da088c76d944102b216d41ab4223840e04cc2e993a70b6a088c12583dd1eca03ec003815506ad092e9d383bf220a4b340a296ed191646fc939819d04964a9a1eec3dd046608d4a11928887bb1ddc015873e87af081c0998ded230245d411a9153274e3e3c11190c7208d088e1118792825705b443181b3122e454a080c1b321e5004e0098a3c8093096c19d84368027196c080860b002604ac02483d7038e050ca6880f71c721d3c1ee8409172a041c181842688130f7409580490366004c3a784350836211406a8c5b11960d2422743dd8202004c095804907ae071c0a194d101ee06cc71c874f1d663dc488090b70df2040c36988dd0f36147a1ebc88b08120f5a0a1c3dd03650406095804903660f743058013025601243a788df1332033ca6880f71c722e541819090809304ac21a801308d611b408080cd009226645a38c7b1d66131437d86b71db62b14a38807f2d42050a024c101019a04ac02483d7964a2d142b78541124501260809471038e182c0098101159a076421a812b08da11acb50845d009104063058013086a04ac235846d02020be423882ff06060f5c4cb8b4518f2033c0e3800700fe2b0c0ed822f1b5e18c41f643d78a8211dc49e8977038e15bc23a83d724c111de2a080cf21ed11c64cc8b47019e42d4875827903b6438a080c013086a04ac236846b08e22664067810088eb1504a6a4471802610d4095846d08d62e5402b81010812033c0e3899729ae3b6c492446d908a237c45f88dd0a823b6c4a2887488d705e40b9950901ee05b40bd8023003a0094a8181d91d4e3ac44a9893d1332267c0e382cf242d04ae9f985bf227a182c0958d2501ee38e420d80130b8e038479e8435274e11ac1228303172a211445f8875164624da235c0e121223d6c14e883b108a01fc45f412b88364fcc2e185bd0026171c07082bb1c02390c4c8812b09990e6e5ca8303073510d60098cf72882106c009843488bb0c0c3954435886a3cba22bcb8701ed10d6010808a885b001c0d990e321e643c475890ed21de3584421442782122652211c889019e034c49d441f8bd61e3a080d0d121e6040485a441b80e6103451b8c38820f3f2c08380fd1f3e05b47c24409819e24f2009c65b0026334a137c4c10ade0cec13743d78206042485a439b8736269a1c3c1db0e55093eacb8f2f0562571c7ce850683ef2764038c6651e5d004e28782bd00e24fcc2df85ef002618c40ed81f704aa390cb41857b049e0e1c0a7815d02b2592414e855f137a22fc46e88e5058615bc2a089a8870f0954287863103b60af4127872b065e5ada127d441274e08ba0fbc07127e617bc00984c9277616fc12789a30a1e4e9c105806b28e244f40108e73274207dc668854124c907de36c8541070e498487b915503ee4932127c0710a1e093c5bd8b410119093e2878071002618c4265824f0c160c0c9f985ef09922d440ed84b90b7e0f5c89e910308361024b50441b91ba29b42a0875e8813542481b43d7a7e64eec28781db0bde16fc0d98d25283e380c28280f71ce62e549d2858b2dfe4a82127d3f30bde2d22009c07127e616f42f7850f057a24a41688a2706ae06cc18f8df30b26163412783b70e56004c5bd937707ae41cc2968c290a8223721ebcacb0afa2b1a127d44128e2093a18fd3f30b7a24a41ab81b3057a289c1b78027004207640358e170b261caa038c50f081238b40108071004e07641eb8c39057a174c18f892913b256b4395431f804201c4265894d069e0c7c142941f22791026039850f18720f5c1b58409099618c420d8dcb124e2ed220dc50f1872) (q (ReplayFast.packedGroup 6 0x21c40a80f30ad615bc41b40f3852a20a2043c1991cc215dc043807700f601e407991b9043208546e594c129e2432a14ac27f00ee01ec03a8821005234bc19d8db0849f0afc2bb96a3029e0664730807700f6093c4038827103634bc3b886fd1b01093e15f85772d46053c0cc8e6100ee01ec03c880b10420174014957f053d053e0a783570332594430d8205033205cc03c8dd12b0605dc75a41f783ee20c43ed8821052a0af412784bf0fb90a56410881d0fb61fcc0768295103a208430b8199106a13740b98646852b0a5436f87cc852b207420a801308d201dc03d84b9093e1dc437e8d8100ba0a743f985ef1946133c14a429d906a1fcc40e84b9002611a403b84d3052b1d143ed424f80ee01d43f981410fb907de03b8075106207dc3ee87f30407205426281410fb507de0a1816980ee01e42158d4300b9050e264861906ad045e44b811682631df44d64117926a22d2084ca9f120d041e1448d0914ea28b404f8b30820324747c688b481e3263c86b40e592a223da060c617099a0392045c1d71c72142a020c1171a1100ce416870f19c5004e32d803300e60304083860b006651040a18edb0026022c07882b1008251c40358101003e042431886330262150423f816908560c0c101907315a904c608486330c6200cc30580c100d6007c009808b01e20ac4a2081431db651c408088d102d210ac181820320e62b4a084c0330182041c79e806b003e07640108013011603c4158944102863b6ca3881010082174c73983a7021215044688b3d09ba1b6494d41098066004c04580f10562510406081431db651c40808f3d0ba611fc59e84dd1236497a060c0c10065041e01981430026022c07882b124c103c6019944100ae022c13f80411e7a51c410593a701823b6c53680dd01c6150423a9261249a43dc0e3829481c7224484188fc81bb223c84188fa8183082c1e64045a6aa4a4c0f18ffc806700cc9f985bf279e0cac2ba81491b96170c79e808b04fe004c02280c12a8a2fa402e94f30df61b6c9f080288183090c019404585620112048c0f71c863492022c5750292024412a954517d20112048c5751691011602e824511ea0b5c43c403381160104009860b05ca02441a7827501ee571c0fb8045004e0c640ec872b020e0c0c12a910316f603747a183d700660302022c60b011602441a781f727e6170c13a95c701ee01041aa801f008a076476d872b020e26ac01488f511e22304ad98d9481830dc47a1813d2d1e2eba048c091081a182c04880c1011609fc02093f30b8607dc79780272b2e0fe4395810705fa0bdc12a81ff14da0aac09540dda4c23ef40f1921a818303dc0128f2f081902460458041077603040b9950901ee05b41258e43135e008c00e802501221c9c0ec836b085903061dd808b0082004c23c89af1afa31340d980c1249215044a740c188f209fc45a8c4d22a649247de80ed0cd603ec1f9408b81160f741058041011603049f985bf0be244f42de84cb057a174c07187d301ba07645a68a3681c7010406093f30be2038c1c3808b09960af49f985bd0ba62552071c08b09964fcc2f88041063e0ee206ec60b0082022c06093f30b7e17c489e82bd09960b443e988b503b21cac1818b928183022c26582bd018253742258503144e4fca060c08b03664fcc2de8e608117022c9d3808b01ba0f9c06093f30bc616f42f880e3089a03c43e2860b002601049f985f11c72534407b81071e7a0424b7f804b036e06744ec83530366170c1dc970722423a8418182f70b223eb48cc92a1026a04f40988ead112103c606e85e301164fcc2de80e3089a18c42f88e391e7a0f9c06080410026171c59782851a4a03dc08396ff116a403c078854711e5041e020829d0c15038e566874f08921ce4281959a81bb022c9f9844f0b8216fc9f3874e81170f9c0608f3d01160374b7f844f195651c492f924b1f7e0e3c45a865b1e5d0376045844f28e20374a848b9281bb182c5668cab00265424020830303aa196c1b78b7c81173cf430583e70182004c2e9820b07b20bf418182f707f2196c07183490116041c12782dd019a112406e8a81017e02f42b382ad178a22b4734805c85bb082c30583d907f20c0c02080e30692022c00983e701823cf432d85c705fa0bdc083839b02123ac408896ff065622b416e876b0666573c37c86c5093a23a427c88ea85bb4fbc38a95cf111e13e4448410990962144423884d107a183c336410782e654241ae82ad1d62416c921883f24be43d408496c5020d038e32d83f904163cf41f380c127460b7407180c715fa11343188dca85bb182c1ec82f7064a174c65584491b562a0427f913c81c70104009860b07360b74b7f88b501c623cc1ad81c725290f661ec83f98cb6076a1ecc20b07b10f9e1fc84c707cd0fe6a6e81770896229c1f3d3bb27e50a765ca830305390f66395804087af41dc7ac81e320d10f369d392c88683031c1ae85d085bb0104009925f2dfe246c36e835b00be299c7fe42b188de00a2127c60d0b6a1164248412bac6e0172071cb1908e62232020c013049e218c0718473142a197c09585c7008227a4158825b122629145288a4f019e3acc309841509c21eda158c24f0026218c0718473142a01046f28da706820ac2071c0e305ba0334431801313d20efe12d8eb3148a1bcc20a86ff0eba) (ReplayFast.packedGroup 6 0xffc04d919d234e07448c9409b801a0fdc04d9197040e133c8c483f70b2245c48cd81e503ed026e00683fb013603ac2c8916e81d7081c0b1409b8032003404b809b040e143c29780eb005e04e48d2916101e60d84032866f28ba50dc0e696e522d904e60e8800c81e7078c0f2859122ad03ae10381d1217e50bc823859122ea08248b693db22a500361fb83fb07e20ffc04b820701d6467c8ca91a323160c8407990bd0032003401891850742111cb2d400da342379c006850f0a56149c29795c322be078c0a5945d0cde01941c89399230903ce1f883ff23460fec8c583f7232a468404b8207005e0064287852f22be195c0f1814b06e2366a075c0eb07f60fc49a683f726ba0ffc9b680190a56149c79d800d068103ae00683f707e203ac079865706da4d8c794852b0a4e0d02079c3fb07e24c145b590251e3200341a08603051903ae1fd83f106e203ac9828173239a54240b6911d0e3a4802075c0eb001a0fdc1f880f30a56149cadd8f29068103ae1fd83f107fe04e2049c3fb07e20ffc04980eb02734d8cadd935081d7024c07583f707f60ffc0a7813926ce4d5c32b83fb07fe04e49ab83f726ce0e7c0b480bb24c6380c6f293d682d304e41ff912d03d205b4907413985ca0fec1ff820702da08041d28179027205a2100c3fb099e080471a81c884030ffc1fd865726160b94143416984ae4b620a7c09307fe469c1fd83ff23260fdc0e8919c812703ac1fb83fb099e559c0a7809302d2465cadd918c82d305a48b781d122e105a61038169231207de0fb904316f6460c1d2919b072228520fbc2070412453c9ed916882d3081c0e8816382c6459c9ed914c82c7081c10490410efe4532049c14f2ace0fdc1fd84cf02d207dc049816301e24b020b1c20702c6062c100409382da05e4049416382c60744829416382da081c04681790042080c0b191ea84070e941b341f7a60e56ec9874169aace0fdc0b481d325ba05e40b695f1265507a6082886283a70fec1fb95bb0333081c9a392d703324294104924f27b64ad20ccc20707f905a60a7956707ee0fec0b68169033205e481292d326460b9c8ff4199874a149c11e416385ce058c9914169801a0b940b48603051d058e173820702c60ff484e4163840e082492093db255d053eab380eb07ee0fec1f8814f02c603cc0cc4163812e058c96d8179265205b4173920682c7058c9708179265a0b9c0b6920a82c7058c0ccd2d502f24c94173816d2401058e172800d0a56149c691865706e2058c01880650cee1a3c0b48553262d05a6145834082c74b440bc932102da0b9c8fd414f840e45cc8cf91952316468400c850f0a5e457c0a5945d0cde2ffc6919184829750dc8b593db22a103ce719836e81d70b941fb83fb07e2081c12480eb04ae03cc96a827725c6078c93840f381e645d48b8916f074a378c8bb852f03c6455a079c0f324564b9c0f1942324e503ce078922727b64a940b9817906ba46ec15992cb052e0172078c3a51c6903ae1fb83fb07e20ffc12b92e525d24b7c0e892d881cb3f3c7ff851b2029037ea0f8d2507d102c615e82db023e037c0b181651c52551a051c011014502bea798f4b1d1d021e148807b81c2064407280f080f329ac07040779bee4a84684407585f20642008c01100ea0b94212407580221f9403a85e10bb601da03ac0750726004203bc07500221fd4a759021105501d640587b300f602c4370807500f201dc07580870fd653d410740878f2a1b8403a80791b4a021a03bc7070d6601dc2cf801080ef004403b8075015e20646aa87df09921b7c79c85bb041a5a6a058c7b30ed21e54008859f00ee01e44118837102e4e242d581e8815f360440240879dce1fb203dc087015e01ec05880f310fd050e251818a81e7004400083eb00ee01d44c887a1025e4162058c01104aa17dc16d830480f71ecc2ea85751e7212e43b486f500ee01ecae787f12b12127a057c0111aca02bc9ed83ea815f0044000807b00f24aea043c05d010e1eca008c7f3002201dc03a820280231f740088830813319ec441401183ee00440b44093a5de47b417392c2810f1c1c6c0403d82ee086a008c0870162053c334821b010e053c334807500f600440ba909e802301ec0a78075010e004485780b101e642aa008c08700ea01ec0a780af0cd205d484f814302e6410c05890ab0126117c22c90a32152348c85080110cd201d403d8d93057e0db4a9783a902965bfc53f8f60802301d403d8079210a004404c850f0a5e41f4856827903a641c4a2e8e1d0cde42245ff8f61007a2bca0a7c0b1015e050c043814f1e36066410dc1752a05066678d807500f205d4840807900ea3c6c0b9903d210e4f5c816845f0125053e05781432ae903ce31f8834816302bc0a1808700ee01d403c81770cd255d482640af815e021c08f8668815f050c1ea40939012207c16487fc810f053c0cc808709920d5a043c087029e066403b807b00f2024c05796f704360f548dc40af84fe01dc03c80b1015e204c6a587fe815f01dc03d8613015e34ba058c07700f220446a587fa815f1dc437e86ed1b0254b43fc40939052021c0a7848b00ee01ec03c83d5040a46e2043c14f010e0a4c31c8199040e174c049807700f601e4057857707aa1e4c8dc91b3042a46f417080b12389021e0a78199057e15dc73096a3049e))))) (q (q (q (ReplayFast.packedGroup 6 0x14142df80bb053253aca0f836f0baa172c042814d0082133420690611bba0bcc17e865302f60402015c2990aea067c28693db21660b9431c81990a0a16fc6b28d251abe010c01585d50b96021426f941f029a04c4a7580411c22436c16f817702e205ec328815f0af616440c3808312a624f44bb89251d2a266a0c3c15f09e2282c7aa8863152e14741bd85f70d5e001a041c613120642447ad869f121a02840c3968f0d7e1af40f59491297e07cc04194c9052a26e214cc5750a0a16fc5858d6500db53ac0364295838e0a462f4825b2b9e1be437986d30dfe14920a6c575041614142df86170baa143428285cb26e504c62ba904929d6075a06cc041090d01b69ee8289084a01040ed8d0901b217042df93cf0f8a035c324806c81b34f7457d8425008205f40ba84b30992021a036d5b9010d010614a806d034a5a242e582990082185c2ea89310322349404293730522109407b81f680db4b3c14a85752a5201b4b3d8347034a0dbc116962280db15d4a9483d300da131c20b84b502ee356a036c0d9026215d420685950b120a644568081091201b451b40819872503c5dc808118a503662ba82952a52185c0a680db01b2357c89e92970a09053614f8575053a05340af429daa322dec286414d853215d4a9483d3081a0a7c14e8131110a0d9c0a6817308620ac40fb94212bf504c62ba82992a520d9c14f829d0aea54a414a83d3081a023c1588a1302610ac61f58001030a22cc9849317222a426c70c931307de488c203429f852a0f2a14ec04105320a420dfc1090a3a27fc1cb837d037e3dda14cc2950aea181402092a2852f0a240314295808210942df85750a0e0a4e2f985ef01170a2471c80638626000a020c5750c86018c1a38345011617042e185bf0a0e4f6c85982d90082131c43383d31a4a1a4a020c575011616fc28385f30c86018c45685c327b642cc1a385ef0bb20a4c20685950af6010424c8a36852700041494229a20e218c08bc5b113a1022e16f8063068e53ac9d185750176022c1a2834d0c2e1754329840d24ea05eca108297227a13b40028449088e2a0408b40bb85f649d2045c3470aea172c2f18229087e0c7421d906105b2022c17a903a8117031c4a1828d263600040fb40638aea190c2ea8063098e105c6d08f39193a270468c4085808e0a5a031c2df0aea0a5432180850b22103405d850d0a0a018c2768738810b51b404580850349022ea36808b0aea190c14c8653011e05ec26c903b1426185c2ea836d053a31bc692941f0a0a25e42e58e91116a19f428e8969138a307a14ec575030a143214cc5750b7e1412149c11d05250a5e30b95b6852b4f3c2df8a5c85272964419428f8dea0e72127cf1f0b3a16a4a65401180220b3211ec01128b108ee0088334844700442e441198022046200dc0110035086e0088710841f0044a44420381fe3042100cca1155607bc5d341f79f1a23da0f4c6330a0e585427681d683cf4c0c427930883a70cec2b7826f0b5a16bc27d957d06c507362b78c7e82d30ad48e882aa81cf150407340eb8ae21d7a04bc16901d6095ca758639012607340b481e705c2025c0e941e78c72024c0e6816909e206cc5d180eb06e20db48eb922d24a249141738bfb06b62fca075c1690c72024c1b885ef09e2004c0d980eb039a2e8c16f90db02f60db40f38f5716f2076c34c922c83cf0dc4500925124ba01cc1bf8fc083a750946798acf29b22922075c63901d619720e8cba305be56520c1c8e703062fda0e6c54d0a7e291a0b4c16927b906a60d48c87040907261b88485129905a631c809306e20a12075c2df19d9025e3c186ef012d024e67680eb0126044c0b48cea833333b40758093022605a467894eb1a1206642cb857b19f215a452587c10ef21b0428f8b56835737049354199848a342467c8569149615043e087830da22f0c0f341698bde18140a5cccb0602239a049c09329d6076c9ee8d0914960a2404f8b56816b15d40d54093829602d416f80930c2e24a4a4385a1048a12e40a7816300ba23d416b887682c705a40b18abf17620b5c6664169956232c416b8ba882c74f1c73f8af48127024c2e38cea8127058c2ba94eb0baa185c266941102d213b46758eed27e6075c540846901c21f2c1d880932122218c51d83bf13cd05a62ba85d50c2e08ec89e41638bde33aa0a7c5750baa3ce421584cd053216fcb44414b989253ac2f796e7188a15ec1428c47152604545c780f19dae05dc65140eb81d61ef458b40eb884a026c2ba80b512fe4f6c000811d23a242cc30087b30dea025a05dc2df0c6a133418496890b7e40ea05ac575016a122c16f830d1321026e2cf8ce4812f573c452409390e209fc211809313264f1c4234093919a2cd41118ca680c339341048e50801b024c006809b01d6164403083fb07ee025cada80f6812f03c496980f7018602ec8e5911b02da47fc1ac8dbb2521018602b83f707f606640e992dd0296053c893806102da4822030c097020a361c030414f840e053ca1790a8829f081c104925727b64ae20a5c277200904e609c81df03ca4a7209ccae725cd03ae1fd800d0136133c1fb80eb2b76003404d8139040e133c1ff83fb07ee03ac1fe90a7256e082496c83ff07f6494c2c983d32af206d209cc4cf07f60fdc07582072bb903ae44980f10391026e00683f707f6) (ReplayFast.packedGroup 6 0x2a1c222844300fa143444082cf0122422c44c90c0818302cc58c8a151dd2076c04f8c4e817f004c17982f70c0e58142df8a2708861412059c0b30aea3024187836d081a22ca059c0b30106004c2ba8077181202d4187836d0baa2a0422180bd881a25e205ac2731b860c92059c08301331214009408b92f60392042c863037e2852041c0770012095a03dc5750a1a0eacb36407780ee01e6009962a80ef002401585750b36165c96783ab28da162a031c5e9163500260058008808b09fc01484112a3655aca7d400f801e04e4649400f997a002c09540058916075400781af0486002c1448425000a122c2bc804505c61f5c97a8df701323bc403181ad294a271a031d52900f501161218289000610940028f350625003e1218289084a122cb0a81d900c50016005848b02f605dc041804500ee15e426e8619001e5734b5184a1000a06bc042966f132201e406540858baa13a42f891ae801f090c212808309ba026412186190016122c102817d008a01dc2ea80850116075c2fa82892c42003a045c48b0af251b467b96a704560754a3a408581061374121800b091601dc26785790baa02142748149235e17643eb8d11280e0a3c3ea4085810615e4b364083a8de002c245857903ae02d4022906100ee090c26d817102f605f4abd8425000a021411580830b7e140410b859127ba041a041c48b0c2e090c2ea96c90526360c2e895c3162a020c2664085a0c2090c3f093dd05124e9c0fb400582f6122c2bc96f50a1a548c2758bd719ee05740024045801615e431a82bf016a0214b7a850d0b9616fc045804519ee08b411240458af20214b7a86352c2a14342e5808b09d60dbc0f482bf09b6082c1218425008a4f740d282891166314a022c8ad0af2143419596150089022ea988058810b15e410e8597011613a42c5808b09d20212045c579043a165c31a862900ee1754b649531011617443248058811715e410e8597035e122c77884dd0b12021612193dd084a022a03bc0770af2122c2e6800b0a0e090c0bd93a701661734212828704d2021447b80bf09322d4a059c24327ba26442128289017e05c40fb40778b9a5b24121817d02e2082c0bd82870b9a170c303800b0486126461688970fa1002e05e800b056e01dc4c88267244101de15b80b3001601dc06085792cdd03067d8922080ef0adc2bc92210b86173413389912d9222ac597400b848615e400585072d9201dc05e80c11156170c2f880c28247084c5ea40c38512109449c807325322952060c0770166593205ec48b03a901de2bc800b0a0e508c00585790292062c24587af00ee002cb44813080ef002cb6480770182062ca4180bc818317c432d8d230a6d02f6b6482430166122c214820d051230b424c8a5e80ef002cb6483430af2052428380b3056e01dc4c895f302460cbc9e5407780165b241a196890af205240c580b3091602f41b787af018201da05ed6c9068615e40a482b72bee04a44c8400b816615e42e684e90016466419785bf0016053c30d85d509d2172c2e68187043e06648588991025e02f406180b3048606940608df7051208fc62c91128333090c212418789d613a41b585bf0b96186c12185d5043e10945fa8d0918a6295466b8ab716c1053e2e6800b216216fc0598123132222544ba81f0829b171c266400b8b9a13a42df861b0baa588400540778b1608340ee8076801713a4059858b0b7e090c2bc8e55041a2fd400540b38916090c21280b309d207749ee82968167090c21282e10af2141c12180b30526194a059c2b70af20524b64850702ee57dc1578343042649d2022c24327ba10941448d09008a02cc04f814d16622cfc62c86110ad655b20a6ca61013e2dc209cc56b1a1904c62ea84cd29c504060008f1e8133132415f809881e71f2402040eb88fe03848f040d984fe03aa060c2b70c361334a9740859dda00ac142828680872b240e28ae4805700ac6b2804280db109414b4043808601b2022c4691e7a0a5a015c043029a04c4020802b227a16fc12b872b008a11a49f98ab88057010c212802b0aea067c02086170baa349428082930f210116021842500560cac0a6813129d6010413f82570e564f74059404380560cac2ba80410c2e18e42ea8043008a17bc77693f32c7a11a41d5834b05be19846ee808d09b605dc0b88a81010a0664266815f019a00a4a53875b0dde0f22022c0d9008902160a7812d1dad01160428575005653ac3e28351065605340cf8131008209fc70b8045157202cc00083eb1e8e4f6c85988328167342452189f11472298412d86110389011605980011a122c4402285150a324a7c7e58591027102ee8ad8f850a2a03cc8b240b396221c12042c0410086053409894eb0aea2cbc61c8a1512be120c0228085281e00046848b1f0a32144428a8290810b00ac0208084808753ac020857506e22cbcb1e895f09060dc4146931b260e000402180b2810b507493040438002151c684402ba9d615d4286941f06de053402081c9053215d428685051a4a357c02185d50b9616fc04293db033e010401580bb018204043298177056504062ba85050b7e010414c802b0baa14342e580851a4a357c02180bb05c2030205dc5290107194c81d9652805715d428685051a4a357c02185d50b9616fc042802b0176020c0af90351515020e01585750a1a)) (q (ReplayFast.packedGroup 6 0x41c6d982e702f236da083c5d701c103ae0fa818881cb174c2eb80e3090e355a071c5d30bae2c4206fc0951815018604a80611ae5033604a81e303c23502025c04b0baa175c69640cb9b8a27c2061c399071e3c42060cf0b07223d1204ac1a30ba617542eb81b31622121c73540818102030c06080950672313204ac081012a13c445a80131872121406580cd18aa2c641ce831b0de60b3c2fc40cb9872020404a801308d2033406082a50cc6131c36e8b1912da31040678b02815b0b2c38087190faa4f9474f82eb1bfa561c12080ad09ae08f204ac081012a030e62780810012313450a85410186503c3d2875e8187032c06180cd01be599c04940df819a12e406080810c321f3415f8c18819b020400481128187032c0618b210056044a065c0cb0c4202040668009189a038c06f8a150f821de43c193830d861bbc1388899010212e431083570c322e5c5c7848f27fd037e0408009189a097450a862101bd038e0408009189a188453e825d142a037e9c887c0819b032c30d84b9018202042e994e30f9a0ae438540cb818602040048c4d142a53643c186ef29e62bb40408009189a53643c186ef04e21b9c38685410972030430d82a50f9a0ae4065895d06461c6c08288b4819712e40608081054a131409f8bde8187285404080c300123132061c6210719030631986310c4a020406080c309e2044c0668a9d01962cac4c28c65142a30bc5cd88b5085625cc42f80cf2ab5033606580cd17be03340618a8f1842159ca078b0f171210ac4b48c1728c2033c45a40cd81be285406184f1036618c42b3940f0d0a19cc3af94612c6e0b4c9f78541019a573c13585ad04b21ea419d80e501c6164c0758211126e0f8c1ef925507a60f546b880271716262c27b40eb818629a2072c33b0656030c50a93ef04d6096427881b3022618c431285670102174c0f28029145e368407285c109ba1b741ed904524b1039606184f10366044c31884531b42137436e925b16f23efa071c5670102038c91483df20d60844047842b14f9038e31886250ba657b46b885f1026d037e50a80c301962a546288be1182e046c2158b90819718cc04086250c6254bc31986310c4a020406080cb1532037c278811301962c7463295cf04b6179c37986ff050630d445a40df89e2044c06582c3163a319461095cf059e1be45cb82d3085625c460b88b500fe579c0a081ed0222551a065c6310c4a159c04080cb00120fb445a8c4d09c6503c12e94f3191a3be437986e30e121e5c37f80df14d22c4c0f78ee707c222c206fcc4d09c6044c06f81ef0f0e3b9c2b283df1309037e12e8a9d059e1cda065c0810c6218941f68b910856159c58c8c171439030e31980810c4a18c4a9740c1ab9a3132040c0c1189a020462980bb03e2305a040c0810182001462640c18b3e314a05fc0731f8100e601c80bb80f61092048c4e109ca345a01cc0390bde028201cc0390bde340a01cc09104b617bc2f98d0909c200e413f85d90176290c51c8411017e280c30a8ee5067628b205fc5ef1472290c12d803904fe28b42f785f31a1213842ec86390676091c27a940d1ace2464309864d012502ee2f785f31a1202cc05d8411071a15bc63840bb8bde17cc68481cd071902ce289861d071902462f785f31a12138401c89f1167e2d2c2a084f5166100e608e85ef007217bc04880a1800a00aa048c6110bde2ae42f98d0904fe340c2a095a880e306d4038408b8c262b5a03dc07b048600ac03dc07b031e0b7caca805a810705d4b6b407b80b60aec2bb8255035625fca2f95c880ef01cc4594063898e105c06f4009801200ac18780630b1626ca031c00900560244187857500ee13742ea8083167a023c0b885c701c205ec0ed817d02ee018c4f4886306f6244c4a38ea280c715d4048808300260eac1878009005601dc2c58597048a14142e584dd16f230040cf84ed02ee2d6426f807b27b605f41d285d5167a023c0b885c701c205ec0ed83710bee13c4031851d011603ac23f8551000e1e2c38980a10e5202cc0f182391eee2f8c7bc40b3a1fe5b2c87e408b8a3a022c0f180bb01fe03ec869406384fe23d402e94f310aa0b5c37980e310ea018c43940918012024420689108123004c24280c1001200ac03b857509ba49d417e96ea80ef020c2ba8091061e076c03b8009053a171c05f82a5160a030c07280e101664e9c69280cb020e181c00185c1108652940a341078aea175454094a5078d032e05f80ca81cb0af4b3c8ae08197020c2ba82a50122171c065827f005239fc02e40cb810615d415280c301220c3c0ed85c704fe002403b8cd301962c9453785730255032e2ba85d5013e071c54094a5039e3a4a061c0910b8e09fc004802b10c627a40148a052b224f1c9f78a211162273205fc0090aea067c04180910c6a02fc0a680c305b604b415640c3812200242e3827f00ba5824b1b40bf810601dc004809100260c3c015807b283e0dbc2e3857503b609142ea8b3d0856162c13f8469017e058c01480d31c42017205fc8f500ba5bfc16b92a110f902d60698374816700242ba819f010601dc04885c72ce644f42df8607067e004c286832b08d209fc01495b32a3610da048c08300ee030417e8575017e02cc50a800900562c6445a819f1812004c2ea830f090a30e40ed96eb01da02d436e8a810c9e) (q (ReplayFast.packedGroup 6 0xf040409275081a01dc45b8734805f016c2ba952901020fac1b4802f030a140405e402f80b615d402780410bee0fac21293db2a520da400081f10a0a0b641e09275048a00bc0b48063115a0174b04951d15b60b5c687402f801a0bdc73c802f08864c6a027c19900b500be02d808108d2013c0174065801a2aa43df405b8b3e1ef45ad404f830a0faa017c92b0a920e041cc8fe0803300646418081169e00bc67283151489010e48e8080803300bc5a780190086004c2408ce506e2024c02788d9194e034c0e98c74809f096c027960d2c22034c1378c82809f179c13f8019002611a401488e701da02aa021cbf71996010c4738b4f01da3672021c02f0032013c676402f801200660218ceb0b3e33ac03d8ced0002552c00c8243005e10ac02e401999d6016c006820700ca2ef4675807b19da5ad425c801919dd0196675807b19da33ac0008cef2a0a1ecc6428f510ad6392a030c56f0c1e1ea41d1896e80970034a71402f80960024017804f812e3392017c9a1169e00bc0c18ced009e1bdcb7f82ec809f00bc454802f009600245fc809719da183c4b18bfd0ad225840679460809700bc021c42519d500be021809b008600bc5ab8cf1277e33e4ae793ef0c2215a433940438086003401793bf048615d45ab8ad10096133479c8a631b89012e1218ad100821d5c6e240438f7a2d3a017c02f0102004c2348ccb13422d3c47380cf1d6e03b437d86a7072a043a017c0130902052a00cc0012a3a15ac5508b9d0016321200ad46d2c2a090ca0e400d801a4e9c00a800d012a18ac00c83b10b3500660718e6a802b01cc0064011aa3600a2006c043003200442db85b3005e14dc1b8800d099e025431685d50b7618bc2e985d70b7209fc02582ad002a18e405d8651009e34244b5857b096a05c4049830906a20184162832d193614cc5984061809616cc00a85d3002216dc0178537017634247778e850a323bfa027c00d09b60f52025c17d0019010e0bb800c80631464378402f8bae09fc04a85d50c5e174c3158015017653ac0ee93771a12007c0cd8227011a018453b8abb15562b7c57293eb04b60cec3088042802b003400880950b7618bc2e985d7244205c40be817b061200547778ddb005e121c77b402f8bae09fc2ea85d308b6034421782530b3e15bcac28bca802b17542e987d70b3e2c22008c011001a3574017817d1a4e35240388d39019a09e44f44011801a00641b880950c5600bc06f83a5073e165c025817d002a3bac75f8ddf0152004408180690cee52140b887631c5d005604a862b0b2e013c766801503c639446988e7c802b00bc06f8019074a0e7c0258095009e374c081800d02fa3aec018837100ce19bca3e945d00e239f45c180150395013e018800d00320254315859702fa0dc40548011009e0192008c1e50021013e33b802f01be00641d2839f0096013c038c0950c5609dc2cb404fa90a00340278e850ec605c470d404fa90a02a4119825105ca013c081828b1bad013ea4280a904660944172800d009e1d8c29c81711b8d013e2e982891da5012e04a800d1e163b1c7a28bff03ca19dc0be94851dee1d8c0b88e3a805f05ec006401981c60064a4e8d5680330064017949d28aa3c2a017c5d70baa174c04083310176003400c862d0b72195c02c4019810217542eb834f29363c12006c1bb001a03942ea85d7069e020406180c08023077c74e8d311cdd00362e985d7090e003400880e5076e02542e985d700962ae472881e51cdd004600c800d06e2039402780950baa175c7a08ec71dee3c74054823507f6086c33783b71e8a09d40f2806504460044017845f1c76571c0b68da28033003400c832b076d006600685d704fe0dc407280950baa174c00c8f45085e2eec129856f1e423d24766817902de02a46f88e41174a1aec0758028803300341b880e5012a05e40b780e31bd63d047638e3b1e3a079407f8203174a19ba006c37101ca037c04a839f001a00640388ddf2e0a3c3475f8f0b08b202a40f2877302ea02e470340718586025431585970af617542e985d700e23d147a48df1085e094c22c833b195a02ec3ac84a480e302542dc862d02de05d425893d700e23b246e98ec71bfe3b0c22c89f280e318b42dc84b127ae00c404a862b0b2e07940388deb1e8238ec79680ff07ee08ec13b8e9680e3175c2e98ab88033039404a85d30bae006475d8ef7014e3bfa00cc09501be0e7c07285d30bae0064b828ebf014e3c2a00cc5d50ba6175c00c8f45085e094c19d80288033039400680d5012a17542e985d70032374c7638459085e094c19d859f19590066072803101aa0dc42ea85d70152079411a8bff049a046433b820707ee1a3c2a980710032399206ac5d7012a174c7648f411e92029e0f28ab8801b025406f839f01ca05e40068ec91e1a3d2477d81e517fe19dca42876302da38f2006c0df01ca029c006816d1c55003606f80e5012a029c074837101aa00c40838ec71e8a02a40f282352d76003408c4107820e05b4720410781ca02541b8810702da388a083c1e517fe19dc34785530baa174c2eb8b6f154e155206ac39f02da38ba053c39f06e2025405380d52e0a3afc78581e5021605e40348eeb2d9e19da06ac09501aa3b1c7a281e517fe05e433b96cf1ded035604a85d70216056c1f280290cea04cc06a868d031a) (ReplayFast.packedGroup 6 0x15ec9ee81010032184c105821b01220d4410195212915012e02382b705c20194206804b0b2208b432a85c32441012e02582b70aee0b8425c800b29d6165cae4857b03da021ca818068810f15eca7586490c0a01a610581010122047429e406585c2011c02580390ca6136c2664047808e02842f7860703560a1a023c02b29d6028406a82e1010e1634034863508562f940e580e50c920d440bb8171099e0064105810109ca184430b821b03ce023c9ed94bd036a0acc1b78c250b9e09640238065040656ac47789c50329039608086110ca600e402081e70366023e39580ca80d30404308861700d2023c25c93ed27b61cac89e81e7019503561708655183a05dc9f840a185c20282043c2e1010e02862c882170caa170c0bb872d04ad021e04385ef16f24fca047c2e127e205dc69f408785c2021c31a808f27e204b40bb80a11a7d021e20683b1075a10ac0d582e117ca0f5405080a70ca605dc15985cf0896021a053c5c1089600e2050c10103564f6c144922503d648da047c14307a9003605085ef0c0e0a1c16f80a10bde004c0068607155e53ac302836d0102185c9fc8073011e08b417e89790886029a047c5ef0c0a10347ab403d836643dc7b781e321c50036050809901422e8c009813f0bde185c776800d007a074416f93f9011e163c2c88095099a102c05085ef29d6185c07286b1076a035470840e58bde0024a75861701ca4e64acb8e10811f00240d9801326be2e8ca7581db0abe3d5c070808f16f208a2046c617011a077209fc0a1027e136ca81413f814217bc16f8bf4822b097412d814e814353ac10580a1027e056c0d68139013e0a2481381a92b9e1be437986c50dfe536472e821b0586010408080391d82045209cd4eb03b50286050821b0ade53ac10581390df21b146f4815d8a82063209cd5cf29e6053a090d21f20de0824913403f819e083a019c2e1001e0adc01f803317aa05f42e782a7031612da019c2e10202002c10d84e30c22047415b803f05862f54101827f04b204840ae8033295d048600c81f303b200cc279403f82de00fc10a82a90272002c15b8165204e0b0c08084b9023a091430881208273002c08e803f048a040416190270c220724090d39b035d00fe080800b0436138c2b482a903da00fc0e481010a7a36642bd86e502fa1ed400c83c3034500fe080800b043615a40fd82b702de15dc01f82e1000209fc813857702420a249128138807f08640db8047007d04e609c9083031106062bb8e6c810714a42d0400f80020724080800f043615a43088673015a06fc0418417098e28ba056c4cf1ad207ca041c019043a0402000c0830202003c10d856902ce06bc0df808303460afc0af81e12aca00640bf81e1099604cc12d800100ba104c0c089d30159087620a93970345003e074800e80030004417421b8002340a065c001019502460008090810f0004043400f8002003a109c001058d0806000820083ef00040fb420f800223da019c0010065083600082c0832b00040ca420b80023422102c00113ad080e000960083fb00043ba41f580022a8a0f9c0011bed07ae000891e83d300048be41e7800240aa0f0c0010fad077e0008d1e83b30004aff41d7800257ba0e7c0012bad073600093d4839700049df41c9800232f20e2c001176d06fe0008cd6837700045c241af800230120d6c001166106a60008aaa834f000463f41a580022faa0d1c001192506860008980833f00044d64199800224ba0c6c00114a906260008a64830f000456c418580022a320c1c00115d105fe0008b6082d30004652416380022f720afc0011a2105760008b7482b700045d3414f80022bfa0a6c0011759052e0008966828f00044ad41418002270a09fc001145904ee0008a42827300044f8413780022672098c0011291049629f8080823b000457141018002343205dc1250031018e20b801880b70b6c2d04015ab9e53cc0fe4001884a016c121805b000217dc074805b00020fac00a80bb0262018c4568136802b016c000967d0029000602d84250486040405d8b73023a09fc00090bb049e04c43dd41018262184413f800102025414a8e87b30e0e1eec14d87e8820302ec556827f020104de5ed95fd2c120a8a098c42500b615d41f593db05b605a2097c42b073904a66d080188107020c73040c18182006208dc4af00310466a5b8018822702041b48591066d043e0048cfe807f08ac01f815e8107020c31282bd04aa08bca208083062d042e30c82f92ce9020e9d38273142e189c30c820705ca0be404182f7284605e410c853b02fe21b4a66817d0c1a0f5410783f70b01041e84881e528463dba079cf97092e3fc2075c37b107103a6079813a801b00340d440e5801a13ba071c00d141d037e006834081ab003450840d1801a5882066c00d1081030e0068cd88183003459e40bd801a0bc205cc00d1cc502ae0068cc2815300342bf40a7801a2dda051c00d2d69026e0069384812f00346ac4095801a2a02049c00d1e71023600681a680f700342c24077801a2552038c00d034101a6006863680cf00342e8404f81461352017c08107a2079a00ac42500b600bc00a805b0bee00bc05d81f101022c9c00080bb2bfa17ec3d986f52b9e08dc4a0402f80b6013c2ba802f09d25854a368425000234940dc819b05b222ac722852b001a)))) (q (q (ReplayFast.packedGroup 6 0x154005817d0192013c02ac18700aa028402680d1008e017202ac18701a2086c30781c900b20322027c08d1cc1013600c81ae800300fc02680010191013601f80a100ba013400681690436061ca7986f90dae0b4c12e803f0142015408081df09c63234780804f184602bc773851506bd01360c38019035e011e06494f30de64e0c12e82c92a2e3534088813b0bca501c26784d3023100fe0268019001a002c0f481c90436011c0a581a5037615bc12e803f2801011e026800d0016072410d8047034201fc0a3404783920184006821b008e05a403fc56f2c6d0186026800d001607a40e4821b0192058c0e2815b0ade19cc3e18767016658e4080404d830e0344307804d03ce072410d80c900fe04dc0d086850ce61f0c16993ef0ece02cc13580612b3a134cb1c826104be0f7c0b781f91dcd01fe0d1821b0392034430781e70d0a0b4c00c818d10be06ba026c00d02be013400c81af0c1e07240f389b70276183c0e4821b0192191402cc08f00c62932026c60f03ce00640c281a903321e64107404b8b9e2f5200cc00d0192409c03f81830032012c0e481b301260ad408081d7015a06b408a804d187e023c0318058809b26ec0264115ab76062c34392208127012c0e4818303d2045477e404b8346006410d81010142060c0bb805d29e609740f786f9191a04e436b83df1845006603f85750192409cb0a967d27b6012c0e4946d09d20b64a9480930292060c0bb818d083a34940d888ab02ba1704a988019025a30fc0a68fcd048a04c40d64183a04e073a0bbd027030d02ce0478063145d0066047801880ff409c05980c9001a15d4049807e82bb0ad40c1414d820203d40968c3f26d205dc95e407f819201a40e7820f042601fa026c063009902ce10d820b02ba082c10d81011e0216bc05940c9819209fc0ce80a1035658dc0a641ab8356034c10741ad9b8a06b20d5c00d033a02840f4827f019251820cec029001a057c307819f0192319a0bec1c9025603260be81a2814f0324053414586760f0c19e873d1af504e617494f280331a4c00c4131926e07246e2813081f73edc8a380fb21d1035666984d31a1500ce01980d5023e3f8a019c1391fd1003e0a2910a8017002c10d81010ad2075c01981c90ce61d54007819f0052130c0d14195a5d6044c97640938c2607a404780928313473c9b7849726c1060e132819d17a905fe8018497201505f62b5810082ef0f0c100416f8c26188c5f8808a82a7034c1b2414fa3a63ee407f914a81670634059817e814310ac019c00d0016086c08084e3029e024405082b903fa00cc15680010b9e09fc00c83bd1db1053e0d1815f0202002c10d856f024e183c9c983c32b3a06fa0a1c143222905167ba81132219050e0a1910b2746443406a94211ee9050e058836d221902fe05f925d01e249420a0d013141a3e6a090c0e5023e070a08dc55b023e160a081c5f1219213a4343841d0c4a178c03340799f6603540904041808201e42f88605081901fe0e49460809b023c08d40418656050c0a28349031a086c9cf800d009a33dc02081e70366040c3078d7502d2050403f8182820707241d74041a04e0a2402081b703aa3d9a020c28903220102026c079028605141d58349073e4e7c0068a8500461a1c0818289041e03dc5a9889702d6054c0b782ad03c20132081c4cb07564e7c0069027036654c413e84412a12083c1468059172648dc081811a828b050c10d80cb0319050e03c967d08190346006815e80f301e410580d1068e057410d40d180f2082c068818c80f301e4092c10f0286049452841438012293a087c0d10196043a09fc9e50a822d1203cc3ab00f104e60789316820705140b6817102722f3c0819319092e470209cd12f092e45fa096c1cd02bd049e25e81a281030dcc040411f86fa0202089c379010103c61bf808081d30e2c04040e5872e020206ac3850101017e02f808081a3151c04040cb8a9a020205cc389010102c61bb808081570e4404040a7891a108200cc4b50031029625380188143049c00c409189920062047c4c70031023630c8018810f007c5eb406d831e02c200bc373002d01a600480e880cb00342cc4017814a005a000c00d0001012e00681f0808f0b24333820e8083008c56680f703ed00ae0158b79002500ae03983b12c55006e9e0801a801b00ac006403985aa0202018d1030062041407c8f82806329e47b7402b8056011ca7581db1afa4f74036402b805600e42f7804103ce00c4025820d0911012e01584a9007100c602394eb0062012c023803129d6385a018c031005600e42e0863128e21132018c0470b2a166c032802b0c9615ec0188047007201042f781e7043604042e194eb0d020aac01381ed29161e5c38a8069065607d2034c3b3022500c601585c329d6484c0538635101a1a02015d4eb0062173c046842b0056021c048808f00d102463188dc10155023ea5881b3050e181c5e8820b04361504102906c810f011c2cd80f104ad01a69ee94f50366040414481c90c223d9c0654031a9d6185c068806903fe42cc01581b329d607749ee8289246a48f4018800280d301a4170865280d30b84043863300d1021e013801f02ee57da034c0470b36019615a8256809728dc0404047827253ac1708047056e002c02586890172059c08f864104b2170c157865103da) (q (ReplayFast.packedGroup 6 0xec15d96830aee0954ae4857b03da014461391b480a30004024856b008a218c069803f09820024a8f89ea809b000402480450012007c01d8d7d2d06030c200857b01220514527403b8002011443180d3007e1304004801308d200ea024c001008a130443180d30012004c23489ef0092296a025c86313d24f1c51e403f8002187c2d485a71d0e004a019c01b0066002c01f847f01d6108c04f80478036076a020c1db000500fe0008033001603840048aef036643a201dc9c92ad900de0058098806700047748009001a0af4005860704fe092c57785d9006600dc536803b0082011401f88f2808b002c014404180020024478403f8002004c23484e1070613d201dc00b04fe232c4728cd311ba183c19d8af8806f00045778ee90012002c0ed81b3006e334c01d809f139a28c451f833b02a500ee09f923c806f000477481db00062bbc00481b3001600dc91e878d05422cec4f18b390a32145c0734037836603b48a34033801a002c0198c8111922ccc01b8c7280670004005827f1dd200243078033117a231453688bf1186221c20897030f8500ce0008ee9165231dc005803701da287c20f8c6c806343dc08390e6804f18cc31a8026805f009c2b3800b04fe108c006908311ad009e000801f0016004c05e8095054a566c242805d004e002c070802f212200c401990f703ca3dba019ce39036634940cd8f151e2d00c6848942321cd00be000800b002611a40228a3c804f002c211889b01d6098c00688d70bce0b3c60381bd05023aac380401f8016186c30b808d187e007c070803b0c1a0f141e7889b1306235a00fc01f0bfe01aa00fc0010c4e18a42de860705a2023430b8c3f0016183424880190216124c07c83cf2b2e065c04e81750e81002e005801f0066009a005c053000200c4009800b0c06007c240802f02e603dc0bc8023003a0094692832503aa3a9c0e080e2805f0004018801f0026120400594210c06110c223843b006600fc03a830307a20c94343802f00f6019c39593ed10c61a8408b403f800200c400f801309025084223803f1a46021201fc0010902111c69180012842040c0d9803f11e2032c9288fc101e2497201fc05f0a3a04240908f6e8063007c0198031004f33dc01340318002004c240801f2746002ca108603088e10ec0298059005e00c418180091ee603dc05f810f010900c60298064805f349403881b88017002c00f803319ed002e00580278002004c00f8443057600242bb82550302028c043400b8002007c005804100122f42005c001003e004c24094211dd24e8c005401f8002004c24080730002004c2408033003e16fc2f8860315de00843188635088a141411881db03663d9c07d88628043013c017401f8002004c240860700420bfc0198635056a01b403083d100720bf415d804705ca003400481b3004e218c88396c300f60754031843d003e30fc00c808921ea41d493280791241009e0348abc8043000430380130902012c3188021060649d2010c0010026012c21c84810066011c03d840d0002023c00984810066011c010804d02e605ec06f8051065203d2010c08f0042003461f40218002004c2408367004e00843189529036e00cc02380a906ba0334222808f194600fc03e803100aa404c0749342806300642698031147900fe0848019007d012e000803300261204036805300960f44026404b8002014c03b80130c0e1204019804700ea0c0c1e8804b0146019434385370b96026a025d6c3009601ea03bc001002601b4240803300a601840b880770252114420c80f502d6014203bccab02d6046407a805080db5424063845080d3053c05580b11f75014e000801309021032023c617011a53dc0298c3f01ea1d02019c0010026120415e84cb00660b44023860300e6063c036840d00c30184066804d809a01a403b933e80d301a405580b11ff5013602680e50172047c7f7404d809a3fe40408ffe80ef4d3c089900c80d33fcc8c291fb01fe218c0f1928f2846491a030c3c10aae02e42c1405982360f02028c05100aa016403080ab02fe3e62030d337092e471a02cc0e5017203ca02ac05501ca02e47fb4055a01602ac99e4051828247240748188809f0494000404d81d203c499a40478002132c01986070b82114406d82bd144e063c183830b02ea08840b2403fa67a4dbc055900a8067000426582bd00661f34009848100e60f040208d23023500ce00080330c4a132c15e8013088e54bc5bd80828067000401f8013088e132c15e83031829002e019800b1fc100fe000801309023ba49d184cb057a1894223807315de00fc00580772bf205d4609400b8066002c984403f9fd23f840208032806f00042f680ed04b6004c23480d31da21a94380810d1a6e0a0a00dcee900010066af188f88017039498240058012000600580050001002e00c81af001a057c0c3800b0ae6068a005c60f030e002c0e486230e1a1a14169818d28c20924a958211027a067a005c0c900d2000602680d1009e002c01f80a1000212f40d4804702b50006068804f006e134c20a85e5023a013430780010436188c3e186451ebe022c377875d059609c42308467016e006a01bc03f0142047402781a7038a12f4b1b401b80a2188c3778271075e09ac07e80370622097c00d80ee80170034005811d009e049c095404f801a) (ReplayFast.packedGroup 5 0xac00890d7000e00dc2a091148057038400a80eb0056435a01ec1951fb900060378000800f001c4be403b800e27d201bc0070f3900ceb0280008063001c4ee402f800e1b2a016c0070b0d00ae0038a08804f1204000401f800e242200bc00705c500560038190801348e4000800d0012181c0d985c3002a15dc15b81230b35005600380150b0e40e200ac017002a3f8a00bd3a72471005600380011dc2015c00b91ef032204cc00f9095005a002477481db000600ac9628015004d00ae003800104ae0d5c0b681551701009e84a92c504661e2410381b32471007e003819102b205440ab89651701005e02b810518365424887401580ae4524a1192388027182c000400b850e001e0008013001611a40038015080600a200ac00b0056005c4c68001001600ac00b80091312005412d80071919005e0008015000e002c13f802b002611a41778848802b0004015800b0846001c13f801308d2544401440078002007c12a8009002a09ec9d3803700260ea45bc9441001600ac0708011000e43c487190ef007e146400b401f803e00340008037002600541d489a316f25104005802b01c2235c00380091afa06cc85a90f121de0c9c01a401f8002004c00a8b79001609fc015860f003e108c0048d7d1861007e3078001002600545bc800b04fe166c2b38dc4802b0cac005803d008a00a400080270056007c207800b04fe0052013c0330056009c00f85cf2d86002c0ed93cb04da029c01880a5005d00c6005802b01c200eca118030803f00040098033003e180c03d4045800200ccb61802b004e004c00f860305ee508c03d81db081e173cab782ab008a0004005827f005600560098469002a1bec36d801108650116005827f0056003412a878105424ef400a403d801601140148001001609fc01580e1007600340048255007a168c21190832ab10116005802b01c200ec0089090806f00dc000403f8366002c01580e11ce243dc46880d9107500ae0008009008a00ac005827f0092034c01f8c3080930004005804500560024150800d04fe10ac5ed96371b8a2bc2015c001001200ec019800b1afa00ac12a804907ea508c0c982f902f22432022c00b00520004004800d008a004c00f8469009a1be437d86c50db601440618091294e0cec47840518002002c13f801308d229b406e81d3067652aa026c12f04aa53cc02d805c8093000412a8d7d005600ec5b48160808b2304006800b04fe011459480490182159c2158bdb1b8901260008b29002611a430980b500020024005827f05423712022c01f018602440228001002611a40698ea50eb61bbc7598b28807728940228049009a))) (q (ReplayFast.packedGroup 3 0x240018005001e0004008801509a248ca00ac00d02ce005c01d836d00790046002800d0006004c1a78167088e218c00b803b14310006004800500262764000840d0021003e0018009000a09cc00781b31cc200ca008c3690085003e00481db1ecd002600193a700262de400494410c7a04cc03983a9246648d401a906c8007004c008802700e6006c0098011004e000c22384450041000e002800d003600440098027002a3e3443180470006210c01589d903660dac2bb802d012e023c22187a1003230fc0078039027a4262016c05d005a005c3a19109026a479a015c047002a3e347b388628023001400d801501c2) (q (ReplayFast.packedGroup 2 0x24542154005800203dc011801b03ba00941b7800d0b16035a001c005000203dca6880c5003a006c0ed81792a1205cc006814315d6218c52b800300625a6406789050596007a001c01b009e4bda000c01b0002004c013827f0052012c004800306022232001c003278e23ca004ccd31686000e0e380408003) (ReplayFast.packedGroup 1 0x580130006000407b816d2a1205ec013801b001a001400480d5017611fc00390d68013001400080f702da05e40bd801b001a4bd48f9802f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36524 : (runProg 6 (evenMask 217) (s36524,get4 s36524 0) p36524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h48 h64 h76 h79 h84 h90 h91 h102 h107 h112 h116 h117 h120 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4393 u48 48) u112 112),Z6868,(R u1 Z3 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5111 u84 84) u117 117),Z7469,(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2030,(R (R Z5632 u48 48) u112 112),Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6252,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z268,(R Z4783 u76 76),Z6973,Z268⟩,⟨(R Z1363 u28 28),Z5227,(R Z7593 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,(R (R Z5724 u102 102) u107 107),Z2282,Z2282⟩,⟨Z3378,(R Z6410 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z553,(R (R Z4900 u76 76) u117 117),Z7103,Z553⟩,⟨Z1646,(R Z5430 u91 91),(R Z7744 u28 28),Z1646⟩,⟨Z2596,(R (R (R Z5839 u48 48) u112 112) u117 117),Z2596,Z2596⟩,⟨Z3574,(R Z6596 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z758,(R Z5010 u102 102),Z7261,Z758⟩,⟨Z1826,Z5516,Z1826,Z1826⟩,⟨Z2839,Z6060,Z2839,Z2839⟩,⟨Z3782,Z6749,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4623 u48 48) u112 112),Z6889,(R u65 Z23 65)⟩,⟨Z1118,(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z7508 u18 18),Z1118⟩,⟨(R Z2131 u107 107),(R (R Z5659 u102 102) u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3191 62),Z6304,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4824 u76 76),Z7010,(R u7 Z336 7)⟩,⟨(R Z1472 u30 30),(R Z5260 u102 102),(R Z7630 u116 116),(R Z1472 u30 30)⟩,⟨Z2322,(R (R Z5748 u102 102) u117 117),Z2322,Z2322⟩,⟨Z3428,Z6446,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z629 79),(R Z4926 u102 102),Z7155,(R u79 Z629 79)⟩,⟨(R u65 Z1698 65),(R Z5453 u91 91),Z7771,(R u65 Z1698 65)⟩,⟨Z2637,Z5954,Z2637,Z2637⟩,⟨Z3633,(R Z6646 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5029 u48 48) u112 112),(R Z7285 u116 116),(R u65 Z847 65)⟩,⟨Z1846,(R Z5536 u102 102),Z1846,Z1846⟩,⟨(R u57 Z2940 57),Z6100,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3825,Z6782,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4739 u76 76),Z6910,(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5160 u84 84) u107 107),(R Z7532 u18 18),(R u7 Z1148 7)⟩,⟨Z2171,(R (R Z5680 u48 48) u112 112),Z2171,Z2171⟩,⟨(R Z3232 u64 64),(R Z6342 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112),Z7050,(R u65 Z422 65)⟩,⟨(R Z1547 u90 90),(R (R (R Z5278 u48 48) u107 107) u112 112),(R Z7690 u28 28),(R Z1547 u90 90)⟩,⟨(R u62 Z2365 62),Z5777,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,Z6508,Z3472,Z3472⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4959 u48 48) u91 91) u112 112),(R Z7202 u18 18),(R Z677 u30 30)⟩,⟨Z1740,(R Z5472 u91 91),(R Z7813 u116 116),Z1740⟩,⟨Z2670,Z5986,Z2670,Z2670⟩,⟨Z3675,Z6690,Z3675,Z3675⟩⟩,⟨⟨Z921,(R Z5053 u117 117),(R Z7358 u28 28),Z921⟩,⟨Z1877,(R Z5562 u117 117),Z1877,Z1877⟩,⟨(R u121 Z2956 121),Z6160,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3868,(R (R Z6804 u18 18) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4760 u76 76) u84 84),Z6937,Z162⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5188 u84 84) u117 117),(R (R Z7562 u18 18) u116 116),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2210,Z5700,Z2210,Z2210⟩,⟨Z3323,(R Z6374 u18 18),Z3323,Z3323⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z7080 u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨(R u79 Z1595 79),Z5302,Z7723,(R u79 Z1595 79)⟩,⟨(R u57 Z2509 57),(R (R Z5813 u107 107) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z6552 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z700,Z4983,Z7223,Z700⟩,⟨Z1790,(R (R (R Z5492 u48 48) u91 91) u112 112),(R Z7835 u116 116),Z1790⟩,⟨Z2740,Z6028,Z2740,Z2740⟩,⟨Z3719,Z6725,Z3719,Z3719⟩⟩,⟨⟨Z977,(R (R (R Z5091 u84 84) u91 91) u102 102),(R Z7421 u116 116),Z977⟩,⟨Z1933,(R (R Z5591 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u57 Z3022 57),Z6204,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4121 u84 84),(R Z6841 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4435 u107 107),Z6874,(R u1 Z7 1)⟩,⟨Z1079,(R (R (R Z5120 u48 48) u84 84) u112 112),Z7475,Z1079⟩,⟨(R (R Z2054 u48 48) u56 56),Z5638,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R Z3121 u116 116),Z6264,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4803 u76 76) u91 91),Z6986,(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5237,Z7601,(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z5730 u102 102),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3385,Z6418,Z3385,Z3385⟩⟩,⟨⟨Z561,(R Z4908 u84 84),(R Z7128 u28 28),Z561⟩,⟨(R Z1656 u128 128),(R Z5437 u91 91),(R (R Z7752 u28 28) u116 116),(R Z1656 u128 128)⟩,⟨(R Z2610 u116 116),(R (R Z5845 u48 48) u112 112),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3593,Z6610,Z3593,Z3593⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z5015,Z7272,(R (R Z780 u15 15) u48 48)⟩,⟨Z1830,(R Z5521 u102 102),Z1830,Z1830⟩,⟨(R u120 Z2856 120),Z6066,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3789,(R Z6754 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4651 u48 48) u112 112),Z6893,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1125,(R (R Z5143 u84 84) u102 102),(R Z7516 u18 18),Z1125⟩,⟨Z2147,Z5664,Z2147,Z2147⟩,⟨(R u126 Z3199 126),(R Z6312 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4830 u76 76),Z7023,(R u7 Z340 7)⟩,⟨Z1487,(R (R Z5264 u102 102) u117 117),(R Z7643 u28 28),Z1487⟩,⟨Z2330,(R (R (R Z5754 u48 48) u107 107) u112 112),Z2330,Z2330⟩,⟨Z3441,Z6460,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z637 79),Z4931,Z7167,(R u79 Z637 79)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5457 u48 48) u91 91) u102 102) u112 112),Z7782,(R u65 Z1704 65)⟩,⟨Z2652,Z5963,Z2652,Z2652⟩,⟨Z3642,Z6654,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5037 u48 48) u112 112),(R Z7293 u18 18),(R u65 Z854 65)⟩,⟨Z1853,Z5543,Z1853,Z1853⟩,⟨(R u57 Z2944 57),Z6112,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3837,Z6788,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4744 u48 48) u76 76) u112 112),(R Z6918 u18 18),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5168 u84 84) u117 117),(R Z7542 u18 18),Z1193⟩,⟨Z2180,Z5685,Z2180,Z2180⟩,⟨Z3254,(R Z6350 u18 18),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4858 u76 76) u102 102),(R Z7058 u28 28),(R u65 Z431 65)⟩,⟨Z1557,(R Z5283 u107 107),(R (R Z7695 u28 28) u116 116),Z1557⟩,⟨(R u126 Z2384 126),(R Z5785 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,Z6522,Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z4964 u91 91),(R Z7206 u18 18),Z683⟩,⟨Z1753,(R (R (R Z5477 u91 91) u107 107) u117 117),Z7820,Z1753⟩,⟨Z2680,Z5994,Z2680,Z2680⟩,⟨Z3690,(R Z6702 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z935,(R (R Z5062 u84 84) u102 102),(R Z7375 u116 116),Z935⟩,⟨Z1893,(R (R Z5567 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6175,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3876,Z6811,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4766 u76 76) u84 84),(R Z6946 u18 18),Z166⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5210 u91 91),(R Z7568 u28 28),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2242,(R (R (R Z5710 u48 48) u102 102) u112 112),Z2242,Z2242⟩,⟨Z3333,(R Z6384 u18 18),Z3333,Z3333⟩⟩,⟨⟨Z493,(R Z4877 u76 76),(R (R Z7085 u18 18) u28 28),Z493⟩,⟨(R (R Z1627 u28 28) u30 30),Z5312,Z7729,(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),(R (R (R Z5819 u48 48) u112 112) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R Z6568 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z704,(R Z4991 u102 102),Z7232,Z704⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5498 u91 91),(R Z7840 u116 116),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 Z2777 62),Z6036,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3735,Z6731,Z3735,Z3735⟩⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R (R (R (R Z5095 u48 48) u84 84) u91 91) u112 112),(R Z7445 u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1949,(R Z5603 u102 102),Z1949,Z1949⟩,⟨(R u57 Z3032 57),Z6216,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4227 u48 48) u112 112),(R (R Z6846 u28 28) u116 116),(R (R Z4227 u48 48) u112 112),(R (R Z4227 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4515 u102 102),(R Z6879 u116 116),(R u1 Z13 1)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5128 u84 84),(R Z7486 u116 116),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u57 Z2086 57),(R Z5649 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6284,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4808 u76 76) u91 91),(R Z6994 u28 28),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5249 u107 107),Z7612,(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2299,(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117),Z2299,Z2299⟩,⟨Z3412,Z6426,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4913 u84 84),(R Z7133 u28 28),Z599⟩,⟨(R u1 Z1666 1),(R Z5442 u91 91),(R Z7756 u28 28),(R u1 Z1666 1)⟩,⟨Z2616,(R (R Z5852 u48 48) u112 112),Z2616,Z2616⟩,⟨Z3609,(R Z6622 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z5020,(R Z7276 u116 116),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1834,(R (R Z5525 u48 48) u112 112),Z1834,Z1834⟩,⟨(R u120 Z2914 120),Z6078,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3800,(R Z6762 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4667 u48 48) u112 112),Z6897,(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R Z5148 u84 84) u107 107),(R (R Z7522 u18 18) u28 28),(R u7 Z1132 7)⟩,⟨(R Z2157 u58 58),(R Z5668 u117 117),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3207 126),Z6320,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4839 u76 76),Z7037,(R u7 Z344 7)⟩,⟨Z1498,Z5269,Z7654,Z1498⟩,⟨Z2344,(R Z5764 u117 117),Z2344,Z2344⟩,⟨Z3447,Z6476,Z3447,Z3447⟩⟩,⟨⟨(R Z650 u69 69),Z4936,(R Z7188 u18 18),(R Z650 u69 69)⟩,⟨Z1723,(R (R Z5462 u91 91) u102 102),Z7798,Z1723⟩,⟨(R Z2660 u116 116),Z5970,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3649,Z6664,Z3649,Z3649⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5042,Z7300,(R (R Z911 u84 84) u90 90)⟩,⟨Z1862,(R Z5551 u107 107),Z1862,Z1862⟩,⟨(R (R u57 Z2948 57) u58 58),Z6124,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3858,(R Z6793 u18 18),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4750 u76 76),Z6923,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5173 u48 48) u84 84) u112 112),(R (R Z7550 u18 18) u116 116),(R Z1207 u56 56)⟩,⟨Z2187,(R (R (R Z5689 u48 48) u112 112) u117 117),Z2187,Z2187⟩,⟨(R Z3259 u128 128),(R Z6358 u18 18),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4862 u76 76),(R Z7068 u18 18),(R u26 Z454 26)⟩,⟨Z1568,Z5290,Z7707,Z1568⟩,⟨Z2412,(R (R (R Z5796 u48 48) u107 107) u112 112),Z2412,Z2412⟩,⟨Z3515,Z6532,Z3515,Z3515⟩⟩,⟨⟨Z689,Z4969,(R Z7210 u18 18),Z689⟩,⟨(R Z1760 u102 102),(R Z5482 u91 91),Z7826,(R Z1760 u102 102)⟩,⟨(R Z2687 u56 56),Z6004,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3707,(R Z6712 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z942,(R (R (R Z5066 u48 48) u84 84) u112 112),(R Z7398 u18 18),Z942⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5573 u117 117),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2964 121),Z6188,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3880,Z6817,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4773 u76 76) u102 102),(R Z6953 u18 18),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5214 u91 91),Z7583,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,(R Z5715 u102 102),Z2250,Z2250⟩,⟨Z3352,(R (R Z6395 u18 18) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4883 u48 48) u76 76) u112 112),(R Z7090 u18 18),(R Z515 u15 15)⟩,⟨Z1633,(R Z5421 u91 91),(R Z7736 u28 28),Z1633⟩,⟨Z2560,Z5826,Z2560,Z2560⟩,⟨Z3550,Z6576,Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4998 u117 117),Z7242,(R u79 (R u71 Z740 71) 79)⟩,⟨Z1818,(R (R Z5504 u91 91) u117 117),(R Z7849 u116 116),Z1818⟩,⟨(R u62 Z2790 62),Z6044,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3741,Z6735,Z3741,Z3741⟩⟩,⟨⟨Z1038,(R (R Z5100 u84 84) u91 91),(R Z7449 u28 28),Z1038⟩,⟨(R u7 Z1986 7),Z5611,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z6226 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4339 u91 91),Z6857,(R Z4339 u91 91),(R Z4339 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4567,Z6885,(R u1 Z17 1)⟩,⟨Z1108,(R Z5133 u84 84),(R Z7494 u18 18),Z1108⟩,⟨(R u121 Z2117 121),(R Z5655 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6296 u18 18),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4814 u76 76),(R Z6998 u28 28),(R u7 Z309 7)⟩,⟨Z1464,(R Z5254 u117 117),Z7619,Z1464⟩,⟨Z2313,(R (R Z5739 u102 102) u117 117),Z2313,Z2313⟩,⟨Z3422,Z6436,Z3422,Z3422⟩⟩,⟨⟨(R Z623 u15 15),(R Z4919 u84 84),Z7147,(R Z623 u15 15)⟩,⟨(R u65 Z1689 65),(R (R (R Z5447 u48 48) u91 91) u112 112),(R Z7763 u28 28),(R u65 Z1689 65)⟩,⟨Z2623,(R Z5859 u117 117),Z2623,Z2623⟩,⟨Z3615,Z6634,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z830 1),(R Z5024 u107 107),Z7280,(R u1 Z830 1)⟩,⟨Z1838,Z5530,Z1838,Z1838⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6092,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3806,Z6774,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4733 u76 76) u84 84),Z6901,(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z5155 u84 84),(R (R Z7526 u18 18) u28 28),(R u7 Z1141 7)⟩,⟨Z2163,(R (R (R Z5673 u48 48) u107 107) u112 112),Z2163,Z2163⟩,⟨Z3211,Z6332,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4845 u76 76) u117 117),Z7042,(R u1 Z398 1)⟩,⟨(R u126 Z1536 126),(R Z5273 u117 117),Z7674,(R u126 Z1536 126)⟩,⟨Z2348,(R (R Z5772 u48 48) u112 112),Z2348,Z2348⟩,⟨Z3458,Z6492,Z3458,Z3458⟩⟩,⟨⟨Z656,(R (R Z4955 u91 91) u102 102),Z7195,Z656⟩,⟨Z1727,(R Z5467 u91 91),(R Z7806 u116 116),Z1727⟩,⟨(R Z2664 u116 116),Z5978,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3663,Z6672,Z3663,Z3663⟩⟩,⟨⟨(R Z915 u90 90),(R Z5047 u117 117),Z7337,(R Z915 u90 90)⟩,⟨(R Z1869 u116 116),(R Z5558 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2952 121),Z6136,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3862,(R Z6798 u18 18),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4756 u76 76) u84 84),(R Z6930 u116 116),Z158⟩,⟨Z1235,(R Z5178 u84 84),(R Z7554 u18 18),Z1235⟩,⟨Z2196,(R Z5694 u117 117),Z2196,Z2196⟩,⟨Z3319,(R (R Z6364 u18 18) u28 28),Z3319,Z3319⟩⟩,⟨⟨Z473,(R (R Z4868 u76 76) u107 107),Z7073,Z473⟩,⟨(R Z1579 u15 15),(R (R Z5296 u48 48) u112 112),Z7717,(R Z1579 u15 15)⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R (R Z5801 u48 48) u107 107) u112 112),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3522,(R Z6544 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z693,(R Z4975 u117 117),(R Z7217 u28 28),Z693⟩,⟨Z1765,(R Z5487 u91 91),(R Z7830 u116 116),Z1765⟩,⟨Z2723,Z6016,Z2723,Z2723⟩,⟨Z3713,(R Z6717 u18 18),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5072 u84 84),Z7412,(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5582 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3018,(R Z6196 u28 28),Z3018,Z3018⟩,⟨Z3886,Z6835,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4777 u48 48) u76 76) u112 112),Z6960,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z5221 u91 91),(R Z7589 u28 28),Z1358⟩,⟨Z2257,(R (R Z5719 u102 102) u107 107),Z2257,Z2257⟩,⟨Z3359,Z6402,Z3359,Z3359⟩⟩,⟨⟨Z547,(R (R (R Z4888 u48 48) u76 76) u112 112),Z7096,Z547⟩,⟨Z1638,(R Z5425 u91 91),(R Z7740 u28 28),Z1638⟩,⟨(R (R Z2584 u18 18) u58 58),(R Z5833 u117 117),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3568,Z6588,Z3568,Z3568⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5005 u48 48) u102 102) u112 112),(R Z7248 u28 28),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1822,(R Z5512 u107 107),Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6050,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3775,Z6742,Z3775,Z3775⟩⟩,⟨⟨Z1049,(R (R Z5104 u84 84) u102 102),Z7462,Z1049⟩,⟨(R u7 Z1993 7),Z5626,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3079,(R Z6240 u18 18),Z3079,Z3079⟩,⟨(R Z4379 u102 102),(R Z6861 u116 116),(R Z4379 u102 102),(R Z4379 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4395 u48 48) u112 112),Z6869,(R u1 Z4 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5113 u84 84),(R Z7472 u116 116),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2043,(R (R Z5633 u48 48) u112 112),Z2043,Z2043⟩,⟨Z3107,(R Z6256 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z269,(R (R Z4799 u76 76) u91 91),Z6975,Z269⟩,⟨(R Z1364 u28 28),(R (R Z5228 u48 48) u112 112),(R Z7594 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R (R Z5725 u48 48) u102 102) u112 112),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3380,(R Z6412 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z555,(R Z4904 u84 84),(R Z7105 u116 116),Z555⟩,⟨Z1649,(R Z5433 u91 91),(R (R Z7746 u28 28) u116 116),Z1649⟩,⟨Z2605,(R (R Z5841 u48 48) u112 112),Z2605,Z2605⟩,⟨Z3575,Z6600,Z3575,Z3575⟩⟩,⟨⟨Z770,(R Z5011 u102 102),Z7266,Z770⟩,⟨Z1827,(R Z5517 u117 117),Z1827,Z1827⟩,⟨Z2842,(R Z6062 u28 28),Z2842,Z2842⟩,⟨Z3783,(R Z6750 u18 18),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4627,Z6890,(R u65 Z31 65)⟩,⟨Z1121,(R (R Z5140 u84 84) u102 102),(R (R Z7510 u18 18) u116 116),Z1121⟩,⟨Z2136,(R Z5661 u102 102),Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6306,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4825 u76 76),Z7016,(R u7 Z337 7)⟩,⟨Z1476,(R (R (R Z5261 u48 48) u102 102) u112 112),Z7631,Z1476⟩,⟨Z2323,(R (R Z5749 u102 102) u117 117),Z2323,Z2323⟩,⟨Z3430,Z6448,Z3430,Z3430⟩⟩,⟨⟨Z631,Z4927,(R Z7156 u116 116),Z631⟩,⟨(R u65 Z1700 65),(R (R Z5454 u91 91) u102 102),Z7776,(R u65 Z1700 65)⟩,⟨Z2638,Z5956,Z2638,Z2638⟩,⟨Z3635,(R Z6648 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R Z5032 u117 117),Z7286,(R u65 Z849 65)⟩,⟨Z1848,(R Z5537 u102 102),Z1848,Z1848⟩,⟨(R u57 Z2941 57),Z6102,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3830,(R Z6783 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4740 u76 76) u102 102),Z6911,(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R Z5163 u84 84) u107 107),(R Z7536 u18 18),(R u7 Z1149 7)⟩,⟨Z2173,Z5681,Z2173,Z2173⟩,⟨(R Z3233 u64 64),(R Z6344 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4853 u76 76) u102 102),(R Z7051 u116 116),(R u65 Z424 65)⟩,⟨Z1553,(R Z5279 u107 107),(R Z7691 u28 28),Z1553⟩,⟨(R u62 Z2367 62),Z5778,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3498,Z6510,Z3498,Z3498⟩⟩,⟨⟨(R Z678 u30 30),(R Z4960 u91 91),(R Z7203 u18 18),(R Z678 u30 30)⟩,⟨Z1741,(R (R (R (R Z5474 u48 48) u91 91) u107 107) u112 112),(R Z7815 u116 116),Z1741⟩,⟨Z2674,Z5988,Z2674,Z2674⟩,⟨Z3677,Z6692,Z3677,Z3677⟩⟩,⟨⟨Z922,Z5056,(R Z7359 u28 28),Z922⟩,⟨Z1879,Z5564,Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z6168,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3873,(R Z6805 u18 18),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z6939,Z163⟩,⟨(R u57 Z1248 57),(R (R Z5189 u84 84) u117 117),(R Z7563 u18 18),(R u57 Z1248 57)⟩,⟨Z2212,(R Z5703 u117 117),Z2212,Z2212⟩,⟨Z3325,(R Z6376 u18 18),Z3325,Z3325⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4874 u76 76) u107 107),(R Z7082 u18 18),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z5303 u117 117),(R Z7725 u116 116),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u57 Z2512 57),(R Z5816 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,(R Z6554 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z701,(R (R Z4984 u48 48) u112 112),(R Z7225 u116 116),Z701⟩,⟨Z1791,(R (R (R Z5493 u48 48) u91 91) u112 112),Z7836,Z1791⟩,⟨Z2741,Z6030,Z2741,Z2741⟩,⟨Z3722,Z6726,Z3722,Z3722⟩⟩,⟨⟨Z980,(R (R Z5092 u84 84) u91 91),(R Z7434 u28 28),Z980⟩,⟨Z1937,Z5597,Z1937,Z1937⟩,⟨(R u57 Z3029 57),Z6208,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4123 u84 84),(R Z6843 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4443 u48 48) u112 112),Z6875,(R u1 Z9 1)⟩,⟨Z1080,(R Z5121 u84 84),Z7479,Z1080⟩,⟨(R (R Z2055 u48 48) u56 56),Z5642,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6268,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z6990 u116 116),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5241,Z7602,(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5731 u102 102),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3386,Z6420,Z3386,Z3386⟩⟩,⟨⟨Z564,(R Z4909 u84 84),(R Z7129 u28 28),Z564⟩,⟨(R Z1658 u128 128),(R Z5438 u91 91),(R Z7753 u28 28),(R Z1658 u128 128)⟩,⟨Z2611,(R (R Z5846 u48 48) u112 112),Z2611,Z2611⟩,⟨Z3595,Z6614,Z3595,Z3595⟩⟩,⟨⟨(R (R Z782 u15 15) u48 48),Z5016,Z7273,(R (R Z782 u15 15) u48 48)⟩,⟨Z1831,Z5522,Z1831,Z1831⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6068,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3793,Z6757,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4655 u48 48) u112 112),Z6894,Z35⟩,⟨Z1126,(R (R (R Z5144 u84 84) u102 102) u117 117),(R Z7518 u18 18),Z1126⟩,⟨Z2149,(R (R Z5665 u48 48) u112 112),Z2149,Z2149⟩,⟨(R u126 Z3204 126),Z6314,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4833 u76 76),Z7024,(R u7 Z341 7)⟩,⟨Z1495,(R Z5266 u102 102),(R Z7645 u28 28),Z1495⟩,⟨Z2336,(R Z5755 u107 107),Z2336,Z2336⟩,⟨Z3443,Z6464,Z3443,Z3443⟩⟩,⟨⟨(R u79 Z638 79),Z4932,(R Z7168 u116 116),(R u79 Z638 79)⟩,⟨Z1712,(R (R Z5458 u91 91) u102 102),Z7783,Z1712⟩,⟨Z2656,Z5964,Z2656,Z2656⟩,⟨Z3644,Z6656,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5038 u48 48) u112 112) u117 117),Z7294,(R u65 Z856 65)⟩,⟨Z1855,(R (R Z5544 u48 48) u112 112),Z1855,Z1855⟩,⟨(R u57 Z2945 57),(R Z6115 u18 18),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3839,Z6789,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4745 u76 76),Z6919,(R u65 Z71 65)⟩,⟨Z1203,(R Z5170 u84 84),(R Z7543 u18 18),Z1203⟩,⟨Z2183,Z5686,Z2183,Z2183⟩,⟨Z3255,(R Z6352 u18 18),Z3255,Z3255⟩⟩,⟨⟨Z436,(R (R Z4859 u76 76) u107 107),Z7059,Z436⟩,⟨Z1560,(R Z5284 u107 107),Z7698,Z1560⟩,⟨(R u126 Z2393 126),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z6524,Z3506,Z3506⟩⟩,⟨⟨Z685,(R Z4965 u91 91),(R Z7207 u18 18),Z685⟩,⟨Z1754,(R (R Z5479 u91 91) u107 107),Z7822,Z1754⟩,⟨Z2681,Z5996,Z2681,Z2681⟩,⟨Z3691,(R Z6704 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z938,(R Z5063 u84 84),Z7377,Z938⟩,⟨Z1894,(R (R Z5570 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6176,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3877,Z6814,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4769 u76 76) u91 91),(R Z6948 u18 18),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R Z5211 u91 91) u102 102),Z7572,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z5711 u102 102),Z2244,Z2244⟩,⟨Z3337,(R Z6386 u18 18),Z3337,Z3337⟩⟩,⟨⟨Z497,(R Z4878 u76 76),(R Z7086 u18 18),Z497⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5418 u91 91),(R Z7733 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5821 u48 48) u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z6570,Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4992,Z7233,(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5499 u91 91) u117 117),(R Z7844 u116 116),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u62 Z2780 62),Z6038,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3737,Z6732,Z3737,Z3737⟩⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R (R Z5096 u84 84) u91 91),(R Z7446 u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1950,(R Z5606 u102 102),Z1950,Z1950⟩,⟨(R u57 Z3033 57),Z6218,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4231,Z6853,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4523 u102 102),(R Z6881 u116 116),(R u1 Z14 1)⟩,⟨Z1103,(R Z5130 u84 84),(R Z7490 u18 18),Z1103⟩,⟨(R u57 Z2089 57),Z5652,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6288 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4809 u76 76) u91 91) u117 117),(R Z6995 u28 28),(R u7 Z302 7)⟩,⟨Z1447,Z5250,Z7614,Z1447⟩,⟨Z2304,(R (R (R Z5736 u48 48) u102 102) u112 112),Z2304,Z2304⟩,⟨Z3413,Z6428,Z3413,Z3413⟩⟩,⟨⟨Z609,(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z7134 u28 28),Z609⟩,⟨(R u1 Z1672 1),(R (R Z5443 u91 91) u102 102),(R (R Z7757 u28 28) u116 116),(R u1 Z1672 1)⟩,⟨Z2618,(R Z5853 u117 117),Z2618,Z2618⟩,⟨Z3610,Z6626,Z3610,Z3610⟩⟩,⟨⟨Z811,(R Z5021 u107 107),Z7277,Z811⟩,⟨Z1835,Z5526,Z1835,Z1835⟩,⟨(R u120 Z2920 120),Z6080,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3801,Z6764,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4669 u48 48) u112 112),Z6898,(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5150 u48 48) u84 84) u112 112),(R (R Z7523 u18 18) u28 28),(R u7 Z1135 7)⟩,⟨(R Z2159 u58 58),Z5670,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3208 126),Z6324,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,(R (R Z4840 u76 76) u107 107),Z7038,Z387⟩,⟨Z1499,(R (R Z5270 u48 48) u112 112),Z7659,Z1499⟩,⟨Z2345,(R (R Z5768 u48 48) u112 112),Z2345,Z2345⟩,⟨Z3452,Z6480,Z3452,Z3452⟩⟩,⟨⟨Z652,(R Z4952 u91 91),Z7189,Z652⟩,⟨Z1724,(R (R Z5463 u91 91) u102 102),Z7799,Z1724⟩,⟨(R Z2661 u116 116),Z5972,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3651,(R Z6666 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5043 u117 117),Z7301,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1865 u116 116),(R (R (R Z5552 u48 48) u107 107) u112 112),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2949 121),Z6126,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3859,(R Z6794 u18 18),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4751 u76 76) u84 84),Z6925,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1208 u56 56),(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),(R Z7551 u18 18),(R Z1208 u56 56)⟩,⟨Z2188,(R (R Z5691 u48 48) u112 112),Z2188,Z2188⟩,⟨(R Z3260 u128 128),(R Z6360 u18 18),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4863 u76 76),Z7069,(R u26 Z456 26)⟩,⟨(R Z1574 u15 15),(R (R Z5292 u48 48) u112 112),Z7712,(R Z1574 u15 15)⟩,⟨Z2413,(R (R (R Z5797 u48 48) u107 107) u112 112),Z2413,Z2413⟩,⟨Z3517,(R Z6534 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z690,(R Z4970 u107 107),(R Z7211 u18 18),Z690⟩,⟨(R Z1761 u102 102),(R Z5483 u91 91),Z7827,(R Z1761 u102 102)⟩,⟨(R Z2691 u56 56),Z6008,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3708,Z6713,Z3708,Z3708⟩⟩,⟨⟨Z943,(R Z5067 u84 84),(R Z7403 u18 18),Z943⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5576,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6190,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3881,Z6818,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4774 u76 76),(R Z6955 u18 18),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1352,(R Z5216 u91 91),Z7584,Z1352⟩,⟨Z2251,(R Z5716 u102 102),Z2251,Z2251⟩,⟨Z3353,(R (R Z6396 u18 18) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4884 u48 48) u76 76) u112 112),(R Z7091 u18 18),(R Z518 u15 15)⟩,⟨Z1634,(R (R Z5422 u91 91) u107 107),(R Z7737 u28 28),Z1634⟩,⟨Z2572,(R Z5828 u117 117),Z2572,Z2572⟩,⟨Z3563,Z6580,Z3563,Z3563⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5001,Z7243,(R u79 (R u71 Z742 71) 79)⟩,⟨Z1819,(R (R Z5505 u91 91) u117 117),(R Z7852 u116 116),Z1819⟩,⟨(R u62 Z2792 62),(R Z6046 u18 18),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3754,Z6737,Z3754,Z3754⟩⟩,⟨⟨Z1044,(R (R Z5101 u84 84) u91 91),(R Z7450 u28 28),Z1044⟩,⟨(R u7 Z1987 7),(R Z5617 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),(R Z6228 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R (R Z4343 u48 48) u91 91) u112 112),Z6858,(R (R (R Z4343 u48 48) u91 91) u112 112),(R (R (R Z4343 u48 48) u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4587,Z6886,(R u1 Z18 1)⟩,⟨Z1112,(R Z5136 u84 84),(R Z7497 u18 18),Z1112⟩,⟨(R u121 Z2119 121),(R (R (R Z5656 u48 48) u102 102) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6298,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4816 u76 76),(R (R Z6999 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R Z1469 u30 30),Z5256,Z7627,(R Z1469 u30 30)⟩,⟨Z2316,(R Z5741 u102 102),Z2316,Z2316⟩,⟨Z3424,Z6440,Z3424,Z3424⟩⟩,⟨⟨(R Z625 u15 15),(R Z4920 u84 84),Z7152,(R Z625 u15 15)⟩,⟨(R u65 Z1692 65),(R Z5448 u91 91),(R (R Z7764 u28 28) u116 116),(R u65 Z1692 65)⟩,⟨Z2632,(R Z5864 u117 117),Z2632,Z2632⟩,⟨Z3616,Z6636,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5025 u107 107) u117 117),(R Z7281 u116 116),(R u65 Z840 65)⟩,⟨Z1842,Z5531,Z1842,Z1842⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z6094 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨Z3821,(R Z6777 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4734 u76 76),(R Z6903 u18 18),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z5157 u84 84) u107 107),(R (R Z7527 u18 18) u28 28),(R u7 Z1143 7)⟩,⟨Z2164,(R Z5674 u107 107),Z2164,Z2164⟩,⟨Z3228,Z6334,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z415 65),(R Z4847 u76 76),(R Z7043 u28 28),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),Z5275,(R Z7676 u116 116),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),(R (R Z5773 u48 48) u112 112),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,Z6498,Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z4956 u91 91),Z7197,Z657⟩,⟨Z1729,(R Z5468 u91 91),Z7808,Z1729⟩,⟨Z2665,Z5980,Z2665,Z2665⟩,⟨Z3668,Z6674,Z3668,Z3668⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5049,Z7346,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1870 u116 116),(R (R Z5559 u48 48) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2953 121),Z6138,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3863,(R Z6799 u18 18),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4757 u76 76) u84 84) u102 102),(R Z6932 u18 18),Z159⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5179 u84 84) u117 117),(R Z7558 u18 18),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2198,Z5696,Z2198,Z2198⟩,⟨Z3320,(R Z6368 u18 18),Z3320,Z3320⟩⟩,⟨⟨Z484,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),Z7075,Z484⟩,⟨(R u79 Z1582 79),(R (R Z5297 u48 48) u112 112),Z7718,(R u79 Z1582 79)⟩,⟨(R u79 Z2443 79),(R (R Z5803 u107 107) u117 117),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3524,(R Z6546 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z695,Z4977,Z7220,Z695⟩,⟨Z1773,(R (R (R Z5488 u48 48) u91 91) u112 112),Z7831,Z1773⟩,⟨Z2731,Z6020,Z2731,Z2731⟩,⟨Z3715,Z6718,Z3715,Z3715⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R Z5088 u84 84) u91 91),(R Z7413 u28 28),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1925,(R Z5583 u117 117),Z1925,Z1925⟩,⟨(R u57 Z3019 57),Z6198,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4023 u48 48) u76 76) u112 112),Z6836,(R (R (R Z4023 u48 48) u76 76) u112 112),(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4778 u76 76),(R Z6961 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1359,Z5222,(R Z7590 u28 28),Z1359⟩,⟨Z2258,(R (R Z5720 u102 102) u107 107),Z2258,Z2258⟩,⟨Z3372,Z6404,Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z4893 u76 76),(R Z7097 u28 28),Z548⟩,⟨Z1640,(R Z5426 u91 91),(R Z7741 u28 28),Z1640⟩,⟨(R (R Z2585 u18 18) u58 58),(R Z5834 u117 117),(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3569,Z6590,Z3569,Z3569⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5006 u102 102),(R Z7252 u28 28),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1823,Z5513,Z1823,Z1823⟩,⟨Z2825,Z6052,Z2825,Z2825⟩,⟨Z3776,Z6743,Z3776,Z3776⟩⟩,⟨⟨Z1054,(R Z5107 u84 84),Z7463,Z1054⟩,⟨(R u7 Z1995 7),Z5627,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6244,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨Z4383,Z6864,Z4383,Z4383⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4399,Z6870,(R u1 Z5 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5114 u84 84),Z7473,(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2052 u48 48),(R (R Z5636 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6260,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4800 u76 76) u91 91),Z6976,Z270⟩,⟨(R Z1365 u28 28),Z5229,(R (R Z7595 u28 28) u116 116),(R Z1365 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z5726 u102 102),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3382,Z6414,Z3382,Z3382⟩⟩,⟨⟨Z557,(R (R Z4906 u84 84) u91 91),Z7124,Z557⟩,⟨(R Z1654 u128 128),(R Z5435 u91 91),(R Z7749 u28 28),(R Z1654 u128 128)⟩,⟨(R Z2607 u116 116),(R (R Z5842 u48 48) u112 112),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3589,Z6602,Z3589,Z3589⟩⟩,⟨⟨Z775,Z5013,Z7267,Z775⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R Z2848 u56 56),(R Z6063 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3784,Z6751,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4633 u117 117),(R Z6891 u28 28),(R u65 Z32 65)⟩,⟨Z1123,(R (R (R (R Z5141 u48 48) u84 84) u102 102) u112 112),(R (R Z7512 u18 18) u28 28),Z1123⟩,⟨Z2140,(R Z5662 u102 102),Z2140,Z2140⟩,⟨(R u126 Z3197 126),Z6308,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4828 u76 76),Z7018,(R u7 Z338 7)⟩,⟨Z1484,(R Z5262 u102 102),Z7636,Z1484⟩,⟨Z2326,(R Z5752 u102 102),Z2326,Z2326⟩,⟨Z3433,Z6452,Z3433,Z3433⟩⟩,⟨⟨Z632,(R Z4928 u107 107),Z7158,Z632⟩,⟨(R u65 Z1701 65),(R (R (R Z5455 u91 91) u102 102) u107 107),Z7777,(R u65 Z1701 65)⟩,⟨Z2639,Z5960,Z2639,Z2639⟩,⟨Z3637,Z6650,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z851 65),Z5034,(R Z7288 u116 116),(R u65 Z851 65)⟩,⟨Z1849,(R (R Z5538 u102 102) u117 117),Z1849,Z1849⟩,⟨(R u57 Z2942 57),Z6104,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3833,Z6785,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4742 u76 76) u107 107),Z6912,(R u65 Z68 65)⟩,⟨Z1182,(R (R (R Z5165 u48 48) u84 84) u112 112),(R (R Z7537 u18 18) u116 116),Z1182⟩,⟨Z2175,Z5682,Z2175,Z2175⟩,⟨(R Z3234 u64 64),Z6346,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4854 u76 76) u102 102),(R Z7054 u18 18),(R u65 Z427 65)⟩,⟨Z1554,(R Z5280 u107 107),(R Z7692 u28 28),Z1554⟩,⟨(R u62 Z2368 62),(R Z5779 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3501,Z6512,Z3501,Z3501⟩⟩,⟨⟨Z679,(R Z4961 u91 91),(R Z7204 u18 18),Z679⟩,⟨Z1746,(R (R Z5475 u91 91) u107 107),Z7818,Z1746⟩,⟨Z2675,(R Z5990 u28 28),Z2675,Z2675⟩,⟨Z3679,(R Z6694 u116 116),Z3679,Z3679⟩⟩,⟨⟨Z924,(R (R Z5058 u84 84) u91 91),Z7364,Z924⟩,⟨Z1885,Z5565,Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z6172,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3874,(R Z6808 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4762 u76 76) u84 84),Z6940,Z164⟩,⟨(R u121 Z1279 121),(R Z5192 u84 84),(R (R Z7564 u18 18) u116 116),(R u121 Z1279 121)⟩,⟨Z2213,(R Z5704 u117 117),Z2213,Z2213⟩,⟨Z3326,(R Z6378 u18 18),Z3326,Z3326⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4875 u76 76) u107 107),(R Z7083 u18 18),(R Z491 u90 90)⟩,⟨Z1606,(R Z5308 u117 117),Z7726,Z1606⟩,⟨(R u57 Z2518 57),(R (R Z5817 u48 48) u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R Z6560 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z702,Z4985,Z7226,Z702⟩,⟨Z1794,(R Z5494 u91 91),Z7837,Z1794⟩,⟨Z2744,Z6031,Z2744,Z2744⟩,⟨Z3725,Z6727,Z3725,Z3725⟩⟩,⟨⟨Z989,(R (R (R Z5093 u84 84) u91 91) u107 107),(R Z7442 u116 116),Z989⟩,⟨Z1945,(R Z5598 u102 102),Z1945,Z1945⟩,⟨(R u57 Z3030 57),Z6212,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R (R Z4163 u48 48) u84 84) u112 112),(R Z6844 u28 28),(R (R (R Z4163 u48 48) u84 84) u112 112),(R (R (R Z4163 u48 48) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4467,(R Z6876 u116 116),(R u1 Z10 1)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5126 u84 84),(R Z7481 u116 116),(R (R Z1098 u18 18) u30 30)⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z5646,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,⟨Z3124,Z6272,Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R (R Z4806 u48 48) u76 76) u91 91) u112 112),(R Z6992 u28 28),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5245,(R Z7603 u116 116),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2295,(R (R (R Z5732 u48 48) u102 102) u112 112),Z2295,Z2295⟩,⟨Z3388,Z6422,Z3388,Z3388⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4910 u84 84) u102 102),(R Z7130 u28 28),(R Z569 u28 28)⟩,⟨Z1659,(R (R Z5439 u91 91) u117 117),(R Z7754 u28 28),Z1659⟩,⟨(R Z2612 u116 116),(R (R (R Z5848 u48 48) u112 112) u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3596,Z6618,Z3596,Z3596⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z5017 u117 117),Z7274,(R (R Z783 u15 15) u48 48)⟩,⟨Z1832,(R Z5523 u107 107),Z1832,Z1832⟩,⟨(R u120 Z2907 120),Z6070,(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3795,Z6759,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4659 u48 48) u112 112) u117 117),Z6895,(R u1 Z36 1)⟩,⟨Z1127,(R (R Z5146 u84 84) u102 102),(R (R Z7520 u18 18) u116 116),Z1127⟩,⟨Z2151,Z5666,Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z6316,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4837 u76 76),(R Z7025 u116 116),(R u7 Z342 7)⟩,⟨Z1496,(R Z5267 u102 102),(R Z7648 u28 28),Z1496⟩,⟨Z2339,(R Z5759 u107 107),Z2339,Z2339⟩,⟨Z3445,Z6468,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z641 79),(R Z4933 u117 117),Z7169,(R u79 Z641 79)⟩,⟨Z1713,(R (R Z5459 u91 91) u102 102),Z7787,Z1713⟩,⟨Z2657,Z5966,Z2657,Z2657⟩,⟨Z3645,Z6658,Z3645,Z3645⟩⟩,⟨⟨Z897,(R (R Z5040 u48 48) u112 112),(R Z7297 u28 28),Z897⟩,⟨Z1857,Z5549,Z1857,Z1857⟩,⟨(R u57 Z2946 57),(R Z6116 u18 18),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3840,Z6790,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z87,(R Z4746 u76 76),Z6920,Z87⟩,⟨(R Z1205 u56 56),(R Z5171 u84 84),(R (R Z7544 u18 18) u116 116),(R Z1205 u56 56)⟩,⟨Z2185,(R (R Z5687 u48 48) u112 112),Z2185,Z2185⟩,⟨Z3256,(R Z6354 u18 18),Z3256,Z3256⟩⟩,⟨⟨Z440,(R Z4860 u76 76),Z7061,Z440⟩,⟨Z1564,(R (R Z5285 u48 48) u112 112),Z7701,Z1564⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z5792 u107 107) u117 117),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3509,(R Z6526 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z686,Z4967,(R Z7208 u18 18),Z686⟩,⟨Z1758,(R (R Z5480 u91 91) u107 107),Z7823,Z1758⟩,⟨Z2682,Z5998,Z2682,Z2682⟩,⟨Z3692,Z6708,Z3692,Z3692⟩⟩,⟨⟨Z940,(R (R Z5064 u84 84) u107 107),Z7378,Z940⟩,⟨Z1895,(R (R Z5571 u48 48) u112 112),Z1895,Z1895⟩,⟨(R u121 Z2962 121),(R Z6180 u18 18),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3878,Z6815,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4770 u76 76),(R (R Z6949 u18 18) u28 28),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5212 u91 91),(R Z7578 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,(R Z5712 u102 102),Z2245,Z2245⟩,⟨Z3341,(R Z6392 u18 18),Z3341,Z3341⟩⟩,⟨⟨Z503,(R Z4881 u76 76),(R Z7087 u18 18),Z503⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5419 u91 91),(R Z7734 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z5822 u48 48) u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z6572,Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4995 u48 48) u112 112),Z7234,(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5501 u91 91),Z7845,(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2781 62),Z6040,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3738,Z6733,Z3738,Z3738⟩⟩,⟨⟨Z1023,(R (R Z5097 u84 84) u91 91),(R Z7447 u28 28),Z1023⟩,⟨(R u7 Z1981 7),(R Z5608 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),Z6220,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4239 u117 117),(R Z6854 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4527 u48 48) u102 102) u112 112),(R Z6883 u116 116),(R u1 Z15 1)⟩,⟨Z1105,(R (R (R Z5131 u48 48) u84 84) u112 112),(R (R Z7491 u18 18) u28 28),Z1105⟩,⟨(R u57 Z2095 57),(R Z5653 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6292,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4812 u76 76) u91 91),(R Z6996 u28 28),(R u7 Z305 7)⟩,⟨Z1459,(R (R Z5251 u48 48) u112 112),Z7615,Z1459⟩,⟨Z2308,(R (R (R Z5737 u48 48) u102 102) u112 112),Z2308,Z2308⟩,⟨Z3415,Z6432,Z3415,Z3415⟩⟩,⟨⟨(R Z620 u15 15),(R Z4915 u84 84),(R (R Z7135 u28 28) u116 116),(R Z620 u15 15)⟩,⟨(R u1 Z1677 1),(R (R Z5445 u91 91) u107 107),(R Z7759 u28 28),(R u1 Z1677 1)⟩,⟨Z2619,Z5856,Z2619,Z2619⟩,⟨Z3613,Z6628,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5022 u48 48) u107 107) u112 112),Z7278,(R u1 Z823 1)⟩,⟨Z1836,Z5527,Z1836,Z1836⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6082,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3803,(R Z6769 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4671 u48 48) u112 112),(R Z6899 u116 116),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z5151 u84 84),(R (R Z7524 u18 18) u28 28),(R u7 Z1137 7)⟩,⟨(R Z2161 u58 58),Z5671,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3209 126),Z6326,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z7039 u18 18),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),Z5271,Z7669,(R u126 Z1530 126)⟩,⟨Z2346,(R (R Z5769 u48 48) u112 112),Z2346,Z2346⟩,⟨Z3454,Z6484,Z3454,Z3454⟩⟩,⟨⟨Z653,(R Z4953 u91 91),Z7191,Z653⟩,⟨Z1725,(R Z5465 u91 91),(R Z7801 u116 116),Z1725⟩,⟨(R Z2662 u116 116),(R Z5974 u18 18),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3654,(R Z6668 u116 116),Z3654,Z3654⟩⟩,⟨⟨(R Z913 u84 84),Z5045,Z7303,(R Z913 u84 84)⟩,⟨(R Z1867 u116 116),(R (R Z5555 u107 107) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2950 121),(R Z6130 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3860,(R Z6795 u18 18),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4753 u76 76) u84 84) u91 91),Z6926,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1223 120),(R (R (R Z5176 u48 48) u84 84) u112 112),(R Z7552 u18 18),(R u120 Z1223 120)⟩,⟨Z2191,(R (R Z5692 u48 48) u112 112),Z2191,Z2191⟩,⟨(R Z3261 u128 128),(R (R Z6362 u18 18) u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4866 u76 76),Z7071,(R u26 Z459 26)⟩,⟨(R Z1577 u15 15),(R (R Z5293 u48 48) u112 112),Z7713,(R Z1577 u15 15)⟩,⟨Z2415,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),Z2415,Z2415⟩,⟨Z3519,(R Z6536 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z691,Z4971,(R (R Z7213 u18 18) u116 116),Z691⟩,⟨(R Z1763 u102 102),(R (R Z5484 u91 91) u117 117),(R Z7828 u116 116),(R Z1763 u102 102)⟩,⟨(R Z2692 u56 56),Z6012,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3710,Z6715,Z3710,Z3710⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R Z5069 u84 84) u117 117),(R Z7407 u18 18),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5577 u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6192,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3882,(R Z6829 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4775 u76 76) u107 107),(R Z6956 u18 18),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1353,(R (R Z5218 u91 91) u117 117),Z7585,Z1353⟩,⟨Z2252,(R (R Z5717 u102 102) u107 107),Z2252,Z2252⟩,⟨Z3355,(R Z6398 u18 18),Z3355,Z3355⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R Z7092 u18 18),(R Z519 u15 15)⟩,⟨Z1635,(R Z5423 u91 91),(R Z7738 u28 28),Z1635⟩,⟨(R Z2581 u58 58),Z5830,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3564,Z6584,Z3564,Z3564⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5002 u102 102),Z7244,(R u79 (R u71 Z745 71) 79)⟩,⟨Z1820,(R Z5508 u91 91),Z1820,Z1820⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6047 u18 18),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3756,(R Z6738 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z1046,(R Z5102 u84 84),(R (R Z7451 u28 28) u116 116),Z1046⟩,⟨(R u7 Z1990 7),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6232,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R Z4367 u91 91),Z6859,(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z6887 u18 18),(R u65 Z21 65)⟩,⟨Z1113,(R Z5137 u84 84),(R (R Z7499 u18 18) u116 116),Z1113⟩,⟨(R u121 Z2126 121),(R Z5657 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z6300,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z4819 u48 48) u76 76) u112 112),Z7002,(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1470 u30 30),Z5257,(R Z7628 u116 116),(R Z1470 u30 30)⟩,⟨Z2318,(R Z5742 u102 102),Z2318,Z2318⟩,⟨Z3425,(R Z6442 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z626 79),(R Z4922 u91 91),Z7153,(R u79 Z626 79)⟩,⟨(R u65 Z1694 65),(R (R Z5450 u91 91) u117 117),(R Z7765 u28 28),(R u65 Z1694 65)⟩,⟨Z2634,(R Z5865 u117 117),Z2634,Z2634⟩,⟨Z3619,Z6638,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R Z5027 u107 107),Z7282,(R u65 Z843 65)⟩,⟨Z1843,(R Z5534 u102 102),Z1843,Z1843⟩,⟨(R u57 Z2938 57),(R Z6096 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3823,(R Z6779 u18 18),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4736 u76 76) u91 91),Z6905,(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R (R (R Z7529 u18 18) u28 28) u116 116),(R u7 Z1145 7)⟩,⟨Z2166,(R Z5675 u107 107),Z2166,Z2166⟩,⟨Z3229,Z6338,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4849 u76 76) u102 102),Z7048,(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),Z5276,(R Z7685 u116 116),(R u126 Z1542 126)⟩,⟨(R u62 Z2356 62),Z5774,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,Z6500,Z3470,Z3470⟩⟩,⟨⟨Z663,(R (R Z4957 u91 91) u107 107),Z7198,Z663⟩,⟨Z1734,(R (R Z5469 u91 91) u117 117),Z7809,Z1734⟩,⟨Z2668,Z5982,Z2668,Z2668⟩,⟨Z3671,Z6680,Z3671,Z3671⟩⟩,⟨⟨Z917,Z5050,Z7347,Z917⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6148,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3864,(R Z6802 u18 18),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4758 u76 76) u84 84),Z6933,Z160⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5182 u84 84),(R (R Z7559 u18 18) u116 116),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2204,Z5697,Z2204,Z2204⟩,⟨Z3321,(R Z6370 u18 18),Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4870 u76 76) u107 107),Z7077,(R (R Z487 u76 76) u90 90)⟩,⟨Z1583,(R Z5299 u117 117),Z7719,Z1583⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z5809 u107 107),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3525,(R Z6547 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z696,Z4979,Z7221,Z696⟩,⟨Z1787,(R (R (R Z5489 u48 48) u91 91) u112 112),Z7833,Z1787⟩,⟨Z2732,(R Z6022 u116 116),Z2732,Z2732⟩,⟨Z3716,Z6720,Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z5089 u84 84) u91 91),Z7419,(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1928,Z5586,Z1928,Z1928⟩,⟨(R u57 Z3020 57),Z6200,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4095 u48 48) u112 112),(R Z6839 u28 28),(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨Z247,(R Z4779 u76 76),Z6965,Z247⟩,⟨Z1360,Z5223,(R Z7591 u28 28),Z1360⟩,⟨Z2262,(R (R (R Z5721 u102 102) u107 107) u117 117),Z2262,Z2262⟩,⟨Z3373,Z6406,Z3373,Z3373⟩⟩,⟨⟨Z550,(R Z4897 u76 76),Z7100,Z550⟩,⟨Z1643,(R (R Z5427 u91 91) u117 117),(R Z7742 u28 28),Z1643⟩,⟨(R (R Z2586 u18 18) u58 58),Z5837,(R (R Z2586 u18 18) u58 58),(R (R Z2586 u18 18) u58 58)⟩,⟨Z3570,Z6592,Z3570,Z3570⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5007 u102 102),(R Z7253 u28 28),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1824,(R (R Z5514 u48 48) u112 112),Z1824,Z1824⟩,⟨Z2836,Z6054,Z2836,Z2836⟩,⟨Z3778,Z6744,Z3778,Z3778⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5108 u48 48) u84 84) u112 112),(R Z7466 u116 116),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),(R Z5628 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6248,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R Z4387 u107 107),Z6865,(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4419,(R Z6872 u116 116),(R u1 Z6 1)⟩,⟨Z1076,(R Z5119 u84 84),Z7474,Z1076⟩,⟨(R Z2053 u56 56),(R (R Z5637 u48 48) u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6262,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z290,(R (R (R Z4802 u76 76) u91 91) u102 102),Z6979,Z290⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5231 u117 117),(R Z7596 u28 28),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5728 u102 102) u117 117),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3384,Z6416,Z3384,Z3384⟩⟩,⟨⟨Z559,(R Z4907 u84 84),(R Z7126 u116 116),Z559⟩,⟨(R Z1655 u128 128),(R (R (R Z5436 u48 48) u91 91) u112 112),(R Z7750 u28 28),(R Z1655 u128 128)⟩,⟨(R Z2608 u116 116),(R (R (R Z5843 u48 48) u112 112) u117 117),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3591,Z6608,Z3591,Z3591⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z5014 u48 48) u112 112),Z7268,(R Z779 u15 15)⟩,⟨Z1829,Z5520,Z1829,Z1829⟩,⟨(R Z2850 u56 56),(R Z6064 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3787,Z6753,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4647,Z6892,(R u65 Z33 65)⟩,⟨Z1124,(R (R Z5142 u84 84) u102 102),(R Z7515 u18 18),Z1124⟩,⟨Z2145,(R Z5663 u107 107),Z2145,Z2145⟩,⟨(R u126 Z3198 126),(R Z6310 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4829 u76 76) u107 107),Z7021,(R u7 Z339 7)⟩,⟨Z1485,(R Z5263 u102 102),Z7639,Z1485⟩,⟨Z2328,(R Z5753 u107 107),Z2328,Z2328⟩,⟨Z3437,(R Z6456 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z635,Z4929,Z7159,Z635⟩,⟨(R u65 Z1703 65),(R (R Z5456 u91 91) u102 102),Z7781,(R u65 Z1703 65)⟩,⟨Z2651,Z5962,Z2651,Z2651⟩,⟨Z3641,Z6652,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5036 u48 48) u112 112),Z7289,(R u65 Z853 65)⟩,⟨Z1851,(R Z5540 u102 102),Z1851,Z1851⟩,⟨(R u57 Z2943 57),Z6108,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3835,Z6786,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4743 u76 76),Z6913,(R u65 Z69 65)⟩,⟨Z1187,(R Z5167 u84 84),(R Z7541 u18 18),Z1187⟩,⟨Z2177,(R Z5683 u117 117),Z2177,Z2177⟩,⟨(R Z3235 u64 64),Z6348,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4857 u76 76) u102 102),Z7055,(R u65 Z428 65)⟩,⟨Z1555,(R (R Z5281 u107 107) u117 117),(R Z7693 u28 28),Z1555⟩,⟨(R u126 Z2380 126),(R Z5784 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6518,Z3503,Z3503⟩⟩,⟨⟨Z680,(R (R Z4962 u91 91) u117 117),(R (R Z7205 u18 18) u28 28),Z680⟩,⟨Z1752,(R (R Z5476 u91 91) u107 107),Z7819,Z1752⟩,⟨Z2676,(R Z5992 u28 28),Z2676,Z2676⟩,⟨Z3689,(R Z6695 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z926,(R Z5059 u84 84),Z7372,Z926⟩,⟨Z1888,(R (R Z5566 u48 48) u112 112),Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z6174,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3875,Z6809,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4763 u76 76) u84 84),Z6942,Z165⟩,⟨(R u121 Z1280 121),(R Z5208 u91 91),(R (R Z7566 u18 18) u116 116),(R u121 Z1280 121)⟩,⟨Z2215,(R (R Z5708 u102 102) u107 107),Z2215,Z2215⟩,⟨Z3328,(R Z6380 u18 18),Z3328,Z3328⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4876 u48 48) u76 76) u112 112),(R Z7084 u18 18),(R (R Z492 u76 76) u90 90)⟩,⟨Z1614,(R Z5309 u117 117),(R Z7728 u116 116),Z1614⟩,⟨(R u57 Z2522 57),(R (R Z5818 u48 48) u112 112),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3534,(R (R Z6562 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z703,Z4989,Z7231,Z703⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5495 u91 91) u117 117),Z7839,(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2772,Z6032,Z2772,Z2772⟩,⟨Z3733,(R Z6729 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R (R Z5094 u84 84) u91 91),(R Z7444 u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1948,(R (R (R Z5601 u48 48) u102 102) u112 112),Z1948,Z1948⟩,⟨(R u57 Z3031 57),Z6214,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4197,(R Z6845 u28 28),Z4197,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4473,Z6878,(R u1 Z12 1)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z5127 u84 84) u102 102),Z7485,(R (R Z1101 u18 18) u30 30)⟩,⟨Z2083,(R Z5648 u117 117),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6276,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4807 u76 76) u91 91),(R Z6993 u28 28),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5247 u102 102),Z7607,(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2297,(R (R (R Z5733 u48 48) u102 102) u112 112),Z2297,Z2297⟩,⟨Z3390,Z6424,Z3390,Z3390⟩⟩,⟨⟨(R Z570 u28 28),(R Z4911 u84 84),(R Z7132 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1663 1),(R Z5441 u91 91),(R Z7755 u28 28),(R u1 Z1663 1)⟩,⟨Z2613,(R (R (R Z5849 u48 48) u112 112) u117 117),Z2613,Z2613⟩,⟨Z3606,Z6620,Z3606,Z3606⟩⟩,⟨⟨(R u79 Z787 79),Z5019,Z7275,(R u79 Z787 79)⟩,⟨Z1833,Z5524,Z1833,Z1833⟩,⟨(R u120 Z2908 120),Z6076,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3799,Z6760,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4665 u48 48) u112 112),Z6896,(R u1 Z37 1)⟩,⟨Z1128,(R (R Z5147 u84 84) u102 102),(R Z7521 u18 18),Z1128⟩,⟨Z2154,Z5667,Z2154,Z2154⟩,⟨(R u126 Z3206 126),Z6318,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4838 u76 76) u102 102),Z7026,(R u7 Z343 7)⟩,⟨Z1497,(R Z5268 u107 107),Z7653,Z1497⟩,⟨Z2342,(R (R Z5761 u48 48) u112 112),Z2342,Z2342⟩,⟨Z3446,Z6472,Z3446,Z3446⟩⟩,⟨⟨Z644,Z4935,(R Z7178 u28 28),Z644⟩,⟨Z1714,(R (R (R Z5460 u91 91) u102 102) u117 117),(R Z7794 u116 116),Z1714⟩,⟨Z2658,Z5968,Z2658,Z2658⟩,⟨Z3647,Z6660,Z3647,Z3647⟩⟩,⟨⟨Z909,(R (R Z5041 u48 48) u112 112),Z7298,Z909⟩,⟨Z1859,Z5550,Z1859,Z1859⟩,⟨(R u57 Z2947 57),Z6120,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3854,(R Z6791 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4747 u76 76) u117 117),(R Z6922 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5172 u48 48) u84 84) u112 112),(R Z7548 u18 18),(R Z1206 u56 56)⟩,⟨Z2186,(R (R Z5688 u48 48) u112 112),Z2186,Z2186⟩,⟨(R Z3258 u128 128),(R Z6356 u18 18),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4861 u48 48) u76 76) u112 112),Z7064,(R u26 Z452 26)⟩,⟨Z1566,(R Z5288 u117 117),(R Z7703 u116 116),Z1566⟩,⟨Z2401,(R Z5795 u107 107),Z2401,Z2401⟩,⟨Z3512,(R Z6528 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z687,(R Z4968 u102 102),(R Z7209 u18 18),Z687⟩,⟨(R Z1759 u102 102),(R (R (R Z5481 u48 48) u91 91) u112 112),(R Z7825 u116 116),(R Z1759 u102 102)⟩,⟨Z2686,Z6000,Z2686,Z2686⟩,⟨Z3696,(R Z6710 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z941,(R Z5065 u84 84),(R Z7390 u116 116),Z941⟩,⟨Z1897,Z5572,Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z6184,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3879,(R Z6816 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4772 u76 76),(R Z6952 u18 18),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R Z5213 u91 91) u107 107),Z7579,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2246,(R (R Z5713 u102 102) u117 117),Z2246,Z2246⟩,⟨Z3351,(R (R Z6394 u18 18) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z514 u15 15),(R Z4882 u76 76),(R Z7088 u18 18),(R Z514 u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5420 u91 91) u102 102),(R Z7735 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z5824 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3548,Z6574,Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4996,Z7241,(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5502 u91 91),(R Z7846 u116 116),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2789 62),Z6042,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3739,(R Z6734 u18 18),Z3739,Z3739⟩⟩,⟨⟨Z1032,(R (R (R Z5098 u84 84) u91 91) u117 117),(R Z7448 u28 28),Z1032⟩,⟨(R u7 Z1984 7),(R (R Z5610 u48 48) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),Z6224,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4319 u91 91),Z6856,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4531 u102 102),Z6884,(R u1 Z16 1)⟩,⟨Z1107,(R Z5132 u84 84),(R Z7492 u18 18),Z1107⟩,⟨(R u121 Z2115 121),(R (R Z5654 u102 102) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6294 u18 18),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4813 u76 76),(R Z6997 u28 28),(R u7 Z306 7)⟩,⟨Z1461,Z5252,(R Z7616 u116 116),Z1461⟩,⟨Z2310,(R Z5738 u102 102),Z2310,Z2310⟩,⟨Z3417,Z6434,Z3417,Z3417⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4917 u84 84) u117 117),Z7146,(R Z621 u15 15)⟩,⟨(R u1 Z1678 1),(R Z5446 u91 91),(R (R Z7761 u28 28) u116 116),(R u1 Z1678 1)⟩,⟨Z2620,(R Z5858 u117 117),Z2620,Z2620⟩,⟨Z3614,Z6632,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z828 1),(R Z5023 u107 107),Z7279,(R u1 Z828 1)⟩,⟨Z1837,(R Z5528 u117 117),Z1837,Z1837⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6090,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3805,Z6771,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4679 u117 117),Z6900,(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z5152 u84 84),(R (R Z7525 u18 18) u28 28),(R u7 Z1139 7)⟩,⟨(R Z2162 u58 58),(R Z5672 u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6328,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4843 u76 76),Z7040,(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),Z5272,Z7672,(R u126 Z1535 126)⟩,⟨Z2347,(R (R (R Z5770 u48 48) u112 112) u117 117),Z2347,Z2347⟩,⟨Z3456,(R Z6488 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z654,(R Z4954 u91 91),(R Z7192 u28 28),Z654⟩,⟨Z1726,(R (R (R Z5466 u48 48) u91 91) u112 112),Z7803,Z1726⟩,⟨(R Z2663 u116 116),(R Z5976 u18 18),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3656,Z6670,Z3656,Z3656⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5046,(R Z7322 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),(R Z5557 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2951 121),Z6134,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3861,(R (R Z6796 u18 18) u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4755 u76 76) u84 84),Z6928,Z141⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z5177 u48 48) u84 84) u112 112),(R Z7553 u18 18),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2194,Z5693,Z2194,Z2194⟩,⟨Z3318,(R (R Z6363 u18 18) u28 28),Z3318,Z3318⟩⟩,⟨⟨Z462,(R Z4867 u76 76),(R Z7072 u28 28),Z462⟩,⟨(R Z1578 u15 15),(R (R (R Z5294 u48 48) u112 112) u117 117),Z7714,(R Z1578 u15 15)⟩,⟨Z2418,(R (R (R Z5800 u48 48) u107 107) u112 112),Z2418,Z2418⟩,⟨Z3521,(R Z6538 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z692,(R (R Z4972 u48 48) u112 112),Z7216,Z692⟩,⟨(R Z1764 u102 102),(R Z5486 u91 91),Z7829,(R Z1764 u102 102)⟩,⟨Z2722,Z6014,Z2722,Z2722⟩,⟨Z3712,Z6716,Z3712,Z3712⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5071 u84 84),(R (R Z7409 u18 18) u116 116),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5580,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6194 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z3883,Z6830,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4776 u76 76),(R (R Z6957 u18 18) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1355,(R Z5220 u91 91),(R Z7588 u28 28),Z1355⟩,⟨Z2256,(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),Z2256,Z2256⟩,⟨Z3357,(R Z6400 u18 18),Z3357,Z3357⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R Z4887 u48 48) u76 76) u112 112),(R (R Z7093 u18 18) u116 116),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1637,(R (R (R Z5424 u48 48) u91 91) u112 112),(R (R Z7739 u28 28) u116 116),Z1637⟩,⟨(R (R Z2582 u18 18) u58 58),Z5831,(R (R Z2582 u18 18) u58 58),(R (R Z2582 u18 18) u58 58)⟩,⟨Z3566,Z6586,Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5003 u102 102) u107 107),(R Z7246 u116 116),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1821,(R Z5510 u102 102),Z1821,Z1821⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6048 u18 18),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3763,Z6741,Z3763,Z3763⟩⟩,⟨⟨Z1047,(R Z5103 u84 84),Z7461,Z1047⟩,⟨(R u7 Z1992 7),(R (R Z5625 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6236,Z3071,Z3071⟩,⟨Z4371,Z6860,Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4619 u107 107),Z6888,(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5138 u84 84) u102 102),(R Z7505 u18 18),Z1114⟩,⟨(R u121 Z2128 121),(R Z5658 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3182 62),Z6302,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4822 u76 76) u117 117),Z7003,(R u7 Z335 7)⟩,⟨(R Z1471 u30 30),(R Z5258 u102 102),Z7629,(R Z1471 u30 30)⟩,⟨Z2320,(R (R Z5743 u102 102) u117 117),Z2320,Z2320⟩,⟨Z3427,(R Z6444 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z628 79),Z4925,Z7154,(R u79 Z628 79)⟩,⟨(R u65 Z1695 65),(R Z5452 u91 91),(R (R Z7768 u28 28) u116 116),(R u65 Z1695 65)⟩,⟨Z2635,(R Z5871 u117 117),Z2635,Z2635⟩,⟨Z3620,Z6644,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R Z5028 u107 107),Z7283,(R u65 Z845 65)⟩,⟨Z1845,(R (R (R Z5535 u48 48) u102 102) u112 112),Z1845,Z1845⟩,⟨(R u57 Z2939 57),Z6098,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3824,Z6780,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4737 u76 76),Z6909,(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5159 u84 84) u107 107),(R (R Z7530 u18 18) u28 28),(R u7 Z1146 7)⟩,⟨Z2167,(R (R Z5676 u107 107) u117 117),Z2167,Z2167⟩,⟨Z3231,Z6340,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4850 u76 76) u102 102) u107 107),Z7049,(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R Z5277 u107 107),(R Z7688 u28 28),(R u126 Z1546 126)⟩,⟨(R u62 Z2358 62),(R Z5775 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z6502,Z3471,Z3471⟩⟩,⟨⟨Z667,(R Z4958 u91 91),(R Z7200 u116 116),Z667⟩,⟨Z1735,(R Z5471 u91 91),(R Z7810 u116 116),Z1735⟩,⟨Z2669,Z5984,Z2669,Z2669⟩,⟨Z3674,(R Z6684 u116 116),Z3674,Z3674⟩⟩,⟨⟨Z919,(R Z5052 u117 117),Z7349,Z919⟩,⟨Z1873,Z5561,Z1873,Z1873⟩,⟨(R u121 Z2955 121),Z6150,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3866,(R Z6803 u18 18),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z6936 u28 28),Z161⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5186 u84 84),(R Z7561 u18 18),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2207,(R Z5698 u117 117),Z2207,Z2207⟩,⟨Z3322,(R Z6372 u18 18),Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4871 u76 76) u107 107),Z7078,(R Z488 u76 76)⟩,⟨(R u79 Z1589 79),Z5301,Z7722,(R u79 Z1589 79)⟩,⟨Z2507,(R (R Z5812 u107 107) u117 117),Z2507,Z2507⟩,⟨Z3527,(R Z6548 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z699,Z4981,Z7222,Z699⟩,⟨Z1788,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u117 117),Z7834,Z1788⟩,⟨Z2735,(R Z6024 u116 116),Z2735,Z2735⟩,⟨Z3718,Z6723,Z3718,Z3718⟩⟩,⟨⟨Z976,(R (R Z5090 u84 84) u91 91),Z7420,Z976⟩,⟨Z1931,(R Z5587 u102 102),Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z6202,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4099,(R Z6840 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z267,(R Z4782 u76 76),(R Z6969 u116 116),Z267⟩,⟨Z1361,(R Z5224 u102 102),(R Z7592 u28 28),Z1361⟩,⟨(R Z2264 u48 48),(R (R Z5723 u102 102) u107 107),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3375,Z6408,Z3375,Z3375⟩⟩,⟨⟨Z551,(R (R Z4899 u76 76) u117 117),Z7101,Z551⟩,⟨Z1644,(R Z5429 u91 91),(R Z7743 u28 28),Z1644⟩,⟨Z2592,(R (R Z5838 u48 48) u112 112),Z2592,Z2592⟩,⟨Z3572,(R Z6594 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5008 u102 102) u117 117),(R Z7254 u28 28),(R u79 Z754 79)⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨Z2837,Z6056,Z2837,Z2837⟩,⟨Z3780,(R Z6746 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5109 u84 84),Z7468,(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1997 7),Z5631,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6250,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4391,(R Z6867 u116 116),Z4391,Z4391⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36524 ok36524)
