import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s32981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 116561118134336) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832722117) (lf 1130496974890811412) (lf 14832722117) (lf 14832722117)) (node (lf 2007267) (lf 101165002522644) (lf 2007267) (lf 2007267))) (node (node (lf 79174032212100) (lf 1117002667811340360) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 8043645207327418089526) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 1103475378334548006) (lf 53332287348761) (lf 53332287348761)) (node (lf 1810621) (lf 101166076264484) (lf 1810621) (lf 1810621))) (node (node (lf 14161207443) (lf 125351037157400) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 9371954901322555981888) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 138002265931850) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 972885277557784644) (lf 3408169) (lf 3408169))) (node (node (lf 1302679) (lf 1117018059967332392) (lf 1302679) (lf 1302679)) (node (lf 46734143692805) (lf 9371981937213971415130) (lf 46734143692805) (lf 46734143692805)) (node (lf 65427854647335) (lf 7969885227341442498568) (lf 65427854647335) (lf 65427854647335)) (lf 3408215))) (node (node (node (lf 1204359) (lf 123154362794024) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 136352864600136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 1103473178237517846) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 6125057705276382412822) (lf 958549) (lf 958549))) (node (node (lf 9731940485) (lf 1053967664244621323) (lf 9731940485) (lf 9731940485)) (node (lf 11437512780695877238806) (lf 1008906378532274230) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 1103500667102363686) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 972868784883105830) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 94563771711528) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405471) (lf 8265123239698251857992) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699612319) (lf 6051198663690790535176) (lf 140202699612319) (lf 140202699612319)) (lf 3359031)) (node (node (lf 15033958544) (lf 7379517379178834346028) (lf 15033958544) (lf 15033958544)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 8191020978444014092300) (lf 16711999717) (lf 16711999717)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 704523) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 17046683734) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1130525562327777302) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 891813891356016662) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 704536) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 9372062982216054931510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 138001997414448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 8191327237512327004198) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275853262868) (lf 15435874344) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9371810785588751548574) (lf 1053958868151484500) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1859683) (lf 7305586267904576503816) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 1351717) (lf 8043681230626878980140) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1130507969201946632) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992207350703931434) (lf 101164465651724) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3441003))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 1103475378200330276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 882806692369694746) (lf 1040507) (lf 1040507))) (node (node (lf 1187981) (lf 1053944574500093976) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 8412697184591615311930) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224362949183415074970) (lf 1130514569895690302) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 104465953325118) (lf 3277083) (lf 3277083))) (node (node (lf 981886983952621706) (lf 900825483422728232) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5033746499) (lf 1117012562409111638) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 101164196954120) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457353)) (node (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502109321) (lf 1130484879725854732) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892527) (lf 738671708118220820) (lf 1892527) (lf 1892527)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 9060024344) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 14765605060) (lf 1103489670777962516) (lf 14765605060) (lf 14765605060)) (node (lf 2023651) (lf 7969849205141493235732) (lf 2023651) (lf 2023651))) (node (node (lf 109960827576454) (lf 1117009264881107028) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388643) (lf 900819986804178998) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 101166210785318) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884832141374) (lf 7305793448880598712356) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1220629) (lf 1008926169741606936) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8043735289215570313288) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 118755510911056) (lf 53332690001951) (lf 53332690001951)) (lf 3195179)) (node (node (lf 12819095707) (lf 102266124582956) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910847266820) (lf 9150621011627589025888) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1612353544697462822) (lf 5682263784414951669772) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3178841))) (node (node (node (lf 1335435) (lf 12214255627) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 123159530176596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695943) (lf 137998776008726) (lf 1695943) (lf 1695943)) (node (lf 2023543) (lf 7305649325995941199894) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 100059182333976) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 1144014369366655030) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454554312) (lf 134701583302698) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178761) (lf 909828290939273254) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 1053936877918584872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117047) (lf 9371927884122838220872) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371954918371161129118) (lf 7010429355525432049672) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522871)) (node (node (lf 2886000675) (lf 8264961094718503436332) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1103466580228128776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999689) (lf 7305586270103599759372) (lf 16711999689) (lf 16711999689)) (lf 3375461))) (node (node (node (lf 10000343173) (lf 15033171975) (lf 10000343173) (lf 10000343173)) (node (lf 103365704237220) (lf 128657491050586) (lf 103365704237220) (lf 103365704237220)) (node (lf 1744981) (lf 137999044444186) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7305766419586253045782) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 15435874328) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 8265006138411358617658) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 16844980272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 972878685991010346) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 837769590141796392) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8634058127770183745620) (lf 1581121) (lf 1581121)) (node (lf 6778806307) (lf 6272631650169745866760) (lf 6778806307) (lf 6778806307)) (lf 3522881)) (node (node (lf 125905692565667) (lf 8412670155297269645356) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 1130512367248523272) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207851638955) (lf 972854491232206860) (lf 129207851638955) (lf 129207851638955)) (lf 3482023))) (node (node (node (lf 1368199) (lf 954863185621057590) (lf 1368199) (lf 1368199)) (node (lf 1433767) (lf 139653681234026) (lf 1433767) (lf 1433767)) (node (lf 48934106488855) (lf 134702523777060) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 828753601907441700) (lf 2089211) (lf 2089211))) (node (node (lf 1812111379) (lf 1008916274136809496) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648939) (lf 9371927876426256826426) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869909) (lf 1103490773510832196) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 107764488208452) (lf 3440925) (lf 3440925))) (node (node (lf 156136825372692) (lf 1008922871206674472) (lf 156136825372692) (lf 156136825372692)) (node (lf 15235326147) (lf 1117015860944044118) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 855785093397463048) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342667)) (node (node (lf 88859811120685952419553286) (lf 105565599039546) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 15772475599) (lf 7305658332095684329492) (lf 15772475599) (lf 15772475599)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 123154362794008) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 139650862661696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14765555852) (lf 81372115501076) (lf 14765555852) (lf 14765555852)) (node (lf 2056403) (lf 891794095449096212) (lf 2056403) (lf 2056403))) (node (node (lf 352267) (lf 125351037157387) (lf 352267) (lf 352267)) (node (lf 837769598262853778) (lf 8633977046484216512566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972287513) (lf 1103486373450989606) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114587327) (lf 7969885242734605287460) (lf 17114587327) (lf 17114587327))) (node (node (lf 10182981044251920580612) (lf 1053965465221333016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956079) (lf 8634031099575349706824) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 1130525566756962392) (lf 69825364451407) (lf 69825364451407)) (lf 3391789)) (node (node (lf 14966841503) (lf 11543429164) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 9371999957110039068772) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892551) (lf 666609713886167052) (lf 1892551) (lf 1892551)) (lf 3359067))) (node (node (node (lf 1597603) (lf 12886040640) (lf 1597603) (lf 1597603)) (node (lf 59926672416811) (lf 136353669906516) (lf 59926672416811) (lf 59926672416811)) (node (lf 1513262256791076880) (lf 1130512368188047382) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147447) (lf 7305658333195195957270) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 136347495235608) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669463) (lf 8486511180285328752694) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007624) (lf 1130512369530224682) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293449) (lf 7305766428382346068006) (lf 3293449) (lf 3293449))) (node (node (lf 86871553228934) (lf 12482723880) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911309471) (lf 9150611991234194735176) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 7969660047360073564168) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 12013838499) (lf 837764094462738476) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 1103473177297993736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2040009) (lf 828753600296828940) (lf 2040009) (lf 2040009)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (node (lf 103365704188044) (lf 126458870415456) (lf 103365704188044) (lf 103365704188044)) (node (lf 102762974726248130400632852) (lf 1130512368456482842) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206716307161204) (lf 891795194960723990) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187857) (lf 900819985864507416) (lf 1187857) (lf 1187857)) (node (lf 16644513974) (lf 9150485882748046737466) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 138003608223792) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 891817184522125360) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 1008906378532012072) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421881) (lf 9150593983432754987092) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 7305649318299359805448) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 1026915284114751620) (lf 102266795671606) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 137997836746760) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315693613) (lf 7010438369321756573716) (lf 7315693613) (lf 7315693613)) (lf 3473779))) (node (node (node (lf 40133852209157) (lf 1026922976333217803) (lf 40133852209157) (lf 40133852209157)) (node (lf 35737416605737) (lf 837769592020877366) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 1103490771363348516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007725) (lf 7305676355290286866468) (lf 1007725) (lf 1007725))) (node (node (lf 3422773267) (lf 116554004594712) (lf 3422773267) (lf 3422773267)) (node (lf 105015911276699) (lf 9150639005135377612858) (lf 105015911276699) (lf 105015911276699)) (node (lf 761941) (lf 1130525565414785092) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 108863999836230) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 123151745466408) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1117019159478976598) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 101164197216264) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 819750800901554310) (lf 119859250413626) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 1103492968776024076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 7969759133148945661972) (lf 974947) (lf 974947)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 1105960) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1130522263658627092) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 972858889278717972) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 1053962166686400523) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 8486457137089800208438) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 1103492970520854566) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 8191327236412815376420) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 11543085096) (lf 116558232961156) (lf 116558232961156)) (node (lf 96114251527134608588390430) (lf 1008916274136924232) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862875) (lf 630578717843881992) (lf 140202833862875) (lf 140202833862875)) (lf 3211569)) (node (node (lf 15033680016) (lf 126455380754476) (lf 15033680016) (lf 15033680016)) (node (lf 15369674949) (lf 16845283376) (lf 15369674949) (lf 15369674949)) (node (lf 15504007335) (lf 7305577262904345001996) (lf 15504007335) (lf 15504007335)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 15301640278) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107603027) (lf 137998776270870) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 891795194289455126) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 12482723864) (lf 1433745) (lf 1433745)) (node (lf 135802505322647) (lf 8634103147273783115830) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189211) (lf 16845832240) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 891803991053746214) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 704552) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 981901273039814740) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321437) (lf 675614714117668872) (lf 15101321437) (lf 15101321437)) (lf 3277119)) (node (node (lf 15235080355) (lf 7379562415175108132908) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 137997836484616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 7969759128750899150860) (lf 58830516477995) (lf 58830516477995)) (lf 3424615))) (node (node (node (lf 13221798021) (lf 15704342535) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 1130522264061280282) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130745) (lf 8191327228716233981974) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473609) (lf 1026920777309929496) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115755) (lf 1026922976333447226) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245001371) (lf 134704671424600) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 118753162035248) (lf 3490073) (lf 3490073))) (node (node (lf 120409073901723) (lf 1116992771199516712) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115624304824) (lf 9372062998708729348180) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619)) (lf 3227975)) (node (node (lf 1368103) (lf 12214517814) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1103503963624030216) (lf 14564270279) (lf 14564270279)) (node (lf 1925327) (lf 7969669061156398088212) (lf 1925327) (lf 1925327)) (lf 3408249))) (node (node (node (lf 79790579942186610048679940) (lf 109960223178824) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132681342992) (lf 9150422830154240180278) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 137999715794980) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056413) (lf 90165322580004) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 1053958868151468056) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 9371900858127027437632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 1103500669249847366) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 118759604551760) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 139646433148968) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692867) (lf 8486511200076538052698) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (lf 3473749)) (node (node (lf 8486322024707295297670) (lf 128655343566906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772246211) (lf 1103472078591655956) (lf 15772246211) (lf 15772246211)) (node (lf 679987) (lf 972858889278455828) (lf 679987) (lf 679987)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 1333091880732508196) (lf 12885606464) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13624713357) (lf 134700106907668) (lf 13624713357) (lf 13624713357)) (node (lf 2007251) (lf 972878684514615316) (lf 2007251) (lf 2007251))) (node (node (lf 900799099506311300) (lf 1144024264971190279) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959840803) (lf 8265006136212335362102) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882121) (lf 1130496976098770982) (lf 66526426882121) (lf 66526426882121)) (node (lf 137455329837244) (lf 972878685588357156) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 12013756563) (lf 128649974693912) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 9371972915721065496640) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 1103500669518282826) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 972886377069412422) (lf 3457321) (lf 3457321))) (node (node (lf 1564831) (lf 1117021358502264872) (lf 1564831) (lf 1564831)) (node (lf 55531042021381) (lf 9372063002007264231514) (lf 55531042021381) (lf 55531042021381)) (node (lf 1612353544697692230) (lf 972852292208951304) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3424599))) (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 139651399532616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 1130494776001740822) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 6272631657866327261206) (lf 2040053) (lf 2040053))) (node (node (lf 11611021453) (lf 1144039658134208523) (lf 11611021453) (lf 11611021453)) (node (lf 105015777091763) (lf 1026920777310191670) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930389) (lf 1130522264866586662) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 47830836387863) (lf 981879282806915112) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200686117051) (lf 8412697192288196706376) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621479630) (lf 6124985639985762959368) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3408183)) (node (node (lf 1335331) (lf 7822239236948668891180) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1130484879457419272) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023753) (lf 6051207673089068548108) (lf 15504023753) (lf 15504023753)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1138774) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 123159932829786) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1130493676758532122) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 101165136740374) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 14630469656) (lf 1302663) (lf 1302663)) (node (lf 9076626847213796245654) (lf 7822284280641524072506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 134703730999344) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 101166478655530) (lf 3260687) (lf 3260687))) (node (node (lf 10330573011789929414664) (lf 15704342568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9371810785588751483038) (lf 1117009263874195540) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 675614716265152520) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 55528357437477) (lf 8633977040986658373676) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 1103489669972656136) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442827) (lf 972878683977744396) (lf 15772442827) (lf 15772442827)) (lf 3457387))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 134701180649508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007723) (lf 891813891624452122) (lf 1007723) (lf 1007723))) (node (node (lf 1187977) (lf 954873077803057176) (lf 1187977) (lf 1187977)) (node (lf 11585104751532957843482) (lf 8486484160886587736122) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956382669815962) (lf 138001460625470) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 972881985465417790) (lf 3293467) (lf 3293467))) (node (node (lf 8043618172539877081226) (lf 954873077803057192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 1026943867054456918) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 891787497708060680) (lf 1876069) (lf 1876069)) (lf 3162443)) (node (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 1103472078054785036) (lf 13490495625) (lf 13490495625)) (node (lf 2089167) (lf 7969732111551181389844) (lf 2089167) (lf 2089167)) (lf 3539321)))) (node (node (node (node (lf 286731) (lf 1105944) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 126456722931776) (lf 58827831877675) (lf 58827831877675)) (node (lf 13557596300) (lf 1130512368053829652) (lf 13557596300) (lf 13557596300)) (node (lf 2023635) (lf 7305793440084505690132) (lf 2023635) (lf 2023635))) (node (node (lf 109960827576452) (lf 119855827861590) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388627) (lf 8043681236124437119030) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 134702523793446) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902398014) (lf 882795692287361060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677893651) (lf 1053962166686400536) (lf 1677893651) (lf 1677893651)) (node (lf 35738356244535) (lf 8265096218100487585864) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 134705073340496) (lf 69825498701855) (lf 69825498701855)) (lf 3244331)) (node (node (lf 14966579355) (lf 105564659515436) (lf 14966579355) (lf 14966579355)) (node (lf 13490495683) (lf 9371981940512506298464) (lf 13490495683) (lf 13490495683)) (node (lf 1892579) (lf 6051198665889813790732) (lf 1892579) (lf 1892579)) (lf 3227993))) (node (node (node (lf 1597579) (lf 12482723851) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 134702523662358) (lf 1827023) (lf 1827023)) (node (lf 8523817079) (lf 7969732112650693017622) (lf 8523817079) (lf 8523817079))) (node (node (lf 253963) (lf 102258474024984) (lf 253963) (lf 253963)) (node (lf 105015777091735) (lf 8265123229802647207990) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866671304) (lf 138000118186026) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211529) (lf 101166210482214) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 1116987273641295912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117039) (lf 8634085142770878251080) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621381278) (lf 7231790284410349322248) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3359035)) (node (node (lf 3422904355) (lf 8412535047308448284716) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 1130488177992351752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040037) (lf 7969669056758351577100) (lf 2040037) (lf 2040037)) (lf 3391845))) (node (node (node (lf 11074084997) (lf 15033491552) (lf 11074084997) (lf 11074084997)) (node (lf 95119165653132) (lf 136354072559706) (lf 95119165653132) (lf 95119165653132)) (node (lf 51133264076869) (lf 138001058578458) (lf 51133264076869) (lf 51133264076869)) (node (lf 1144050661371723958) (lf 7969849206241004863510) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1695903) (lf 15704342552) (lf 1695903) (lf 1695903)) (node (lf 12886417590) (lf 9150449853951027707962) (lf 12886417590) (lf 12886417590)) (node (lf 104576584816600607743361050) (lf 134704670638128) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 108863999754288) (lf 3162391) (lf 3162391))) (node (node (lf 6107160603) (lf 900819985864507432) (lf 6107160603) (lf 6107160603)) (node (lf 175926223028272) (lf 9150566961834990714964) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 738665108900970504) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 125905692565637) (lf 8634031084182186917932) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1103492968507588616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126029114627145898) (lf 8191327223218675843084) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3359091))) (node (node (node (lf 1630343) (lf 1144014369366392843) (lf 1630343) (lf 1630343)) (node (lf 1564847) (lf 139654620758136) (lf 1564847) (lf 1564847)) (node (lf 52232641470535) (lf 1103486373316771876) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056427) (lf 7305658340891777351716) (lf 2056427) (lf 2056427))) (node (node (lf 1812127763) (lf 1026930672914726936) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648923) (lf 8412724206189379584058) (lf 103916399648923) (lf 103916399648923)) (node (lf 761947) (lf 1130512371275055172) (lf 761947) (lf 761947)) (node (lf 3473693) (lf 972885284000301124) (lf 3473693) (lf 3473693))) (node (node (lf 156136825372684) (lf 1035944469373550632) (lf 156136825372684) (lf 156136825372684)) (node (lf 13624729795) (lf 1144037459110920278) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 882806691161735176) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178833)) (node (node (lf 88859811120685952352403462) (lf 109963645616186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 134699570036748) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114685615) (lf 747678907372978196) (lf 17114685615) (lf 17114685615)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 128649974185995) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 116561655005256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 137998642053140) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 7969885233938512265236) (lf 2056371) (lf 2056371))) (node (node (lf 614411) (lf 136348502523990) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 9371846809433940754486) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1130507971215212582) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555360443547838) (lf 8191246171619522560036) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10000416900) (lf 1117015860944044056) (lf 10000416900) (lf 10000416900)) (node (lf 69823216705591) (lf 9150539933640156676168) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 5460866824533992112136) (lf 69825364418639) (lf 69825364418639)) (lf 3457325)) (node (node (lf 15101075615) (lf 119858310889516) (lf 15101075615) (lf 15101075615)) (node (lf 14295834821) (lf 9372063008604333998182) (lf 14295834821) (lf 14295834821)) (node (lf 1892519) (lf 828743704692031500) (lf 1892519) (lf 1892519)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 13422362631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 139652204838996) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 1103492969447112726) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 7969741119849947774998) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 139646432772120) (lf 1187979) (lf 1187979)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 1130514568553513002) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 12885426216) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200551866551) (lf 9371981927318366765128) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 8191020976244990836744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491)) (node (node (lf 15235063971) (lf 8264979109117012951084) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1130494775062216712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 7231871351402665394188) (lf 136354878750920) (lf 136354878750920)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 1130514567479771162) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 7969885235038023893014) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 954863182198259736) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 954865381355978810) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 138001998348358) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 108857020432432) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 1026920777309929512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575613) (lf 8486529211176512684116) (lf 12953575613) (lf 12953575613)) (node (lf 15772459235) (lf 738665111048454152) (lf 15772459235) (lf 15772459235)) (lf 3342661)) (node (node (lf 125355399856260) (lf 105565330604086) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 1103500665089097736) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639370194860933164) (lf 7231799298206673846292) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3539315))) (node (node (node (lf 22541666230281) (lf 1053944576446644282) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416572945) (lf 8043618185729653817398) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777753) (lf 1103492970386636836) (lf 1777753) (lf 1777753)) (node (lf 958557) (lf 7969759141945038684196) (lf 958557) (lf 958557))) (node (node (lf 5570256915) (lf 981901273039798296) (lf 5570256915) (lf 5570256915)) (node (lf 105015911211163) (lf 9371999934020294885434) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 1130514570432561222) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 972886383511928902) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 125351037157416) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1144040757645852758) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382180388) (lf 972878683709308936) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375445)) (node (node (lf 1035923583015338118) (lf 123157785346106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 137998105182220) (lf 14698537163) (lf 14698537163)) (node (lf 1007715) (lf 101165002260500) (lf 1007715) (lf 1007715)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 327691) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 125357748158536) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 1130488178931875862) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 999880487445594132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 1117012562409111563) (lf 1663115) (lf 1663115)) (node (lf 65425170161703) (lf 9150539923744552026166) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426767385) (lf 1130514568285077542) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 828755801064947750) (lf 3227907) (lf 3227907))) (node (node (lf 14228299908) (lf 819749693805658152) (lf 14228299908) (lf 14228299908)) (node (lf 96114251522628260181950494) (lf 1026930672914841672) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195679) (lf 828739306377019400) (lf 123710025195679) (lf 123710025195679)) (lf 3244337)) (node (node (lf 15033958558) (lf 128654404042796) (lf 15033958558) (lf 15033958558)) (node (lf 14295801989) (lf 138001863581764) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 7453151215494289850380) (lf 16577781927) (lf 16577781927)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 15435874390) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107619411) (lf 1103500666028621846) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 972859988790083606) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 12885426200) (lf 1695889) (lf 1695889)) (node (lf 135801968320663) (lf 9371972910223507357750) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 134702925594672) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 7969885243834116915238) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 14630469672) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551833759) (lf 1008922871206690900) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321433) (lf 828744803935240200) (lf 15101321433) (lf 15101321433)) (lf 3309887)) (node (node (lf 12013887651) (lf 864785692227010604) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 134702523547656) (lf 1646665) (lf 1646665)) (node (lf 13355992207901063921738) (lf 101164465389580) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3457383))) (node (node (node (lf 1105927) (lf 15704580202) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1130525562596212762) (lf 119311307415701) (lf 119311307415701)) (node (lf 16711884985) (lf 828752501724708890) (lf 16711884985) (lf 16711884985))) (node (node (lf 5435957257) (lf 1116992771199516696) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 1053944574500323386) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 138003206307928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 999917870841004080) (lf 3522841) (lf 3522841))) (node (node (lf 120409073868947) (lf 1144014369366392872) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1026940568519524438) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 747672310303211528) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 56627600613411) (lf 119858981978166) (lf 56627600613411) (lf 56627600613411)) (node (lf 119310502125705) (lf 1130525561388253192) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925295) (lf 6125057704176870785044) (lf 1925295) (lf 1925295)) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 1008916276754251848) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215908654132681310224) (lf 9371783759039157452854) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106603545) (lf 1103500666968145956) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056381) (lf 972867685371478052) (lf 2056381) (lf 2056381))) (node (node (lf 14161191059) (lf 1117009263874179096) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 1144019866924793920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843421) (lf 972886379418288198) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 122058139484240) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 1053962166686400552) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 8634085152666482901082) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099004218327990436) (lf 882780299124572168) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490133)) (node (node (lf 26940786663461) (lf 136351925076026) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772377291) (lf 1130493676355878932) (lf 15772377291) (lf 15772377291)) (node (lf 111830139851395718072385586) (lf 855785094202769428) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 9059893259) (lf 286725) (lf 286725)) (node (lf 1333088032240467976) (lf 119859653066816) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14832722061) (lf 137998641790996) (lf 14832722061) (lf 14832722061)) (node (lf 2007219) (lf 999900282278887444) (lf 2007219) (lf 2007219))) (node (node (lf 900799099506311300) (lf 1026937272333533268) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959840787) (lf 9150449851752004452406) (lf 3959840787) (lf 3959840787)) (node (lf 48934106505241) (lf 134701314867238) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089087) (lf 999900283352629284) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 136347495612440) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 9372062987713613070400) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 1130525565817438282) (lf 53332690001999) (lf 53332690001999)) (lf 3522857)) (node (node (lf 1826975) (lf 1144042956669141032) (lf 1826975) (lf 1826975)) (node (lf 11953868501719538221060) (lf 8634103170363527299168) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1612353544697692198) (lf 8191327221019652587528) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3473751))) (node (node (node (lf 1597575) (lf 11543830572) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810634) (lf 14227783764) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695947) (lf 1130496975025029142) (lf 1695947) (lf 1695947)) (node (lf 2007269) (lf 738672805482364950) (lf 2007269) (lf 2007269))) (node (node (lf 11610988677) (lf 1144042956669141003) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957927) (lf 1035927976699150390) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 1103503965637296166) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 1008900880973791272) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372719) (lf 8634058121173113978952) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708908190) (lf 666607514862911496) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424567)) (node (node (lf 2617548835) (lf 819749695953223724) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1103464381204840456) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040039) (lf 6272568601973985820684) (lf 2040039) (lf 2040039)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 14630469639) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 125358956118106) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 1130494776270176282) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 972878684648833046) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 15033171992) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651826838) (lf 864793388808405050) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 138002265882672) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 972870983906361386) (lf 3293455) (lf 3293455))) (node (node (lf 1261056275853262856) (lf 16643981352) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9371810785588483047582) (lf 1144030862041071700) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181475939) (lf 7969669054559328321544) (lf 7181475939) (lf 7181475939)) (lf 3473729)) (node (node (lf 10773096719422698307588) (lf 9371846803936382615596) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453641) (lf 1130511267736879112) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772442795) (lf 891789697402585100) (lf 15772442795) (lf 15772442795)) (lf 3309933))) (node (node (node (lf 1122439) (lf 17046683659) (lf 1122439) (lf 1122439)) (node (lf 1433771) (lf 139653412798566) (lf 1433771) (lf 1433771)) (node (lf 52232775721031) (lf 90168208261156) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 101165405175834) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 109956934729752) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 8634058113476532584506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 1103500668712976446) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 891820490707484740) (lf 3375389) (lf 3375389))) (node (node (lf 1812111373) (lf 1144024264971190312) (lf 1812111373) (lf 1812111373)) (node (lf 13624713411) (lf 1035951066443415638) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520133) (lf 74772159791112) (lf 59930162520133) (lf 59930162520133)) (lf 3195211)) (node (node (lf 88858040197222780681601030) (lf 136351656640566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270217) (lf 1130494775330652172) (lf 14564270217) (lf 14564270217)) (node (lf 2089135) (lf 747678905225494548) (lf 2089135) (lf 2089135)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 1138712) (lf 548875) (lf 548875)) (node (lf 58827831894059) (lf 128655746220096) (lf 58827831894059) (lf 58827831894059)) (node (lf 14765605004) (lf 1130514567077117972) (lf 14765605004) (lf 14765605004)) (node (lf 2023603) (lf 882786896194338836) (lf 2023603) (lf 2023603))) (node (node (lf 106507) (lf 123154362794070) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 8412616117599299239990) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 101166210834470) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783967) (lf 7969876235535350530084) (lf 17114783967) (lf 17114783967))) (node (node (lf 1677893637) (lf 1144034160575987736) (lf 1677893637) (lf 1677893637)) (node (lf 69823350956091) (lf 8412670170690432434248) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 138003608223824) (lf 52232909938767) (lf 52232909938767)) (lf 3260715)) (node (node (lf 12819095703) (lf 109962706092076) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 9372063005305799114848) (lf 14295802051) (lf 14295802051)) (node (lf 15504007367) (lf 6124985642184786214924) (lf 15504007367) (lf 15504007367)) (lf 3277145))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 126458065109076) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1103486372377247766) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 747680004737122326) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 5771690008) (lf 385055) (lf 385055)) (node (lf 101717107859607) (lf 9371927874227233570870) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 1130507971483648042) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227913) (lf 972878685722574886) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 1144008871808172072) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200686117023) (lf 9150593976835685220424) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144036915530023070) (lf 7305577260705321746440) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391803)) (node (node (lf 11208532131) (lf 8486322023603420708908) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1103472077786349576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876169) (lf 828752500785184780) (lf 1876169) (lf 1876169)) (lf 3424613))) (node (node (node (lf 13221568645) (lf 15033171979) (lf 13221568645) (lf 13221568645)) (node (lf 103365704237196) (lf 139652607492186) (lf 103365704237196) (lf 103365704237196)) (node (lf 48933972254741) (lf 1130507970409906202) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 882787995705966614) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 16643981336) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 8043681238323460374586) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825607806998102042) (lf 138003205521456) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211543) (lf 12348686384) (lf 3211543) (lf 3211543))) (node (node (lf 6107389979) (lf 954863182198259752) (lf 6107389979) (lf 6107389979)) (node (lf 21475369022) (lf 9371927890719907987540) (lf 21475369022) (lf 21475369022)) (node (lf 6913024067) (lf 828752500516749320) (lf 6913024067) (lf 6913024067)) (lf 3178821)) (node (node (lf 94569074278532) (lf 8265123224305089069100) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 1130514566271811592) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 6124994653782087483412) (lf 7315742821) (lf 7315742821)) (lf 3391859))) (node (node (node (lf 1122313) (lf 981886982408585274) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 7379535399074901999670) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 1130507971080994852) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 7969741127546529169444) (lf 2056411) (lf 2056411))) (node (node (lf 3422740499) (lf 1117002666804314136) (lf 3422740499) (lf 3422740499)) (node (lf 103916399583387) (lf 9371954898024021098554) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 134703328395332) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 999906881764573252) (lf 3490077) (lf 3490077))) (node (node (lf 1279072873453092876) (lf 1117009263874179112) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161600707) (lf 1117018059967332438) (lf 14161600707) (lf 14161600707)) (node (lf 13134568224772871192612) (lf 891813890416492552) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211601)) (node (node (lf 127005875298467) (lf 116560715481146) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 137998104920076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1144042963649282222) (lf 7969741118750436147220) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 13422477384) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 1103500665894404116) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 8191246162823429537812) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 136347495612427) (lf 1155211) (lf 1155211)) (node (lf 34638307680295) (lf 954863182332723254) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 1103490771497566246) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 972867685371740196) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 1144037459110920216) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705583) (lf 9371900862525073948744) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658223678075989245982) (lf 6051162634893771505672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522861)) (node (node (lf 15101075601) (lf 123156845821996) (lf 15101075601) (lf 15101075601)) (node (lf 15369576645) (lf 137999045009434) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 7010429357724455305228) (lf 16577781959) (lf 16577781959)) (lf 3440987))) (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 14630469718) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1130514567211335702) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 765694403246637078) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 11543085080) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 138000118448170) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 882796791798988838) (lf 3178765) (lf 3178765))) (node (node (lf 100066162565254) (lf 13422362664) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200551866543) (lf 9371999941716876279880) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457348696) (lf 6051207670890045292552) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522875)) (node (node (lf 11476983971) (lf 8633913990591875072044) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1130496974085505032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 7305658327697637818380) (lf 1925227) (lf 1925227)) (lf 3359079))) (node (node (node (lf 11074183301) (lf 15301959780) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 136354475212896) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 137999044706330) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307144792) (lf 8191246163922941165590) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3288473613) (lf 100061329932312) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 9371900854828492554298) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 138002266783818) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 972886377069330480) (lf 3326231) (lf 3326231))) (node (node (lf 102815008776339) (lf 1035927976698888232) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575609) (lf 8634103163766457532500) (lf 12953575609) (lf 12953575609)) (node (lf 15369789635) (lf 7969732104954111623176) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 1026915284114751620) (lf 109963377180726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 972852294557827080) (lf 13490512069) (lf 13490512069)) (node (lf 1925351) (lf 7305586274501646270484) (lf 1925351) (lf 1925351)) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 1053944574500093963) (lf 40133852274697) (lf 40133852274697)) (node (lf 91880723694654925561987088) (lf 8264979114614571089974) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 1130514568150859812) (lf 53332287348821) (lf 53332287348821)) (node (lf 893021) (lf 101166076002340) (lf 893021) (lf 893021))) (node (node (lf 10134659219) (lf 1008922871206674456) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 9372062984415078187066) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 134703462613062) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 999907981276201030) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 128649974693928) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1144050653250650198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 999900281473581064) (lf 15369789637) (lf 15369789637)) (lf 3391829)) (node (node (lf 1035927981061849222) (lf 125356808634426) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 1103500665357533196) (lf 15772278987) (lf 15772278987)) (node (lf 811091) (lf 891794094777827348) (lf 811091) (lf 811091)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 100059182333963) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 1103472078725873686) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 8191327227616722354196) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 1053965465221333003) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 9371900852629469298742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103971162662587912732344344) (lf 134701315129382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3252619) (lf 101166210220070) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 837764092583575592) (lf 1237015) (lf 1237015)) (node (lf 106115691405495) (lf 1117002666804428872) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862815) (lf 7969624018563054534664) (lf 140202833862815) (lf 140202833862815)) (lf 3309873)) (node (node (lf 123158188507280) (lf 136350985551916) (lf 123158188507280) (lf 123158188507280)) (node (lf 15369543813) (lf 138002266234954) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 666609716033650700) (lf 15503777959) (lf 15503777959)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 15704342614) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 1130522263792844822) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 999881586956959766) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 13422362648) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 9150620988537844842550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 138001460478000) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 8191246172719034187814) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 15033172008) (lf 48929945346057) (lf 48929945346057)) (node (lf 7084410014100092207262) (lf 1026937269984608340) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305049) (lf 7010438362724686807048) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 15235113123) (lf 8043645201829859950636) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 138001058430984) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992207901063921706) (lf 972854491231944716) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3359083))) (node (node (node (lf 73735) (lf 15704342539) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 1103473179177041956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 7305649328194964455450) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 954865381221548056) (lf 5436219409) (lf 5436219409)) (node (lf 32439015923739) (lf 1144016568389910586) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 138003608961118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 882809992917844030) (lf 3195163) (lf 3195163))) (node (node (lf 837756402512576650) (lf 900822184887795752) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 1035947767908483158) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7969741112153366380552) (lf 15772442819) (lf 15772442819)) (lf 3293511)) (node (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512009) (lf 666609718516678668) (lf 13490512009) (lf 13490512009)) (node (lf 2089191) (lf 738671705970737172) (lf 2089191) (lf 2089191)) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 1026930675263766600) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132547092496) (lf 7822284278442500816950) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53332287348809) (lf 1103503965503078436) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007261) (lf 855785095276511268) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 119852807929880) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 8412697187890150195264) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810645) (lf 1103503967784779846) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 891820483728162884) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1144034160575987752) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 9150593986731289870426) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 22542605918217) (lf 139650460008506) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768067) (lf 1103473178103300116) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 882806691967041556) (lf 2023669) (lf 2023669)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 9060024331) (lf 548869) (lf 548869)) (node (lf 1333091880732491784) (lf 123158187999296) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14832672909) (lf 134702523645972) (lf 14832672909) (lf 14832672909)) (node (lf 2056439) (lf 7305766418486741418004) (lf 2056439) (lf 2056439))) (node (node (lf 109960357789828) (lf 1053958870097805396) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550856883) (lf 7822320307239519846454) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 137999849750566) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884832141406) (lf 7305766427282834440228) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 7748434236364146507923) (lf 139646433148952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565801365676) (lf 954873077937373256) (lf 105565801365676) (lf 105565801365676)) (node (lf 69825498701911) (lf 134704670638160) (lf 69825498701911) (lf 69825498701911)) (lf 3162411)) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 9371972933313251541088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400238163494748198) (lf 5534689831825006821388) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490135))) (node (node (node (lf 1204363) (lf 11543085067) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 119860995244116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 134700241125398) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 828752501456273430) (lf 2007253) (lf 2007253))) (node (node (lf 774698310208405636) (lf 327704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957911) (lf 1116992771199778870) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930377) (lf 1130525563401519142) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 891813892429758502) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 1026915279751708712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 9150566955237920948296) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144037465621479582) (lf 828743704423596040) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3473719)) (node (node (lf 2885984291) (lf 8043600165833586163756) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 1130485978969063432) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892553) (lf 675616913140924428) (lf 1892553) (lf 1892553)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 14630469643) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 126458467762266) (lf 103915460010125) (lf 103915460010125)) (node (lf 981901281160872082) (lf 1130496975293464602) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783927) (lf 999900282413105174) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695879) (lf 15301640216) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 8043645209526441345082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 16442327088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 101166478917674) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853246472) (lf 17046683688) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9371806279240076607646) (lf 8265123246295321624660) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6778806339) (lf 828747002958528520) (lf 6778806339) (lf 6778806339)) (lf 3506497)) (node (node (lf 88255274378863047984037892) (lf 8265096202707324796972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 1103490769484300296) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 7969885229540465754124) (lf 15772246187) (lf 15772246187)) (lf 3285391))) (node (node (node (lf 1237127) (lf 17046790270) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 137999715532836) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 999900282681540634) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 981894675969933336) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559963) (lf 9150566947541339553850) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321755) (lf 1130525565012131902) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 909834889216999492) (lf 3391773) (lf 3391773))) (node (node (lf 6241296397) (lf 116554004594728) (lf 6241296397) (lf 6241296397)) (node (lf 14161584323) (lf 1053965465221333078) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 972852292208689160) (lf 59930162274341) (lf 59930162274341)) (lf 3244363)) (node (node (lf 88859811084653856798556166) (lf 139650191573046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972888033719779464) (lf 1103475376589717516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114685671) (lf 828753600833699860) (lf 17114685671) (lf 17114685671)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 9060401176) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 136352327729216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120959836651660) (lf 81371712847892) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056419) (lf 7453376399873705295892) (lf 2056419) (lf 2056419))) (node (node (lf 221195) (lf 125351037157383) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 8486403093894271664182) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 138001058676774) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783935) (lf 891802891542118436) (lf 17114783935) (lf 17114783935))) (node (node (lf 5704458261) (lf 1026943867054456856) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 8486457146985404858440) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1103503968992739416) (lf 69825364451415) (lf 69825364451415)) (lf 3309867)) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 9150639028225121796196) (lf 15369543875) (lf 15369543875)) (node (lf 2023655) (lf 6272559594774731063308) (lf 2023655) (lf 2023655)) (lf 3342681))) (node (node (node (lf 1597587) (lf 12885426187) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 128657088397396) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513254010252492816) (lf 1130507970141470742) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147479) (lf 828753600967917590) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 123151745089560) (lf 647199) (lf 647199)) (node (lf 135802102669479) (lf 8412724203990356328502) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006204616) (lf 1130511270018580522) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 12214255656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309487) (lf 9371954905720602493000) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 666607517010395144) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 11476967587) (lf 8633895976193365557292) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1130493675550572552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711983305) (lf 7969732107153134878732) (lf 16711983305) (lf 16711983305)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 15033524320) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 125359358771296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 1130511268944838682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583256) (lf 7969876227838769135638) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7600842271574581133446) (lf 17046683672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 8486403096093294919738) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350227) (lf 134705073340464) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227927) (lf 118759604551728) (lf 3227927) (lf 3227927))) (node (node (lf 50029859659795) (lf 100061329932328) (lf 50029859659795) (lf 50029859659795)) (node (lf 21475369008) (lf 8486511196778003169364) (lf 21475369008) (lf 21475369008)) (node (lf 6913024035) (lf 7231862342004387381256) (lf 6913024035) (lf 6913024035)) (lf 3195205)) (node (node (lf 125355869642914) (lf 8486529189186280128556) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 134699301863432) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 828744804740546580) (lf 7315742765) (lf 7315742765)) (lf 3424627))) (node (node (node (lf 22541666164741) (lf 981886982677020730) (lf 22541666164741) (lf 22541666164741)) (node (lf 35737416622121) (lf 7822257256844736544822) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151174) (lf 1103489671851704356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 828755800930730020) (lf 2056379) (lf 2056379))) (node (node (lf 5570224147) (lf 1144024264971190296) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276715) (lf 8634103149472806371386) (lf 105015911276715) (lf 105015911276715)) (node (lf 794717) (lf 138001863278660) (lf 794717) (lf 794717)) (node (lf 3522845) (lf 909835988728627270) (lf 3522845) (lf 3522845))) (node (node (lf 156136825323532) (lf 1144030862041055272) (lf 156136825323532) (lf 156136825323532)) (node (lf 15235342531) (lf 1144039658134208598) (lf 15235342531) (lf 15235342531)) (node (lf 13134604253569890156580) (lf 909828288926007304) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244369)) (node (node (lf 127005875364007) (lf 12482953274) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 1130507969470382092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007735) (lf 828755799856988180) (lf 1007735) (lf 1007735)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 136347495104523) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 119860189937736) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 972858891627593748) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 909808493958610964) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 1026940568519524363) (lf 1269899) (lf 1269899)) (node (lf 34638307680279) (lf 8412670160794827784246) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287234073) (lf 1130512369261789222) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 999889283538616356) (lf 3187075) (lf 3187075))) (node (node (lf 14228299922) (lf 1144042956669141016) (lf 14228299922) (lf 14228299922)) (node (lf 96111964126363120197550110) (lf 981894675970048072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 6272523563778688778248) (lf 123710025195727) (lf 123710025195727)) (lf 3178801)) (node (node (lf 12886196368) (lf 125355869110316) (lf 12886196368) (lf 12886196368)) (node (lf 13490495621) (lf 137999716098084) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 7231790286609372577804) (lf 15503777959) (lf 15503777959)) (lf 3490139))) (node (node (node (lf 872488965) (lf 13422362635) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 15033172054) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 134700241387542) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 101165136478230) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 12214255640) (lf 1302673) (lf 1302673)) (node (lf 135802505322663) (lf 8486529194683838267446) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189259) (lf 1130525563669954602) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195149) (lf 7453376409769309945894) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 14227767336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551866527) (lf 9372062992111659581512) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401323098192) (lf 6124994647185017716744) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3244351)) (node (node (lf 12013854883) (lf 9371783753541599313964) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 134699301601288) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930564976683) (lf 828755799320117260) (lf 59930564976683) (lf 59930564976683)) (lf 3408231))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 1103500666297057306) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130777) (lf 972859988790345750) (lf 16712130777) (lf 16712130777))) (node (node (lf 5435957261) (lf 981884780365135896) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 981886979388653626) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 16845832272) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 999907975236206640) (lf 3424537) (lf 3424537))) (node (node (lf 120407194820755) (lf 1053942375476805672) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559225) (lf 9371999948313946046548) (lf 12953559225) (lf 12953559225)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 125355869642884) (lf 116560447045686) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 1130522262853320712) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089195) (lf 675621313334919188) (lf 2089195) (lf 2089195)) (lf 3375481))) (node (node (node (lf 40134926082057) (lf 1053944576715079738) (lf 40134926082057) (lf 40134926082057)) (node (lf 11215841098488869093392) (lf 8633913996089433210934) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106603593) (lf 134701180911652) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711434936395595868) (lf 891802890870849572) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10403094675) (lf 1026937269984591896) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 9371846814931498893376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810651) (lf 138001997496390) (lf 1810651) (lf 1810651)) (node (lf 3162407) (lf 111063023091786) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 136347495612456) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 8412724223781565628506) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 7969849198544423469064) (lf 15369789605) (lf 15369789605)) (lf 3424597)) (node (node (lf 1035927981531652230) (lf 126456320278586) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698504387) (lf 1130488178797658132) (lf 14698504387) (lf 14698504387)) (node (lf 811059) (lf 81369229557780) (lf 811059) (lf 811059)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 9060401192) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 1130493676490096662) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 828747003898052630) (lf 958565) (lf 958565))) (node (node (lf 9887652990688889487364) (lf 1117015860944044043) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 981884780365398070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048137830297449857048) (lf 137999850012710) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3318163) (lf 891803990382477350) (lf 3318163) (lf 3318163))) (node (node (lf 30238247673875) (lf 864785690750451752) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115691405487) (lf 1144024264971305032) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612367) (lf 5534689829625983565832) (lf 140202699612367) (lf 140202699612367)) (lf 3326257)) (node (node (lf 123158188507280) (lf 139649520484396) (lf 123158188507280) (lf 123158188507280)) (node (lf 8412670170696942895236) (lf 138003608412254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 7969660049559096819724) (lf 1892581) (lf 1892581)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 1106006) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786243596) (lf 16643981398) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 1103503964563554326) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 855785094336987158) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 14227767320) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 9371981917422762115126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 134703462531120) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 972868784883367974) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 15301640232) (lf 48929945329673) (lf 48929945329673)) (node (lf 9371810785588751548590) (lf 1035944469373567060) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123709958095064) (lf 7231799291609604079624) (lf 123709958095064) (lf 123709958095064)) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 8486367059599694495788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 1103486371437723656) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288167125515646877738) (lf 891813890684928012) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391851))) (node (node (node (lf 188423) (lf 15704612970) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1130494776941264932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 828753601236353050) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 102260353220632) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 8265123232001670463546) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029609626) (lf 1130512370872401982) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 891817192172601406) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 981886979388424232) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 1053962166686400598) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 765686706665242632) (lf 15772442787) (lf 15772442787)) (lf 3342663)) (node (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270277) (lf 1103463281961631756) (lf 14564270277) (lf 14564270277)) (node (lf 1892559) (lf 828752501322055700) (lf 1892559) (lf 1892559)) (lf 3473785))) (node (node (node (lf 79791760605869320014209030) (lf 1053952273028038728) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1466419) (lf 864791189785149494) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1130525563267301412) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007229) (lf 891813892295540772) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 123151745466392) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 9371927879724791709760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1130525565549002822) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 7969885260326791331908) (lf 3326247) (lf 3326247))) (node (node (lf 1302683) (lf 1117015860944044072) (lf 1302683) (lf 1302683)) (node (lf 55531042054213) (lf 9371972930014716657754) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 891787498379329544) (lf 56631493189671) (lf 56631493189671)) (lf 3359063)) (node (node (lf 26940786663433) (lf 109964048269376) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 1130494775867523092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056437) (lf 891813891221798932) (lf 2056437) (lf 2056437)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p32981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ae335906b13c541c63158650a0db1fec3c9c7ed0f2541ae835865f20e23e3c83687faa0e319b43358a4920df143c51e506d8fda1cb481f506b8cd619a453447db8fba1f6a834c6c501611dd63f68774a0cf19ac4a15065845232b2811c0610cd619bc7e381e52046311a831cfc7061e09ea345c6350a0e1a2a82fc0970cd619bc82f506183120d1a82fc227044a00b40648faaa0bb05fc7e54fc5830e3f1281fc28106260b82810c0e11ff91fde3fc87f71f3d3cb67968baa9ff3095412b8c829fbf017c65b8cb11fbe05ec7fc5013883e107481f42ab8cd219bc0c682ab068d1a7e06f869e9f7b02dc05e8fbc9eb719a433590130bd90cfe135825700c219a433581a9067e104c2f6857d1eb6408282dc0b11fca1c22383c7e50e0d41660258086a0af19b43358cb31ec232c282ac09904c619bc3358225045208ac0d1833ea0a7060c7f183550172065a828c0b1209f402c7e3504d8faa1bea825cc2518022ed409c8126a09307ec0ff8baea08f06341559042a08b1f54356504380ce04d2820c66d0cd62f347b08bc8a06f01840ff9036a07f326c7b08c96a07b017c058900d02551cae3fc872aa077032c1a350118e12404413b50398092020a81bc03900f140d633786690c26181c0c18fe305860d1a35bc7e70d6d3f067e08276a0670a4c7e34f298bf619dc79487ca8d4f1a9c34550318c3a1a9c7cf501f99ee407c686502f8ad63f562fd8fd50f5140b63f38708a017402c37d502b80c2408280fc427203d400e35e87e50d691a7e04a8047014d1a5e37b86fd0d2e1a7c354875d200540a636080b0a007400c03e50278faa1d62812c06100c6325a811c1a3045140860d481e6a03f19b4334852ca03b00b4114501b80c219bc33581e51f8e068c655826304513f1604b8fc4a0333d8467f4fdf81ca03ac7ef8c46a02f31447b08c52a02b01e40018126a027104c80350118fce1c62804d0090161403e3ea86cea01b1b3c805c7d50d81402636186d1024d401e05886c504f21c7634f871ca00b05cc0bb8c40a007001c1d55001811e02446234fff81ba03645e84ffd812a3ef2365c7e50d953fee03c80b11f7f3efc3544ff988da04aa370c7c70dc11a7614983491fe90cfe12b80610cde19a40588fc30d820d2434e833f0df60a4c0f24ff786aa065a7ebcfd70ded3fd613a8f5903c93fce3f286f69fe31f9c36e4fef8cf619bc335824d04a202641318fed835e08a27f5c4230a593fa63f287549fcf105c031817701621af436086970d3a1dac3ac842d0a020ea27f2c7e70d7d3f8e337866903060d541a14fe181be02027efc1891f553f7602880a69fb7049c03c8fd98d963f5e3f286a88d931f9c3644fd58ff21f2a0ebc66f0cd602640eb4f4781363d1a7e9c69f0df93f463fd87bf8fda1efa7e7c6fd01621a7c3624fc58cde19b47e241d784c608920e7c1cf003a075a7e6c66f0cd20aac1aa833e9f9719bc3368fc9812e05827e3c1a903c93f1607e81629f8709d47e0c0b10e2e3efe3f286bc9f7b013c0534fbb8cde19a47dcc0b701720d1a7dbc45b02313ed60348267035a07ca78bc62b0d123c5c3274fb380d60d8c1da4fb1803e00c40e64faf8d121a9e3fb86a70fd31fa433b4fad81c602027d5c66f0cda3ea604b81629e33109c29643418c563c6219fc34101920cfa7d3c0cb06851ca6313839309fa1172352c6a50e5106e60db81b90c35194e228877b0ca61a8e35187e09f4b189c3414fa386ee10427d0c62d0c9d3e7e3158f889f3b1a5c3b5842e9f3718e41d2846e9f3313bc29a4f9783220d0c066852a9f2b190c31182c90cb93e4e7a580329f2311d47c54f8f8c6e1a2a390c7f90e413e363ba87ed0f3d3e2e27685349f1319843454f8789ee1a0a3e7c7cf0bf51dde3ee87768f231e443fc86e48db31a8c36c4f8580ee12146a24f838ff21e42350c6a10e4a0a7a7c0c46f1eff1dcc3bfc7f90efd3df633782f905f60a341114f7b8c363de6016802f0ac13dde0de826504453dd613182209ee709841114f7189fa0e642044f6f89ee0fec2044f6d8fb61f743d04f6b8c4211dc21b844e9ed306c40d78f569ecf06bc12082209ecb109c79f4f6386460be2043c06507ca021a7b0c09b08420dac1ff4f5f81ea044a7aec113005a074a7adc2771eb31bdc3f2871685fb19bc18182fc9eaf19bc17e4f55816e02ec2924f538cd23d4618286829e9f02ec0658198876301ac1d8408380ca038c04146d18f8e1b422c6c58d0b2a186a7a6c6770f5a1f743f74f4b836206cc30d4f4980d610841d84f4788460ffa7a2c65b09653d0e21580ce9e8313ec2064f3f830a149279ec0e30302066279dc0e31e73019404043e181c601941f08082822b03d408a4f3789f610420d0c0b5018606720cdc1a1016e066a79ac6230c7e1972799c0c903392bce334866b0cde2bca798c06507c60212797c7550fca1daa796cbcd09822f6a293c185033214e434145238a4e032c2914f2b8cee0d2c3f587ed0e813ca63fc87e89e4f09941124f25836a0882791c61d0ca215ac790c7d90f571fb43d54f1f8c22180c78ec4fb0d053c6e27384c69e3319443448f178fae3c563fc87f69e27187431784870ca53c46082815e9e1f187431886529e1b10fc22080329e17199c140830b05bd3c260da826103f13c1e27386650a0210ec2624f0583be080a327c61d0c9d) (ReplayFast.packedGroup 6 0x8a461181af183e07f48458737011e05c402e86690bda15f44a486fd04be40d461746fd9f9e079a362c50d030a31048458c230e6e05fc60d808f02e2032c064805d0cd219ac12d85ed0afa21ac0f386fd0f321b14058894981b630e2435c1ff18511cde06480bd0cd619bc0d181a904523092286c6130c0e0474563850d12920c2414c82c710d629cc53d818519a203ac14c825f019201744ad82db063207940d28c66863305c433686fd0df61e643ea86d30e6e04ac18c85070a1e2a040c98aaa94f72b1c286894905320474309860706120b1c435825f00ba036406580c90cd219ac2f6857d03d33d640f44a7384be05fc06480bd20461bdc3f287171892036413d486b82fe07fc62481fd03fe0a640c2886b0192256c16d8c6692b719b43378a7b14e52526563895b211e05fc4ad8c4d158e419408e80c9030a2524286805d155a3fb406c909e97df08b45f78fdd18d9427e12b80cb019219a433585ed0afa079c7accf5904f5143608e817f019214340c2909f206a313284fc50d158e0474064909f03fe40d465e509f819204742868949158e256c556909f04ae3fb284fd065011e05c406580c900ba19a43358ce301b6106483cc0b10d821f5437d8bed03cd41ae32d82cea0271fb45f2c7cd0bf52ab683280eb011e05c402e866d0cd62ab40f286fd0f321b14369812b08da337c7b08ce1083a02c406d8ce2955b095c65e495b823a032481a4949a06a339a286cac7023a184c303830905320b1c286818510d619a4337895b061a2522435c1ff19a1143614c8aad04be19bc809850d061a2f92286c17f02e2032405e805d0cd221ac84f850d20f202c436087d50df641ac811509f8cd22aa283cc17f20f1404e556814d14f719a43378a7b17cb143c5384ac7823a05fc06580c9017a19b430986070cd219ac3378c45206a06141638c93194e2b1c57f84c119363d841ff8c97006211b41148c8305b629c41878adc95ff19b4334866f155a0c2c1878ae8958f061465390130192047481a8c9302fe31140478171017a0174335866f17ca320c112822b190e036412c9006950319b4334866f15022bfc1898ac697cb032408e9035192609740c28ca72026321c0bf8c45011e05c405b80bd00ba0364803822b045e08b45f28fdd18bd427602e81fd007601e284dc0cb019219a433585a50bd94266822871aa0cb032405e866b0cde068c0d49064a0d705fc835509784ba095465e50958b3a17b2809c66d0cd6404a849c57d03e5424606580c90cd219ac80ac5930bd93f6e02e90150f321bf40f2800f000a3f6a80ac05d0d621b4c80a500ba01607a2556c66d0cd219bc556830d14e51ce63e38738a11f07fc65e508d81621af43f2871704f5422e336866b083a107c61a8f6118613fb665e829918512fb62be85ec80e701cc0ff8bed19713f9600a80b11fca1a62387c7990e1d319e335866f18ce32ac666c0991fd92fb6039864d17d9301607a8bfe8267019c0994bff80ce063c0984bed83fa07fc03b8c6717da32f41aa82d497db2ffc602813f027233346148fc503023124184866f02ca2fb407090872106043c0cc89eb094227b25ffc30917fd1d463ea8750a113073c0e99053835e0932039cc8f20a601cc647864d17ff2ffc801c0f51f9b019c0c081308ebf1cf43af4bff8c26181c16382d080e7323c3268bff0272308c7e28c4500e605945f24ca3a00602c2039cbff0272308c7e28c451f9a324c0ba808f027e328c039807700ba19bc643820104b2317c16a82d106920a4c8438c8305b627ac18b83d90e76327c64b8799082e41a2843c051048606bc0e650858d7e02c2841ccab05b632f2840c09910ed41fe7df834ea0ef19341685073a08a1ae2838c2db041d419e273843b0a02131a62cc501170d310e048820e84072fdc10187030fbd2fde30e9070964b09c41a74917a0ba0582485c67b04a121de335866f20ed204e3fd872d8fda1cb20b0cc5917ee05845d585ff80ca01247d641618cd628f48338c49189617fc32d816103fe31141568c1b0cda19a440985230962316c1ec846d18a1204e833881300ee312462c8bf70402310c02a866d0cd219ac29d811b18b6128459a850f1649204e62490670402310c62c8bf700aa07fc62281ad1896074c2bc8c4f007a05848398c4d055a306c0bc825900ba19b4334866b122e204c485850f18b6061429d88768bff31248338201188631645fb805503fe31140d681d30af219e42ff861108ba046a83ec7710e7a1aea83dc055022541e606d8c54a0e70aa4839507580963cea7dfc7db0e8531660b090670cd6312c83a8bab11963efc6218065189207ec62282ad183604ec0718c5907ca02227dfd0751f7e2eaa83bc1b504c208a27dfcfbf1e7541d60b08c4b20ce19ac465813918360ab4839cc4520d707fc6244fbf821219e42ff866b0c2201642308af39196043c5174adb8ca2238633b87d90fda1faa381c7c90e05058683581610cd219ac839831314d121de33686690a52104c2138c5518a2036c1e280b11f7e01ea439c06701ea04ca0b0c8e102c2306c43b8c5b031e19bc3358873026921de336866b0cde2b9483a8af282c319ac33788770cda05fc0b046538c3a10e424984e90ca51a8e351877a94ef3db429a48e18cde19ac53b88e1024a2b6a835c66f20d619ac4fc50758a1e2b6a839c66b13c5)) (q (ReplayFast.packedGroup 6 0xfaa828c17502ee339a60dc6c10faa1d6435f87e70dba12fc60d905119c1402e80580b0a127096c7e343eb87d60fb2848c76b0865423e3f387648e6f19b43358419082a1cda83cc05d01621af43f286a900fa001437e50658fce1d941f6505182ea052c047801106c2054c16d8fec90d702c4806812883d3143402e86690cd619bc1358343068e17b41a482930afa16444358c9703fe07a281ac2b5068d4056336866b07ff026c1ff4cef84d2405237bc09b0cda19ac21183ff06ca0d6c017802504ba023c286805d193e332467781a903fe00f41e0807d0d521f9434a86f7002a3f1c0758293025e30e280cc3cb08592a061348a80a02f01742be86fd03fe21aa60fc175011e307a7f3c4171969052e682814a9fbb0a647ed4fcf9f9e33cc20a8cf69f9f106c20b8d009f3b096412f8c869eb319a433582650b2217b2797c05d0cd619bc64b8cb119820264132822903fe068c0f34d058cda19a42868cd499e319b43348cd5885614b260fc0eb053240f25cfc05d01621af43f2876b0d8b0f1421744b9806e027a0a7c05d1f8e07fc662414b8cda19ac25c814b01363d8421283ff19fe0d6c1b28cf1007a0f04686808f00ba036c20b814f04a609a41358cd1194e339c0ff817519d5053e20b80db0cd219ac2f6857d085e3cbc60d414b8972341425d84c3173e0534047805d0cbe343406d84150296094c134826b04ca33446538ce7196e07fc0d4817501621afc36087e70faa1c2437d8fc104263f1c11885b90d89052e25c8d051a1a105406d850d00ba19a4337814f029632dc60f80ad02ea4014673834706860a4c15a834919a2329c63fc1ff18e9307e334866b0bda15f425c8d05183e31fc25fc41500ba0d8425f4c7f8b2233fa60dc05d097f0f141d5414b8cd612e468680db011e0174337809910ee08941148ca7045606bc63f81fd19a2095c0a58fc0829f12e46828d0d018210a467f8361078a12fc673814f196e306c832900498eb3d647e34c1b878a12e468280db011e017460d84151739307e682841501b6023c02e87590faa1b040588c1b84aa33420a7c50d0cd219bc1a382931a1a036c047805d0cd621dc1148ca7034606bc63f81fd007601f435487e50d2a00540a79050897f12e42148cff078a030420a80db011e01740ba84bf196e09745cec0b11f3a1af225fc05d0cd619bc43b8229194e06bc12f8fdd18fd12e660f826b04a6033405f84c10cda19ac25c8c1b19c2338c1ff835b1fcd12e660f826904a6033405f84b9097e13040bb814d011e0174336866b18ea2e747b083ff06b60d9466a8c9f199233dc67781ff01b2107c01e83c119d73f3c0584cd582ee023c02e80db08323f9c0588ceb0d7a0f2c7ce4b9d80ba197c5ce8d01198a326c06d8419035207fc05886fd0d7a1afc36087e50fce1f5438b87090df609dc10981e50b9e152c3624c75983e099406284c102ee405a60fc50d0cf219b43358c1f18ea026c83c4c758cd219ac60f85ed203213046708cd50b2640d260fd01918ea13040bb808f0a1a19a43378413085210946798ce119aa34041a38c1f01b60a4c075846d207a09546624c75898205dc047866d0cd219ac63a85ed211e026c81183ff196a415c1ad8fe71956164c7fc508f99c2340465980db0832026443b8c9b198a07fc82a4c75811e19ac33780c1082610946708d011966036c43b8229193606bc63a81fd20aa331280cc50d0cf219b433590190136109483cc3ff004a425280cd01904ba42442608177029a023c02e86690cd6307c68080db083202c435e86bf0d821f943f387d50ed61c243ac86fb20f217b42be909319e62a0464d8299035207aa83ccd0108320304063908ea03313040bb808f0cda19ac80c9079213f026c212802507fd4246033814d0a1a19e4336866b20f20974848809b084a0ffc84ac0cf06ca03842085091898205dc047805d0cd219ac68080db083202c435e86c10fca1f543b58759212217b42be90930b2233ca849c41901b601741e284330a020eb2848c08f0982340406d817700ba106405886c10faa1d6435f87e70e12019c060908f817610a467983c52122423c107509180ba068c00981a90756424c64d508f8cf208ac84580a700a61022845c679081941e62608177011e40648119017a02e415a80cc66b0cde34046598419013221dc1148fed034606bc80c506585563372828cd0d011e10548328cb704b64142832cd0d082a023c82a8cd099ab338413582ab19a9408e33780990cd6099411480310cda10941ff501980ba19a43358cf31a02326c63a842901b6106412f81fd20f1405e20f84c1011e143433c866d0cd63fb404d842507fe00c41ad83650822405c0708fe7019e099465a4fed80ba19ac3378cb31a02026443b826501b63fb27f3c08f01b60f147f350178cd619bc1298259045232aa7f6c229078a326c0d7825f18ea3f7605881fd00763f3e360904500f9308e8408cb48d8f1b1c0584c1f9882130461a4c1b8cda19ac66f8ce71ec213046704ac788da30d2556c29303e12aae822876e950319a4335909487d7097416d80110026054c1f5821294f711b481e450da1221432539c6bd0161256e84b8259195914360c0850c929319b4335841d083e405a435c59119811cde80c8d048d8b0a6c14a8f288a1b14340bf8c1b030a310405e80cb0cd619bc06486c5184a) (ReplayFast.packedGroup 6 0x19b43378cc9041a327c0ff833f12be082c4bd40f181e233220a7c14f017e01cc286866d0cd6338c13e8cf71ec2340420e901e84fb02fc209820d00e6106c20f8d010dee34320a7c0bf01e63f9c82b841d1a0a32da079c41320463d647e740f1996a098c07840bf817e03cc039850d0cd219bc1358347029e095413e8293011e327c15a820d1872429c85280eb02e629ea13ec0f3029e09542868669017e19bc118c26b068e0a4c1a1834903d3017463f414f817e09ac079807301e31434334866f068e0a4c1a1834900ba19ac65a809910ee075c1148c9f0456068c0ff82571fe902fe03980f1011e017407980bf2102256c05886bf0fce1c2436e8c2319c601cc0a5808f0cda19bc16d886f02a6003c074820f045608bc1168c1317e631e410680550176029a09ac05d01621b043ea86fb0d7a1f9438b81ff20c503c60ba8ce2817f02fc0798073029619b43378c9f01e2338a05fc0f300e619ac3378c9f196a338c12f809904ca08a41128175034608ac05f40f3999201ce03984171a0a1cda078c1ff215102fe047805d01621b043ea86fb029607fc7e181e505262bfa039c1350a1a19a4337807304d60d1c05f820d0552334a05fc0bf01e207a47fc82571eb2325a078c50d0cd219bc13583470526023c02e842b0852325c67f81ff04ae05dc82a80b1209e32c205fccc108523d6454081e9055632aa039c1350296023c02e814f00e64204106895b08561094214905119e6337c1f58cb080e704d40a7850d0cda19a435690a3026a053c356808f00ba19a4335807319be324c7ac81ff04ae32b40d490170bda02fc05c8fc1045608bc5f74073826a053c0a5808f00ba19b432f86690cd619bc12c80b10d7a1afc3f287e70d521b74384827d05b62b94574807302a60f2c00780f301e2083c118822d0eaa2b8c2a586330b061ed43db87f90fda1ea43e6856d0bf62b845cb857917351d562c89017192d09f6047805d026a053c12c80b10d821f5437d86ad0eaa32c413e806b0b220eec1e583b306c632ba3aac6690cd609947ac85ed0afa3cba356c14b011e0174335866f01820334215842920a2325c66f825f03fe02c435e86c10fca1f5438b86fb1f8209ec1158aff044a0a4c7e38cb0829f052c047805d0cda197c334866b0cde32f46608b9902ea3d842148f59198a2a046559083190e3e740d48ae515d2405c05885b915c61afc31987e70b061b743db81530fda03cc0788be4826b053c1e2814b0cda197c334866b026a0c2413585ed0b4e167c2d28b2916462c9c30f8340826b053c106850d0cda19a48518134841b19a43358cee826b053c1e2808f0a1a0174334866b041a425c05886bd0d7e1b043f287e70faa1aa436e87590df61ab403982db192607fc83c8fc700fa01fc2be8293000e17b41d480c5024a04d461740738296023c02e866d0cde2b340a9800300fa01ec2d8807315cd1ab6047805d212e02c435f87e70dba08240a5850d0cda19bc841886d02a6039407590aa841b08343568f9d04ae324a356c20d029e0f14047805d0cd219ac058827d204609945f68c1a84fb023c02e80b10d821f5437d86bf0fce1b7435e87e50e2e1aa40a58c83195a07fc03e8003000a054c0f2830b04f5083665e8cab20463fb20a7c14f019a1434334866f08560834828903520090836212842b029e420406683c50296143402e866d0cd219ac337827d06860d1c1a4829305520ad43aa86ad04aa1d945af820d15ad1ab61e2808f00ba02c436087d50eb21b3c84a876519ba1ab4563476599a211b46144755874232dc6598c2506c23f7c23686d50ebe0ea213ec3c5011e01746008425029e42040a5808f00ba32b46558cb304b241920a7c0cd0a1a0174334866f0856053c056817720a2329c6688343068e07fc1a4829304fa31d465b427d819a0304335866f045208940d1822b1fe9053e21580cd011e143402e86690cde2fa41a38293029e329c66881ff04ae02c4827901a829f09f4104814f1ff20aae12d8c86829f09f42868669019a19bc5f4834705260d0c1a48425078a023c02e80b10d821f543ac86fb05561ab40a78c9a8d5b023c02e80b10d821f543ac86bf0fce1d9435e87e50ed60f140a58361097e0fc42be8f5b041610cc2978ade8557033402e8cc506c20ea465c846d055630a213ec66f019a14343348be906860d2421280c1078a023c02e866b211a08a4112802d035e08ac80d875504ae317c01d820100fa1ab43ea871b04f91d5606680c70a1a01746438cc518ce0d8401d81fd00fa1aa43f28755075211b4855c1311851406e33580cd018219bc286866906860d2484682250456109402e80b10d821f543ac86fb20363d6c7e1857d03fe12fc64d501b8a1a19a4066866f068e0a4c0608c8718ce07f480d508d80ba32ac641825703fe4232854c2db12bd2fa621280cd01820f14047805d0cd619bc8548be9045206bc7f68c93197a31b412b81ff007633aa7f6c14b011e01747ce8fed20cb02c41b09064a1530f14047805d1803425c5ce4be98176023c02e8cab195a320c12c81ff01621af43f286a90e2e01f413b8037007208ac5f48ffd1801429e2148cf6a14b10ac6865065a0ca1afa851c52d20a1428604a809b0819334e2148cd2a12b0ea40088361025630d256fc66d0cd219bc5748adf0a0e2b5a1f5c0b10d7e1f9c36e87090eca))) (q (q (ReplayFast.packedGroup 6 0x1a6e3fc869a8f371fe43de47998ff21ed239ec73d0f351e3e39e878e8ee31cf43b847538e7a1d4a2e9c7990ba51bd63cc86f48f1b1f1c3c646998fce1a623a7c7e70e9d1bc63f386f08cef1fd433b47eb8fe619da3e9c7eb0ced1f463f886768f971fbc33b45fb8fa617ea3e2c7d10bf51a6e3e585fa8ba71f142e940158d36005234cc69900291a5634a801496bf0b6c0ba825d062d2c8e13185d7064608a257fc06121252ba633290668d1719843454ae781323dda571c0991ee52b8604c8f7495bf02647b341f180d207c20fcc06903f107d603481f483e701a40f941f780d207da114c0990451088604c82208447026411142258132089256bc0991e49089e04c822685f319bc17c46938cd21a4a22fc62708bd137633684dc8b9719ac2e544df8cda137a270c66d09c1136e33684da876701ac1d9413780ce04da044c0650111029e04a80a68263019c098457b8c4a15ea231c62708c51176313845c88c3189c230408580ca021232ec6230cb90bfe33782fe85f719bc17d42f78cde0bda566c0971e21057e04b815e82bb025c0ae44e38cda138a1dac06b07690ede03583b6958f01b48204aad86d63d221f0c04d07c12a060348f0894f701b45ed497b80da2f5a4afc06d17a1256e0368bcc929301b45e4492380da2f1248bc06d1771242e0368bb490ef01b45d9486f80da2eba436c06d174d1f360368ba28ed301b45d5476580da2f023acc55d00651c4e3e487128eab036481b473b860a092239bc181208502fe0338181017d1c2602380671fc11bee1828f1c8def07ec13b46dd830a065a218c76b08611b3e02781128d8b061429d8198877301ac1dc46c3830a14b2360c45902351afe29d81850a551af67a7852a8d5b14ec0cd469d8f321cea309c68106b116e639e87688103417404045b780da2ef22b6c1850a7d0206040850d003a420484580e1012a19ec28681ad0492029a286c269097701a42b644b78302033a1f5c1ad03a50cfe05b80bb0a5908c682d821281e702647934081810201b41188baa810303cc6708081030a33c2040cc9319ce130465e806d178241d463681fb010232f4636867b0cda32b4124822d12450c6613285ec841b130c25d8f288103038c03280990cd619bc83a820d01010aae0708196841b0074023890b044d03ce079867b0cd6083404c82650cde089411481af04a203840d180231f3a184c3038669019606042f682c70afa0aac19f8185030201b45d98f2d17b641245d3806115fe079c0758299063103ce33d866b041a0264132866f044a08a40d7825101c2008c00e8f9d02ea023c07980cf085240941f58fe10cde09943358099045206bc112822b00da2ecc7ff90491f810fae0368fe117710aae011801d00da0aac5dc433f808e0aae2d38084841b01b41068231179902c636180b0841b0834118d08b041f011c0328fe0841b3e740ba808f00da2ecc5e88bb51772018406e841505b606a405886bf0fce1c24107822b045e08b45d08baf012a014407080a68297008c00e8080825f328c04f40bf817e04ba09ac067026202fe00d8fac811701340454073819e009c098406d867e01b4106833f017e02a4056806d00e6143402e86690cd619bc6228c4903fe04d404c81d704c608a41158343068e068c34e413580e602fc05480ad00da1434334866f0462311a05fc50d1f961434036814b067e02fc0398c451892095c09a40bf8a1a3f2c03680bf041b14340a5c6690cde099c1a382a900e6312a05fc0bf0a1a052c7e58073188a095c624414b867e01cc6248c53188a052c20a8c54829707fc0398c53012601b4286805d0cd219bc05890550d82311c3ea826b0df640cc1a3406d80e601b419f8c4c80db01b40a58163884a08320a5c66d00da01cc286866902c63fac0a5416380da3e7409ac66b0cda3d84039850d00ba10948119015005e0d947d58c4f189231446229001007a0f0406c81ff00fa1aa43f286bd0162105c62a40f1845609da036c0730a1a01b407882ab00da03c419f8f9d00e61434336866918a63114296807318a23d6462381a9122e16dc2dc8093189207fc06c8b9500ba19b432f86690cde052c62d89490dfa02c409a86c10faa1bec7e08fc7041618ec14a8ae9097a12dc79440f18a1a3f2c036807318a601cc624850d0cda19a429680730836024c12c80d900ba052c05886bd0fca1dac3628c5480db01cc286805d0cda19ac33780c1018e0334209842b085202fc0a583eb1f8a058c01680e501ee08a4078806d198233cc6188c0b012604e405886bd0d821f943ea86a90d9e40dc0938aad192d01b633780cd018219b428683eb02c600b4063806d0adb164c0f940f1a12e256c655406d8cde033433580c10cda14341f58163005a08a407b80e51f8a01cc215814b017e104c02e8f9d00da024405886bd0fca1aa435680f1198a326c61a856d18191ab605f8c9f1872304c664856d827240da078c4131f3a01cc215814b017e03c21f5c0730856052c05f8429082631246298c5518a20964078433f8a1a3f2a0a7c091207901b620980cd01820174036814f1906309404982990162403482542ab95023f2c628427d9fd21aa20a7c0730a1a19b4335866f18a632cc80e8162829705e40be8c411f8a316a078c093173d01ce03980bf81b2036c664407380e602fc0a780f10cd6104c057814b011e) (ReplayFast.packedGroup 6 0x26401481d3049d42ce250845ca1170c1484550b189e61a0a857c61d06260d02856c6250d0542ae2a2856aa153026c04b851909bd429e21c8450a12f026c04b84f5212d20f6406810f1079429605e80b30331428e21b847b08a13dfe278863d024a11ec08784711efe114284bc43d09c142562c5861aa1271f443d78568a11b1eec2de4cc1998216f2845c09501320932841c6670f491a8635087fc853f0a7c352c6a50fc541c601b807b20e612e2836c6a308a13d267a4844ea0cf187432787d90f561e942f9856aa0c709840da81f2a0b717c42fa846e837b06ec0de861aa0af1e4c3cf8534a0ab024412a9068a0a306b40f9504f80c2069434a504b812610743b1504184be05f4814503f83fa06940e2503781b2036c73c503583120bcc0ae50338c661a22818c183019d40be0c280cea03f3bac1e58ef8a03b10a41db501b835e088280cc3551da11fde3fb87d6a02f3c8432845718a8a15c2808cfed019e025c7ab500d9b3e04f46c3500ba0da131a802c2cb0cb940060708d9c9c9f0f3c1e58e4e9ff32aac2174ff58f461faa7f6c09904c6033a7f5c1031f5121ae02f886a9fcf15e40e94fe180b200ca7efc3051faf028c1264f5d88423d727e7c18905e6098c19e4fcb85e62b827e3c31d050e0bda7e2c5110d0d3eb62a1856a9f3b1e643d44f8f8a8640ba7bbc5350f4620027bac4f90d053dce27c845c823703dc0ae41178236006c08b4f67887a1ca27b1c43d08b92b7e1328ade9ebf128c7974f5d86d60eca7adc5691eb31eb43e04f498ef61faa7a1c5031e63139c29a4f2f89ea10f422f4cb58b9a32d2266c50f09993cb621e84609e4f0c341714f258cd61a0a788c4f70c560fec78884da9e3710f41cc84609e2f141c23f85349e2313fc3434f098eee113a686c7d10f7616fa682c3990af5340610d82fc8e5f1ddc3974cff89ee0fec26d4cf78dda1faa679c62b0c9e1f5c678cf150d0d33be28184c899cf1dec3f0864e99c7023c0498cab08721e543bb845099c318ac3274cdf8e9e1db266ec43d09b5334e1818682995713a46554cd18bca033a664cfbf06993316173868299831eec3e84cbd86120d3265cc21b05ed32de0d78222996b024c0488cac996723843274cb189de023c046816a995f1f6c3274cad8a8a16fa655c4390995329e04a80e1019d328e00d81cc993f1a042044c9b89ee138264bc36307a60ec23e2c5850f6a1f1218dc2db0635324e1ff83651e6d321e02a81d284fb0eac13e807c89af05fc26b4c838c4a074a63fc0fd026531e60c380fd02b9135e26b8acc98eb01347984c6d82f20a640934c6781ee317e0bf815c98b7035c020809e98ab05747e4810509b5314602583e50109313e0c681308eb3157c3ac4c4d805e03e407d82b18b1a0ee2153c2a705620dbe1b7836d0c3508c6048825d05b608c2625d02d0425312627d8408988b3f5c0f34c419e76060400d813098733f5c0f24c35809e3d7a618c3db010930be033818d019d30a60168112984b0f3c03d86b30ee210ca25bc067096d308e0648196983f0c840674c018322300260dc35d0751304e2ec80ce981b0d9c1cf4c0b884e0ee2600c26b1e852fce21383b697df154c2e54bed884e0ec25f4c4fd08bd2f9601881d297b716441dc4bd7848e1a0a5e8c36307612f363b186c70d521d7c03e8bc9800e0ea25e2c6230d051cd6236812a8bf71cd42fd4bc184d60cf25dec36307712ee627e8682976b411403e4bb380963ce25d7c349033d2eae1ae83aa974f0d541654ba380a2038412380a697431a441358344973f15e41cf4b9b831a410a5ccc2d706920cf25cbc6b7013d0da633b874906990d9e1b483670c352e560bb876294e7060c0cb421184aa08b40d3901104211fe60248f388feb03d409847f3877612c2162c02f02610af615e860d05891c363868739062d04be046812e8dfb018437e47f180c2402a353c6610d4d07a612b81e88d2f018c34b47ef812241c23f6c0db20311f9e12f8c1e8fcb198481843418cc20d023eec0551eb912e604684b88fab199c81f406d80da3cb23e9c05503991f3e3308f168f9319847c747c78cde3d8a03ec05d00f901e602e807880f7017403d407f80ba01fa2e0c6630b8116fe33185be8b7b198c2de45bb8cc616ea266c6650999132633284c8898b1994262456f8c3e15ba2b8c61f0ae1079603081e4813f023404f4211812208420a9c08f02a50eae03183aa87df024c1f743a980c60ea21d7c063075d0eb603183ac83d701840f541e780c2079a095c05f025504a602f8128824f017c09343ed81260fb2229c62108a5114631084508427024410943f181260fc2328c61d0ca11a1e330868685bf199c16f44cb8cca132a263c665098d1f0e3328f1a85cb199c17242e38cce0b8a170c66705c1195630e8654889f188422746898cc21a222b9c61f0ae515a630f85688ad7187c2b547bd8fba1f3a3dcc7dd0f711e0e3ee87828e4b1f7439246d78fba1b5a3d6c7dd0f591e963f687d28e231fb438846e78fda1b9a00ac7d500291e2e3ea878a8de71f5437947638fca29ca34ac7e50d291d2e3f287628e931d2c3a447358e961cd238ac74b0e291c163a587048ddf1d2c37746db8e961b6a3d1c7a50f451e5e3d287968f0f1e943c3477b8f4a1dea376c7a50dd91eee3e487c28f6b1f243dd47618f921d823d7c7c90f5d)) (q (ReplayFast.packedGroup 6 0x38c401c80b500b6023411a86c5207e395437984192081347e06180b5002e065c0cc80a70a7a3d42636c0c3016a3fda402c57f001e01ac674910d1a3e196c01c80671a5e036c03c86a90d9620144048e3901ce31b480c8ed1034234fc29d82931dae05ec093480580d6443432d803900d2019c7188e9f01ce019c03580691c62036c402805b1a3e01e435486cb1ba63ac412c81790ec610546da84031d6d374e033806b00d238c41aa8d3f03420a4c29d812702f63af26a1c06b00ce38a474380e718d934fe1aa82ce9a5f15fc03580691d7220247694ce98afe0eec0358d2f0cb612c42bf806b1a5e33a403289490a7a2042697cd2f079e0f3477e4d2f9dfe0f2c78140f1816a005c07880a69a5713dc2064d1fa0b601ac8938c1183fa39da607c0b5002e090c0534893812206a434c488d89f60662445c0c3103f02d40cb481581860084173815c9023030c05a88110d0515fe032806b222a35b406180b50afe20461ab81968aff01940358bc712923c72076c61508c1003e076800f226e15fa407c06700ca34fc1de8d428aff01946958d2e83c313fc06380c300ce019401280210cda21b480a8fab08da01b444540ed83c20f2c076806b226e38421d1c235013d0786076800f00d644dc70540ed81da01dc1e283c11022003c033881f1c9903b6408800f078203b4097c46d101d03b603391371ba5003e40a8021002e3edc446857f1022019c007846d1bad003e44688110afe107c8a6881508e601a403388930cb6375c6f58c11181e05ec0978d9d0806385c1b08df70126095c0ff80d900b6000c8148071204e03b41d7800f03c240f2097cdf701a600dc0348deb00b6005c01181ff04ae0e8c0978de1045615e40e8489380ca34ba446c57f078a453403288151022019c68f846d0cb611cc4078893028e1b6c3f186548aff2044035888d1c2215fc03580651a5a37a40338dd502f6106406d805b1c1e10c26fac1a503c937a6034806b1bd2095c6fa4e0f80d602340498d990806383a446c88d102945461058f0aa29f349c6ff83c51c01453640a914d111a38028a6d14d00ca20541e2888d1a4d453640a806b111a37fa772d14d1ada0f34772514d878e0efc6b5514b874a3aea7f1c62f0c9d000e06c81ff04ae1d8c43586a9000601e2062c0c7018a009480a8fe30101205689b806b102a452c70983cf1c21452e1e383c51c3120560358065102a34b240fc46d103d386e0358e1b220b44141e3911b878a3be2882cef3214f0f3c7784ce999ea0f2c674502b83521bf2735c25b205536d682d80d900d601a47358db5007608d425c907300f1416e0ff91268fef1fdc5fb4e1b80d601946b68d73078635c21d1c257034a08d4097809f07461ae482681e69c2b009400b86270c4a0e7a218c7630861383682d85829a6713a48534811a26e2042446c45b2235208603580691d76223475c48119a66208403580651a5a15fc4084d33904201ac0328d2d1c220f3c0358e150a76384a410cd330afe386c1e083c5220a3832408c81100ee2082882d105221a3782882c0691bd607f44104e1b9a660f1c1e28e1b0a763862699c0651a6644540329104a293193c34d87d6a28f11a440751058a76205669883c31a5d16063ad90270da240a400481288aff14bc88a411f8a8a17342b540ed84ae016c8429069220a1a647e985810afe03b407781e50d36047c3eb864f102945162a18568a287097c7ee4c878af2321a8a0cef1227f0f047744b9f804a005c5cf510d8af2443289ec8070ec544ee31586869f3f0c347cf513986c20fb289bc021002e044a89ad12d1ad909f6009800504f944ce01e807b070e1d3c35550bf8ba242fa898c4371f3534ae0358d2b078a44be1e58e0a9a5701ac0328d2d077a34aa08fc121023e3f92896c3c507963b92895c3c51de9078e84e86a903c61d8a894c437089d38862348e20a24f01ac03480651ab2449673582011d3d2236035806900ca0f0c1e78d5890f7449443d84771119449623a848910f1448e0fd81fd1acd448684c8276a23f07fc09f8ddca23b34e409d8d24a237008400b8118a23319b47c351178272390a88ac0c3016a0662889cd751c8e04e4702511199e21e7286ec34b21b71d24401480ba1ba202a412d0db1049443e0ff81fd1ce920260ff8808a21b005c885c02303a544261f28088a20f00740f8510584ae1bf234bc69703cd440e30a8619037d440614390ff86060be287ec187026143ee1ae83bf075143e62168bb5976a1dba06fc04701bd43de2cb9050a1eb032c05d819ea1e702ec05c86910bd943c62608152825705cc075812aa1df017c0bd9068a1db038405350eb86e6186a874c01d0225037e06f8084a1cf332432a50e58fa2438e3dd85baa1c3324c7a04fc786023f1a86fc8c7021e28aa86ec10f1071436e42881c3103101ce0338072805301a40f98029019d43663ec87ab0ad11e463c8816aa1af19bc1808682a1ab129439450d386fe43462a28568a19f191c1948692a19b060c7f64adf95be2fba865c3fb081d3d6e7ad85baa1931ea43cd85ba847f17440e18271047d431e187834c988b311403e50c58c3a12542778cb2a18715e420550c189e2043c85150a5a17242926dbc2351b6d42fe0e18572a17b0a4430d50bb9fea14d285cc4fb214142de3bd844ea16b15142de50a989e642a2127c0950032) (q (ReplayFast.packedGroup 6 0x904122910c9f473e8c227510d88ea17745308639221a15ec1bb85ab089e299c3bd87e11f4144361318229003a10441bb839f0b62113c6738a66a21313dc26e86030cda334a882c397082132be6578742a1fb29a43458a3c90a3332478745fb90a217ea87cc7db17ed214642882f30cda13dc18186830bfa1a4c31183f3209d432e3de87c0a09f14fc76984ae90f318743108a3090a305fc0ae883f805a40fa409c7a50fb22fda2fdc83f029213dc1f9866d01362144869904f10f218943418305041227cc7fb8a2914a6281c8658a550bf6295c315830d10260b8a2fdc6210d2618a4323864513ba294451b82811e16152c21b85fa90f30fa4104888090a308640ad8303107e21e427b83f7013610444258851006520d60078834a1e3141c51e505b8c3e238241fc83f21a6416a244c48908ea285286cc1b504c208a2869c0b9016e08a4016815ca1974274859c63f0d254276132859f0bd9416e1f9883f20b53c2623f88f09da7169c18c483f90f213dc1fb866d0412026c181815b04321a0c41f80330822214602c8250907f0fa420883770c4a188c41c88511da63dfc42d883f0a8a16fc21b8f090f8121e627b83f307ee029405188789103293c7fb888114a5343610a8159019d21e643c8d0d20b5204e4098688a0b7026c1328229004641560bf80cea09f098c81a81890042033a820ca2b145e3fdc440c61f1101343604d815b043220e401948e18cc622062e6888090f3091433690ad048a410443c48818a8a343243cc66d013621e4341487d8cc218ac659487b91c2195243cd0350bfa1a4c31182650bda169c310817f019e003c43f887d10f2220443d86630b9a18bc6595041805a056c81fc2650451408e315863113cd406652e85cd14cd3fde333866313f13fd6244848b14413f9e330866314d13f2e3ed8ce09f6f11fc6594f7f891612344664ed390a2173442d4ed181b643e2118c1750461044602181109bd3038c044431b84ba0c6a626c429189907a606c81e88747185c6f4403f807e0e8a765c17721e13b1e2e690d29d7b13dc8654eb7886e3dfa266c43b099933be2738cee8fdf09743f743418c3a0d026ebc4f9216533a60db8dd699c71054674475583161d522b8c5cd0ae1314e07e90fc988f0c3c3e44ba183222e823e3c4e919c512e606984b883c30c043e340c7811e024c62980912046311a061c0c300ca01ac4a4866d018e19a40f0852d14f52b9e2e28ae695af098456b4eb186ca1182743c4dd0c323d5a738c42b1cbb09940674e55884e325a726c60d05ed39263518f129c63128429f4e298fb6194270dc1ad03e1385e14382be9c2b128c32e4e0f8386206a705c1c30ba23eb26fbc1c30ba208147d687018f561c02088c44d022137ae016801b03a537a617c82ff06062b9a6f0c26903ed375e15281f49ba706b40fa4dc581b209f234bc619058509f613e86969b6b10ac0c886910a5136a627c845e972718e431786351725350e0d2825f03c907460d781d09a7f10f426e4d2f8316046a68fc61b06ce156c0194ce986be0fb266fc347068a0c047ab4c6d8b220ed2571c1b515c5304689281ff1821303e0719108855706041554b9f84360922449c053014d20861e4804101ae105c1ae882121f61d5c813874f0ede0e14246842c90430f2402080d708f612041c28cdf0859204604780eb02e63f92407c47b0902121c5a847f39ea2065a03ac01f0761016e316854321b21942007d115077601d400787f300b613ec70a806700ca21b440847f380ce203c1e083c51c99031627e8460801f003c02d87f30cb603141dd84af0c4e13e440847f38cb61fca404c4e90872113a402cff50a6d1d5626c815e8de707342bd41a198861c3c82a40f185263f3a007c07501e20f141e3800f1db201a475f8139101103c600780f100ea04ec8a340f1818602d40788198825f182c30c82c681e3016c0328bd312f613ec408405b801e019402d80f1025e04e409d8d72825f03c403a806700ca34ec1e38e4481e3003c02d806500ea019c0788d3b078a445a078c00f00b601d40328139107e11b4078405b80ca016c0338d3b00ea04bc02d80651c3603c66ba853b2229016e02d80d900ea0f14766405b80ea0f14035806900b64504755909d221a3a0202dc6a90d9601d41e2800f00ce03c470d8e4301ce016c0d0853b0afe3bea0d0c00f00ea0f141dd8e150186008420084031b8205940d086f31cc9016e0078075078a019c72180e700d23aac70d86ab0d5200e41dd805b1dee024c1b0904f11263a047638b9f08ae303c206457f82f611b409440f180ea0f041e28ee880eb01ac2bf807501e244b477846f3a1ae0572078c00f00ce01ac03a8e410afe04e40348ea7002e008c77880db01e21aa484e8fe71cfd03c603a857f00ce01ac72080f11de2036c88a853b1dea05ec20c8ecb00d601a4753805b03fe095c89e40f18afe01ac88280758afe01ac03a80f11daa0f3c76940f180ea33a4007857f01b21bcc09c8805104207fc12b87550d621c7407848058de604e406c803900d620843aa86a90d561b2c35b910d100a37141e78dc6900b01ac011809f02ca0e8c115822f1a8639747e58e708de701ac0338e53079e394203ac3bb19d23854007857f00d601944a48067221a201409c80751ca238e47148c6d1c921bcc68f8da88de7019c03580690272) (ReplayFast.packedGroup 6 0x1dec31a84370a0e14ca878d1170a7d3e2e27b8f8b0a7e442c2d691169f17207c27b8f8b221613c431290d70c420fa47f390f11316283450785cf0fa21eec44485a1141543c67f3881f1f16442c2d684f10c420fa487891ad235e294c2e787d10f7646ce444859f14a146be24491af143e250c4658b2500ee043c8d8c7430dae051a8d7cfe709e218842e790bb0a0e16ac51f51ad8b562672878c5ab14d53f2e23c848f16313e2e40f910b0b5a13c43108fe721e23f2c7c58a531432173c8d64f8b903e3f2c8d7859f1f1546be2e791ae9f9713c44ca848b1f9543c67f38621133e295c53485cf09161f2c3ed8fa10b3e29927c5ca53091629847d087e10f4643c47c551af8c56454e31091529f97264428385351f961e827a4c6211e91454e2769152a217207c88551a98602435c0ca86050326033c18f91a8a3571df436d8146a2173f9c885899b14d2296c2e884f10c4219dc3a487cb0fb613dc8d58a670c46435c5068b25128546ae27891ab235e169c50f51af8c4246b6247887ca35729848668fa0a353099417b51a78c46435a8d2c3e9230546263be86db02813c3e2478f0ea2173f9c27884f707d2442c8c48fe709e218843378a5f132e28242e78301178a29743158cb30926231a885c3e9221613c48c4c6212305442e2788621132e173c33b90eb8e922c9449f50e58c76187c56d44d38602134a827c66314b2152c8724e878c5a1942714c37121d51bce018801f0de522262a585ba910f180c3414885884a033a434c301050e0c7417c46f386e60d94379481f8cde0fa418180250cea13945e2881f233241047b68cd30c06189426e82f3231213c44428887111221a42a286311c5216ea40fc3f3004a1394181809b209e3a1c0ac881f0cde442c3128f50a09f009427791a3004a139418183f30cde2f148278a28a34713c401251a188f228da8cfc6ef06060bf40a4816b013a09328cec4f319a5466e222815b09b9134e337832320821a4c26981e18c1a07828ccc333232f191c349518f8a0e42ea82dca5d20b6299a8c4c09b084a4622726ce4d0d250096012918f232546562e687a48993052426447e5944e28ac50089d7145228c45178a330a06173418787e4a3270c0c3378249049a10942028bd707fe181401782fd23230bdc0c4815ea31f13dc8c7862519a5461e8c381c90491463e012830309ee3a1c0ac83f30136442c40f518d8cc615142e6918b9e9a15aa40fc30319a6181417b881f231309ac7eb518780664616052824ca21713dc1f983030cde026c7a88fdf0c061814124824d09ba0bdc0528159063e442c06751838cc615142e690e49faf3f5c067518190ba416c4295177816e45da8bfc7d90f263c1a8bec4fd0c4e334e3378cd29d63026c01981131d6145ee0658344a2f3090c208517782be02ec01783fe96b7141c5ad5175860a2f128b9c7c10f5a43428b8c46122df03dc089516d8c3a187c52e516b89fa0e4c8b380f708c120fe8b4883f087a13f426e8c5f22d319b427e862719a521fe24a887c90a30c3c428400f801e21fa8b3c4fd0726044c2304d0d82b6086427e8d0d0066028c1cd8410a2cb05340b0501186060854337909f0bc61a4c1ff82ef066e0dc41b983650c36404433e80a308213ede3178fb6a0ff41fc3274cad8b9a32b28b1c2d518d1458631b830f0d11457e017801f023117ee1b983fe804b00942fd9158a2bb043c465515984ca45628adc42507fd4566212822900620ffa87cd0f90ff9455e0c380fd02bd454e2458cb29027198440950cd88f228f2714ce290f8133de67b816e9f0b04947c24025884a0092299c44f08de0ef4299509d88ee28da5b2c50f16c900968a985fb07fe0dcc1b880250c4a4274866860d0d1e43fa866c66f2199009610c85fb07fe007c0e98024a19b186c17786929edb19bc19b9040804b17ec1ff802522a60c0c128840501460c0c3378683219a3db28aac0dd1739454e2fd83ff005e3b4a8a6c34f1f7e194280fd01f1ae5451e7c1879c8ca7043c3295141803e074a820c693164717f4341432184320c0c10a866f084a0ffc012802f003e0dc41b983651da60c8412884110cfa41041778b230c3644262c78318a083086487f860d0d2642740e94321884a19bc04d80a3080a033c7a883211edb181487f4ed382fe057a440cf6d0ca917ee27b85fb09ba180c30a9109110213dc33683e91da608242ee8683048228bc5128a2d0a9618e482085c10af61f041ca87b9142643f61d28582910317ec88484f709ba180c87e88811da544f62a585c0a24f338432791258c5e2902440c3e90cda0fdc27b84dd086a180c3058615221222027d1c37f1ed5220610485dd0d061a4c12082450612098c114801d224a22042bd8377072a16ac7d1844f224e3fd451b51279ed611d450c4fa38ef21dcc3dd872b0b8217dc2a582df13ed220610486211102238451c8a5908ea152c2e087c10eee3e8a87ec5fb221213dc87e84dca21b1dec3f08ce09da713dc3368683048a13dc1f983f71da543f630184f707e60fdc4fc910d21fa294c78f82451da742742088ed304ca0e7c00e8228a1fb28f427b866d08ea43f47a88a0ca1fb29a451e8507061a3ddc87e510d8c2a182c301843509ee0fdc886869304c63c7c1148245003a449629f841107be0e7c88bc5ab095d443651e8a5309ee0fdc33686830d26))))) (q (q (q (ReplayFast.packedGroup 6 0x29a452d8a6722da287c2e884ef10fd405e2e8805a9a1b0c0c686824c8d9f10f427a839908c21b3c20844d3804a134c80b90b789f2427e251853e898b10ec2624b5b8a062d6a758d09f09fa10941ff8031005e007c1b88eb0a02f00947ebce4d0335212e012843d09ea137480b917089a70094269884b004a13f43138cd31fae29542698663133a173c52584e707d246b48b687e91f063c1c51f506f8c92156c30d505b8a1e140c5b44fd7804a45f47eb50199eae0be413182229faf0094269884b0c3a198c1f491ad21923d6c8c1861d1eb61fa47c18a45149e3c1c51c4f5b89de13ac5214e4d8c4e13f486b484b89fa189c4254cb38c5a18bc5b948618c3a32ca425ccd323751e5e30b82f68dd711cc32a44d3804a189c27a90d709a515c6790864e89a715c42698025087a13d426e81492336026c1f483f707e60e64230859f0212218453190190a9639344ce8b7b0b9e05a487186ea8ae3134c0128571087a13d41cc845d08e6167c23084dd07e60fdc33a919b01360fa44258e4d09de29447eb854b0f2d212e313919d203213bc425457189a600942b886630c3a1fac3768399087a13d4230810909ba05247ad5019860634348c34fd79f4229427adc16d013a10422b8c57109a533163378cc50d2539368108f368ae3173c01283990b3e10f427a845d08e613748278571133226342a5862d1f421f7c3da8583074a264241fc09d1e6d15c6012843d09ea137482783f72336026c181883f106a461a269c02509a6393421e84f509ba05640a483e92032267452e8f5b16f615c27adc545216d15c652e901922da198c3e587eb20b61eb4376816902d60424119846106ee15c2726c4d31fae009433a84ef1c9a41bc012843d09ea11741bb854507d23d6a837c545087a13d426e904f02b20fa483790b7832e038479b83771eb541be2a28995143241bc52b85dd14a218b43c38a36a0df11cc2a28ce10fb21eac2b581c31279393650489971c9a43ac3f14fd789a643247eb504f872645ac80bc461009e10427ebc61d0cc60fa43e587db230639364638f1314712dee2778a54969f13bc50344d3a2d20092264c4f5087a0cd602c805508c1009619a8a2f09a600948d684c8804b472c01244c9866a134c51384eb1456187c8d243218c4619bc14386430c35009619a84d307d2132472680250c4a435c19084fb0b3e289c519898f145228b42e78b4e9073173c3d243218642464a012c4c91c9a0cd426983e9144e28c45198a2b0b9a151401291b71452140c7e8402589a60cd451383490136472421280251072139c5144b4f8a062dea5a3c4eb09de2d1a470c8e1169d3f462dd8fd122753db614382fe98cb173480b90d091c311fc59f47e588762d0a3cbc7d90f7e16ea264c33509a613245138425236a13ac01244c9866a28c42698a2707d228a426485dd145a3a1c3ec87931e0e2892264c4d3066a289c51484e7099200948d644c9866a28a42698a271466140c518862b09ce21e433183e91456173435388e10fca1fac1848209050e1e5c26482fe96f722247e891c0866b134c8378fd71eda41bc726862109a642dc859904f06122dec19a8c65141942de83784d3066a46ec269906f0bba46647b6833516f642da872c5d10f4942de5248a5b1336299c53089e30cca1744872504f89a6413a726c4d3066a3932827c335237541061bf8ec7216e1ec2808c43716c13db683784d31eda3f5e19a91ac9edb41bc827833589a6427c337809b0606472466985e320823db42fe833520223f5a726c3010646393421285e523520ffa8bfd17f0c9d47367a690d096f713a42768b7aa397188c66991c989ca00928e3c4fb19a547163d68742a38701641cf51c18c661a1a8dfc50f16c5468e0e18f22a0df134c8d191ad20dd46a60188222a0df46a426991a309e218841f48a491fce29a452d899b087217443f48f8320de13128dbc425236d46f62458aaea37710948dac3ff236a324a8dcc10f119d46de1ff801f1926065405351b5803e43b28d7c4fb0a7d46a6278862107d2460c33184f10c42134c1f48025235e1fa47c191ad09e2291452f8439235213128d7d0c9235b1bcc8ad51a98a1e28e2878c5070d0d3c3e32182c9057d207e257853e8f0f0e9424190f089a7134c3c391990bba207c1f4898f145e28b44eb85cf0a9618ec2dd87c10f5a1ee47878a2b0b5a284c87e8a249e1f17745168e0b126d134e3c3881f09a616b478791990bba287c51e89e314c211dc31e83a50b56299c7d087df0f6a1624885c1df128543c6878864e9e1f13c42ee919907d2442c2e786630c421f2c3e887db0f7616ec2a58a1d13c23c3c2d58a62a21746642ee8999130e26344c8854b074a46b431d8f0f21e31f7c3da858289a71e1c40f84d29d3f150c3168f2289a7134c8cc85dd07e60fdc8278a0d14b6266c4f18a6121e242cc19a83b9147a16c44a181f7143e09c40ef83a51d3d31964cd8a5b0ba2073c4a181c304e2319479550f18a8618ec4cd85d114ce3c8c0e18942a09f13c431085dd07d243248c1904ea19317342e789969f17122c528478789ee1e1c2d690f11f1543162a590fc9f171e1c2d587871f16207c2d6898f1fce28bc5198a291462284c2e7862b21891e1e7c5881f07d2263c5178a2b2192173c3c34839907246a450050c9838624da3c3c5452192047a299c7a30f0e) (ReplayFast.packedGroup 6 0x3bc0738450a4a313d486b524f85020a72926c47f19e5492e7ce8586a4930f7c230506da0da193a923c28106160a72922c5cd0f561efc7d69243a16a07041048248a4831f643ba912899730c0c65c40ed81da15ea91fc59d15950c6e0ba831aa3f717348fd50b58b9a42d28f8c4fd23e148f633490ac968f13c45a351598b8e4562868c5cd21a12e7e1818b9e807f035401f4f6389ea3d8a0f1c06103c50836332820ca013017c804458180be160288fc1fd223d48ee1e5803d00f5439630f90e4a47309ac859523780920212664ccc90ca148d627d92338cd21a0a668c5e319a148c61f984da9eeb19a47ba432b865a0cac06752279c0635cc09c8e44881f025404d840e96b3025c04d84e082571b7c807812a966f2dd459b847716b13cce6de84e09d9f0c344f54cb38c2e1824160459b8b36186a582c0b91e652b065608b0497272e4c6594ec9945220245214ec589fe3e22761c39908210e461c8843f08c139ce90e819e9cdf025c04c8f569b6f3b0c6db8e6e9b873b24767822f1b8536f604d92269b73064417c4daf9b5e3b146de82331cf536be6d7822d046a36e26d7cdaf045e39ca6e5ce991b9608d476d522f8a56137a916c04d010548ae1388206a4531bcc1ff4ca3805a328a913c3650065489657a903b84d640ea911c0e70251098e1318228a437486c4ce4c4fa02a02025bec2c3189e0afa5b0d05b16c2141c5be51fd8c32185c8fe521384ce07ca57ac26b0bd92b0657a830b1581443e186834ca023154c2e581af24312d2e1fb84088fcb1f948088b4a853f18ac14f8ce0921324247044a858c92485c30d4a7994f22a12875d2131a9a443c73450e3a1d6438a910c2c3243f040430d521d817202dc1a1521b93f6082c53352198b96176c11052178512485a90ac0b9017617b2909d2152425485e1458032959709a40f9400380c2000a542cacb06262a1290ac20103f6355a8f3c43b0a1e3e6a725c4ff167129c6186830f14e124264848e4a9aef0c3416f4909827235da47fd1e71212143c47f51d989124762486c90d0a02241a909ce9d221e3582561c057023129f6561831314f929e6187830d14f11c9639287fca42303e407d861aa41f0a2c15f520d83060d0a905c185194d4816325861aa1f306a41184b8992fe077c5c450cd861a24c2659c62d16e5307e3288bf719652ce687c913a863f0c7c60f48f391e611e424988fc889718ac30f8c650896204a47cd0cd11f123ce47984871671480e9029203092211ec58e51f5a3ea3d02904d1f5081923c6247849b11e123e65a0848711f1481e23b8491118148165a188fb090a2c4a901c8ed08ee2412900c5ff07cd47fe05c80b7068947f61ba90dca3f715142dd51f9824a39125abc6610cc62d5a1a5c30f069547de03b8d549f073e0c3f451f58846324a5b1d0db0d111f9621c87e4921f2d8c243890ea3e711fc24c89009f6f18747db51f1872610228f7c38d08c1468e2a285cd23453c862e68f2088e310ec238517381ba10ba855d1732169068612a81a0939717442e689ca9e43193c79090aaa3db027411f44718c7a04942808470a3d71efc1f48cac88e311c4263500b8c6a10ec287900b1f11415e85986cf0a493c1e273848120ae3c1a8f4c1391c75479e281850711f9473633191cca3cb1c0410349cf8a96273a846c7d10a8a42328f1c1df0b091b3e21590b288e31b3c2384e29884a38a41ff51e1824a05123a1c6d70e85463630f918ca3bf013c08c504f8cde413a8ecd1d9160e1204471509da13a2c6423d88e8a3bb0404099487d8c3a21f28edc3e906ee10227c1cf83098d476623e849711e143c631a90f0a3af13fc18490b2a3ab0aa417b51a5a34a13828e9c02d0062111a8e8c0bb0a55473e3d287fb0d0d3df61918f7c99cf18bc6738f6aa39709a40f846958d2a1d341c351c988721f0a8ddc5e30a492d26332866316913fd6138834a9f97437417b4b5196a23fd487588fb101e2d0a5a8cb511f9646ea5a8cb3b16a2120c58551bb965a11dc5b44abf8c5618c43168abea36f04c415e51b588fa28fa8d6c6650cc629228d4c6310c5e27628d2c4230a5546768ce88bd090228528cec49708fa23028cdd19b149a1404520519b8a0e140c51a5193a30e23142438a36a30f126423f88c090f7187443d517185f20bec04c90dca2d7025c04c82faa2d310ac79f50eb893211fc24a88e4a1c7438c243849b1631438e474848311fd4376146828f00653df617d80991ef907860f08d1e9efb0c8c7be826505f5427e0668524a09f0bdc573cae70c35347e19186929a1b11fc24a8b1e998b43743444b678a1e44ea488cf4b039921fe143833305f1212e2838f988d9f1e0c3ca400f804a003c75844d396ce121c488400f804a13d4367909f004a3934012862709ea1b3c669843d09ba05648cd84d30cde026c8278683001e0bac0cb80e11e6e0ddc1cc839b10962984533899b202e296a425c58f1a3d1b3e367802509ea10f426e814909a6189c33785ab178a334c17390b314a6266c52d8fe714d213bc2e8861f0fd61bb443f81091e5e11cc8c78a3c8d9f009427a843d09ba134c313866f209e1b3c2ee8cc50d0618a44258a5b14ce287c5308a3d0a861e1a43fc4ef02d1212e30483990af62e8c20846cf89a6009421e84f509ba413c00783f307ee466c04d86cf14a6212c2018d0d1336)) (q (ReplayFast.packedGroup 6 0x105c031932b26621d748138fd3205207940bd81770526071225fd32b00c6364406e8201007601f43548ff3097e363412b81a503ca0a4c21584251b42366c825925d82f605dc0e2c1c51b0d12fe9958d9101ba080401d807d0d523fa420984bf0afa10ac2128da11b36024c931846d1b0e497462982b51b1236540ba9324897f12fc2128d9a9023038c8008d132656080401d932c8de304dc6c341a7876202ec0424035a666363412b80e300c6303c63a8d9f1b2e0d746c990751e76362c01a81a503f6367420b80dd24ca20443ab875d1b121bc47e981e505260a646ca81a706aa3f3c6c7533384d2164c0f9801d1e754cc69318c41a66231046c3533181c611a42368d9f0d8a3682997c01b01054cb606d807ca6570f141e183bd1a26367c1f08d968def08b437b5329855a364a1ebc42306e1022e1eb808aa05702448155173830a36827eec4d91ec1312e6ce857d04ae311483c84170b223662622c00100163112217cd87201a3f72056c0ad1b2a05d40bc8d8924c2361a056c423015202b40b88be117be1a4457a925f068616d42e382d7085e363c625876ca12b1dac8b94f01882e36720e2cc7f1b11069e0d3822d0389163e2c790949b4f0f546364ae595ca35f41e28f0095cb0ef41e08d829593198c5724ac18936125447a4a7994f22b02541ca8306262b2257cc30315f1368e6d18233045a369a6d1cda3045e3892993c8b5021e263a572c6650cce2b92992c25919d52ed606d8bb524f14c8e1078410a47f10a491f859d00620ee297cd2f91a0d41c60699070a63b10bc3b6908f07dd458e3119162a5d73fe403d46dd8dba14fa612c0db18493dfe7bf86230c4e4bac23a847f14614bae311931d25d54c8621483b8a63f188c1668bbaa63b11e452a531ba0fa10ba57dc86b0b02004600883a895f30bf40c482f695bb185c2e28cde94eb0c341878a7495ab040c0ae4a9d953a2b541858af895532b74554830b15f507561cf803103a94c6600e8031073d4c5e27d8bc488a310dc23c8450a45f026c04c809705f60bfc340861909c1436e21c810f08a1311e27e8399081d030686d8c46817b030405e809b012e48ba737c3011cdd460e30f9182a62b13bc1b44d4b827237ea68cc0c1017a425c2518524898f10ec2634d178132025c14382fc9a2b345c6a58d15045a34626a5c22f0466352a402c4ef10094c4e295931189e61382987c099012e4c361998f6c8d4f0c4c353530b813602642e54d5f88b60e7a6a4c099012e0c0417d4d179a2e352411a8d5e852300c4017829081db13f41cc80eca61318bc2b85307805e110c945cc9b2516136a2b8c57121a14c16019815b22e14c0e1f9851709b54c0604c809b17dd4bfe2ab81c91a094bf61868b63221d4bee27787a4a5f30f1467c4f7f8c46189c7bf8a24a5ef136479f52f581b6036466352f3a13209ea978c417085d3dfe7bf8a36a5df24f452781c313292f9602c8be5073d4bb60e1898ea5d7189c51452e984363f1a973c49314494b961e683cf19d94b8e0518250a5c327ac96fc14d142d1d367f4874ca44705e491152dd8a86424a96dc0db24754b663118a3ea5af06bc93851cd8b9a473296ac6311991497609b802d03f124562498900921b010c92e48ff91fe243448a52d384160b928f1c63b23c54b460c2817f03c14b3e191830106b14b3617a84d7209d4b2e0e1811ea5930cec098437186e213541ff52c78c4e063615f82c3031a48840984d2f993634bc26d52c59aa60f1c74752c381c60662960c4fd07321172352c3130c62493c3528bf69b73062c6dc524f83be493a95fc03719d5350602e805f00c6350213ad297040209d295ec6270cda13d4341513b8a0644ea95dc4f302bd4ae6340824ca56f313c1b28080a56b18ac6324ec79d8e123c2b84f81a25210dc7c042df86260a0416f52b381ee03ec26e52b181a601f2923c63b03be491a957c32b0d254ab627e8462a1b7436c86352ab8c4213c43d252a9803e0212953c1c314b94a964ef81c3130d4a5e01d9296a54700ec03d52a183ee07cc15781b8825303ac094529fa422044a7d2c4f91f494a760de8220a53706d425d5299896a057a570c1bd15c109d684c8274a52f080403c5295a0ba1da2949c46909394a4601b807aa51f0fa426d528d85020b82945c18b02b91d4e0c790428d771d4c35d5289918a230428388ce833f038c0c0819ea50f06d413081f0a50b49b40fb8101019204da941c04902314a06071819ea4ff10841b583b8a4fb0fec64d527b89e6146426e512181b2448403e4f318a023cc2351c6a31fc549e620a842e83ab01640ea527789de42ea718c4f91c61114e278810f08a5443621b8479221a1142833c61f20ce17c42f7918aa4eb18b434351aba356114a939c6db0ef91ffe27e84108e1b1ed43ff42d989d61e920d5c2d903561c3462152438a8a1ebc3dd92430ad549c602c8dbca11b187c846524188f249046704dc584ae3712350c6370d421f22937c17f02ba00846534ceb80ba33aa936c1b903e949ae2cb8bbc8e3f037413b842f0ee21c7a934c17b08ce488a933c41f21f5499620b846921f5498e20d83610751498607e8754a4bf0d4c341473582f61cd292ec35d077e11341c24d3f89ea34fa771cead05323b8a92dc0d900f9496686d910ea4af13dc26e5255829a2ba2929c1e102be13dc2fe90d681df) (q (ReplayFast.packedGroup 6 0x36822e2d3351b39170e0179320883b0bcc6c742b1885200bc1d880b105621b4435780351a26170c6c68d911b3a10749a3923b24d6365a2e1c0351a260ac436886af0da63f4c1dd93490b7236422acc55900f916e60ff85810ab300140f242b18162361c2ac81731b12040c082802f17c22f7c15845598162361c0728127006a344c20ec3d920190ae614981f4841b1b8c34e870f0dbe41340d482990fde07941388b5e816300bc15c9363016209a46c6820d04ca363c00d80b91b220a6c57f829326ad0a6e0ff921e841b02c41348d8d00c203f46c4826b1b2a09946c782db035236449a3820d019a023c9a480e5005e1be4826902d1fe240a41098153083616d414d42b9820203fc5f08bdf0b1d0a6e25a83ff1b3509f603f83bb0761083605880b901fa3624010802702ee05d46d08c011b2905466cd857d24fd02c687c8027004201d414d80cf01a208346ca93291b1a018407e8d89011e040407f9349005e2f845ef80b1083a16d42dc8d9b04fa0ae49b0861b0b8a2b746c7829303522bfc37c904d205a423c814821302a2156215cc0b105362f7c5f0807501fa03fc080820d1b2a10742dc8d9b21f2009c01080cf01a236249a480e505721ce41a3834505ae0d246c8827b0e323fc4765934c84fb2f7c5f0807501fa03fc080820d1b2a10742dc8d9b0afa163413e8d988b73170c2e387390c351076058829b041a365408080ff17c22f7c2c78af484fb43e4013802100ea0a6c06780d1265236349a4841b006a4004995827d1a2502c687c8027004201d414d80cf01a208346ca93291b1a018407e8d89011e040407f934901ca00bc0168be117be1a3c348861b1b4205dc5ee8d9b083a412c26080b120d21b1c38b86e11fa616e476582d70ab208a46c78aff05260cf41a4827b1b2115662da855926d143e699490659b1a310e6c881ff12392f762e192568e731a3c15c8cde85370a6c18dc4291b310a6e9948d8d26b6104c03080fd1b12023c9a4842b084a36846cd829582ee13048324231882603940168429085610946cc8da11b3613047658361267108369948d8d00c203f46c4808f01fe4d24072802d061205d49ad935f0dc208342098429085610943638d991b42366c2dc84c11d960d8416d935907e1083608080ff17c22f7c2c7935f0dc24d6c07e8d8902ea0c249948d8d01fe0394017802d26c24d9c1068d9b26ca4d547a38d8f096a310a106c02f26ce4c846cc935b01fa3624047934902ea4ca46c6806101fe04049b086c70b7241a4387935f0e721b8418480e5005a2f845ee8bdf06c243e49aa85ed1b1e1a1434681a905b60c6c3f7861b0462054c14d82950a82173c10650f980c201d45f08bdf0b6a0fc425a936b0c36171487c536b8d1a14b29b3d35b01fa3624047934902ea4ca46c68061005e03fc08093610d8e16e49af86e1061203940168da126ce366c2608ecb05b6363c9aa85b526d30fc41b09362a6cf36249b29257a4ae0ffa9b2c0610b6a171c87cd0f91b1d4d8e9908d98a6c34c847808d98a6bf4d6c07e8d8902ea4ca46c68061011e040407f934917c22f7c0588d9d082e10546cc8d9b0b1a49fa9aec4191b394d6e7ae8d9ca6b316d46c79355845243fc1115329a6524d5299cc3f105ae4ce29abc07520851676017859ca6ab00b40f853519d96366a9a4d34904a612ee01684ba8b3707cc2ccc5990b352b8e87f8ae305fd4d366d093138d224c4c222852ca693363412b8d90a64b05ec0bb9324a53700c4990525b82f2361c0ba929aa2e701d4098458183fe496a12fc4150859061e048822d1f81052e2c083a880eb061c689814b07764d446cc80cb016e01d20c3c14b1b3a4d446cc80cb079e0f2c9a68d9e829736740a5841922e5052e6ce8f5d030e052c6c68171006a05fc0c18d131b123654047825f20f24d160ff8d909ebb036c48e4187923a15f49a88d991b3a052c6c6806102e24d140c38f5d1b36024c5ce53458296363412f81831b29061e2be93511b32032c9aa8187177a365a0c3d3451b3a052c6c6806102e200f491d93490d52077c3658763011e00246c48127030e361a9aad35107b236629a8d3510302361a003c07b000e0eaa9a9c3bd18354d466ce84170296363401a817f030a060c6898d891b42365406d846d0fcd4d3e14c8d42a69b325c6cb5349a68a052c6c6806102e23fec0478d89030e06249a4534b837a08a29a4c42f1b294d1e06c891d806a344a0dbc59703e5052e06484bb035a06d46c781b7029605fc0c18d8905fe365416d8d8f1b163644125822d123901d603a808482974d1c2c980b70192052c0f953478192344c2c990511b1608046c85345830240329a1c4f908c10eb623683aca68300346c783af0afa418a99fd2870122363a999c29303e1487e79c8d128b3b167499050fb882a0d7c1f74c41803a07ca01ad33d1b3236446078d9f1e02038c63a8d97266636349328c4121f600d43ae8d871fa602fc149921ea67b0f746f4521fa43e06940f281fb1b21487e83a8d8a98870b6c0a942b59b0e0ad46ca4b9981fe487a13ac255045a09d45cc8c42a67711b4378531383221a442e393130a594ce62da8228a66f024412e9028a66b105c20a8d991b364cc62c8927e9fc30d9c7f053259b0e4a6e6298d88a4cb094c12a82571b1e4a6c6c641c583f6069412b80dd085610946d08d9b0126) (ReplayFast.packedGroup 6 0x9846ca41878052363401a8d131b2207fc1d081b70026061c6ca826b034e09846c38c2f012e36240bb81ea84c309ac009807517c22f7c0b9817b1b12368404b80cf102a1a0c268815e834f00a46c681a90122105c01a8d13078a364412b81ff268e017400980750ec640a45e686a9209a01fc0f281250151061e0148d8d0352024420b80351a26364412b81ff268e0174009807524b640a482681e5053202a2014c2691b3a164c0d38d991b2200d4689807520a2362c10081f3030e00a20d3c597034d07e601e81f884630f1499641f987962ed20e3c1fd034a00ec99681c70dea1ac20dcc1b903e507ae5ff8da0838b105c1de8baa836f36646c681c5036e362a0e2c25700c63d7420980bb002601d4212842b1b363684049836126564c94834876320523f4c354902707524cec23282931b3e15646288d12836f033403a81c5097e344a0c3c42b1b42018c7ae8413035a06d46c58d8f04aa061c92e817b02fa0ad20d3d29b036d053e0ff8257268e004c03a9045209a01fc2dc900d052604da082c1ff268e312a058cd8702f210ba056c5530af502a60988d86810f0d8c6d3406fa2e6004e0548d991e0236740a7808704c24d6c03781051b1a02a46cc80b11b0e017c9a480352656344c6c88bcd00261d743af8fd30d6616e4090807e802702a46cc81051b1a4cac0fc8da11b22053c01a8d131b8a15f40588d872692017c037808726b609845e692630752366c009835d1b2e1004056414f820a4192043d35b00de04146c680b11b0e4d24072826b04ca36546c781790532053a037d35b015236640588d8708d2367c0fc8da100de05e41188d9480df01bc6ca80a91b3202c46c384691b3e07e41188da080df02a46cc80b11b0e11a46cf81051b1a017c9a480e50532069c1309029210a4024822904d03d60e941d3806f1a86156418b8d8a80df04146c680b11b0e017c072801b03b61a6403780871a2507ae0588d8726920394804805f2052413481381051b1a02a46cc87f103d6004c0d283ab1b1601dc18b41a7834e02441328d8e834f364405c81051b1a02c46c3805f2692006c814904d04ca363c14d8afe820b09a40d38d89020a040c0168be117be166a106c42325ed07e6016820d1b1a09f41339333041a363413e82670162361c0bd80a91b3211b40d38d89020a040c9a480e5005a2f845ef87350daa1d7c9ad903d0122024c0068d8f1b360ebc179857d21b207e42e482b70c3509f66ca80a91b3203940588d8704fa1cd436a875f201e08346c6817b08da017c9a4935b207a4cdc9a0427d841a3634149802d239508361068d9084c3069c6c4802f005a02440498d8f04c2366a106c91d268e069c6c4802f005a083404880931b1e366c1328261884a171c114815b07fd08360588d87269205ec6c980a91b3211b4072886b207a403414982991b2a0d5483541a7815236640588d8700be4d24047817304c236346c882b1268e15f40d38da108da107c363875f075a0ebc1dd801306ba1bf46cb81ff245a344a0d3c0a91b323c040d38d950d22009c6c8820d004201d49a382b9019e02c46c38173011e017c9a480e5210a3fc413e8293068e0b5c0a984b5067d0c5e82c8d12834f36441308d8d0162361c14c81a6857302c46c38173011e02a46cc805f2692104c212842b0d8e366c6d08d9d0ebe0ae2158c0b11b0e05cc04780a91b32017c9a48d91268e0c5c363875f056210942158d9b1b42367415cc36108da4cac1d442b19b224d1c0588d8702e64d24047805f062e1b1c39e9085205a09846c682b11b260a646ca8293041a0524017801b0042009c03a84bb1b4216746c782b904c236340d480a91b3202c46c3846d02e64d2401780750d0a145425a84c11b360ffc2da821305ae0d5419e459d815236640588d8700ea05246c8820d05620a4c1308d8d053236546c984bb1b4211b40138021019e4d1c0b99349011e017c18b86c70e7a42147f880e5005e16743428515096a13046cd85c707fd167603a9215068e171c16b93508977009c01080cf005e006c34890f317420d1c1a890dd26263d5a18bc0b11b0e09846c682b1053236541498d91041a05240548d99005e006c010802700ea104c20f841b019e36846cd869121e6171c15cc34721ba337a158c0a91b323c0413ecd91034e36549a380b11b0e05cc04780a91b324d24072903d08da11a46d08d9f046310ac34886be834f08349a382611b1a02c46c38173011e02a46cc805f269200b403a85c5210a1f9c13e81a71fe2423c23684691b1e0b5c6d08d9f046208a42da85c71b360d841f884b50a761492106d34704c236340588d8702e602a46cc934901ca00bc03a80cd04d609946ca8d8f05320b6c106827d02a6107c20d84b51b42366c1ff85eb0a5909869ad85930b8a00b425d826104ce363c6ca82b904f9069e0548d990162361c047817301ca4d2481e84691b3e11b46d0805f20d21a740d3831684fb02a46cc80b11b0e023c0b980e5269240f42348d9f08da368402f90690d3a2d7c0d3c3490d5902a60d38d130b8615f415882930162361c9a4802f0b3a363414c8d951b261b84054817b02e604846d08d89084e0d547e78d8f1b2206a40ff81e71fe61aa413e46e18b3a36346c881a71a2617142e1857d269200bc9a381ff08520ec41dd8c4520f1069e1ee802f0036069a36fcd9d0832)))) (q (q (ReplayFast.packedGroup 6 0x3c8a0f5c62f146907a612582510d020c0c8ac840c83cf1044206836507fd0796017801f0225078e0878a268323203c0c8849309322cea0e2c09b00d209a444241b79f1623820d3c09b084640ba0d2c5011e0d068e02f80631ba906464078b69101e12345a141879c86380409c8d7082a32d742838b788247048c48988fb08ea2412093d227024e373c09f8d3a824f04f409d8d268247048c8d088f48247122c78441218c161864160410595ca0f2c6c040f186020572058c643015f314c160406b80d201aa055c43d0c563cbc230847306ee15c2054c393255901fe1898281024a121c14f407584160b7a038c1910a5501be10d85ca80cf00cc2af821f006b0fec2e540138c2e182415f400b883205f43b1400984d640c2002c0f702bd000e0248c30800300049328d90800300a40009335200100060008d8d0012364c1548ba6800300246c98355006a344c03a80011b16069401480d10172002462180050d523fcc0f2829300061c1c6c882751b1e079c0378d8700e23f3c0f181731b11000e0008d8b034a310c00286a91fe607946c980090052034401a8d1300ba04843b18355000500160008d8b006a344c01d8c4300de00a406880bb00f2403480080b10462019c6cb4001988600a405a80351a26004c000900100161aa40588d97000a1bfc8268fd30ebe01fc04880931b1e4b5c6cd407f806a344c014806f1b0e40040588d97201a034402e902921de02a46d08e551b320f145e48230800b310c014806f006a344c000900100161aa40588d9700b200140048d9306aa40340f2829320d5001601a8d130162365c01480b50166004c0d18005006608c41b18d988017002401a8d1300de361c0008d9306aa310c01480d100ba004c7f980030ec604840b98aff1b1240d46c740038122023c0058d8f1b1203c40f24001988600a40688d9101560d249798c430052034401a8d1300f201fc00080028157310c004806f1b0e00a405c807500e2000c0b9817b1b12368403f86a91fe62e84348829306862bfc20e407f805201bc6c3900102f6368406880351a2648ec03f8d9726560f3c6cc8e551b3d000e6c88c4300de361c01480d1017600d4689805d0ec640a47fd80030d524134002807f03ce0eec1d2857d076e3662038c06f1b0e00a406880351a26024404780ab1b1e36240788fda80cf325c6cc40099b22002401a8d1300ce08040ff81231b1606b46c640678052034401a8d1300ba01bc6c38d9502f2019c814904d0ec61aa405d81051b2e02bc6c6829922861fc42dc8d9d0afa01c41188bbd1b3102be004806f1b0e36540bc80351a26017401480d100ce1d8c35481051b2e02e470d80af1b15019e0048d9500de361c01480b9016a004c04880930016363c6cd80671b1606bc9388d97024604143548ff3024e386c6c6412785320792091c029017200d468981ff03e23632082c029006a344c058900080cf00240378d871b2a00d4689820100ce363414c881c80cf4cfc004cd9500ce363408281231b2e004c0488d8f036a024c6cd8029016a49c46c5808f1b120024149806f1b0e05e406880bb006a344c6c88127201a02bc35486cb192e366439a8da1029f14ec10640af805202ec0574127824e3f6494b41239b2204140488d8f0052400401480d1006a344c1e5814f1fd23fe401480b9006a344c058820120c6362c87b8122829f00d468983cb212904160378d8702f200a406880b9006a344c02e876320521aa48138d9d020a36446cb80b10402362c87b9051024736642be81c4820b01bc6c38179006a344c02e802901a21d8c35480bb016a02cc0098be117be36446c982a5055e01ac6c580af902249ac6cc406b835a3f82033c06f1b0e36540bc802901a200d46898067268a450a033c29300de361c6ca81790052034405d80351a2640348008d9103fe019c6cb8c971b320f140f58001001630e42c04067807a02c41e58ceb0d52002c7f981e48053019c6cc80af0052109c9928da0805302bc0338d9900d600a46c68d91006a344c03a806f1b0e05e40bd8d951b423fb46c78105024240340f4853b175d04160338d99006a344c6c880291b1a07fc057806f1b0e05e46ca807500d63fb46c78257268e041435486b11fe61c7473582770dee15f41158d8b1f620ee2082cd9d00ce366401a8d131b2200a46c681ff268e02c403f8d9707762f42057cd9d015e019c6cc8d910052363412b80351a2607fc9a381051b2e00f41e58ceb188a024c0a841058246363c04c80af00ce36640358d910052363412b80351a264d1c02e807506c6041481480931b36108472e410580ce366408283b100ce0c6a091cd9d015e019c6cc8d910052363412b80351a2607fc9a3805d012240ac814857d208a02c46cb8363076a041601a8d131b2200a46c681ff1b3a41140588d9700ce36641dd83d3029d02c601e83cb265902be6ce935d1b4236440148d8d04ae4d1c01a8d1303fe01bc05780b11b2a019c6cc806b082a366c04d8c00815f1b7c0338d991caa365c6ce80351a2602bc0338d991b2200a46c684150796366c082927e82430a4c009807502421bc2054c01300ea048c05440679b3a0e846c880291b1a095c01a8d1303fe4d1c03a81b7078a105c0c38d8f0132099406780671b0e069c40381eb80ba1d8c8148ceb179a1aa4826800500fe04940f241a782f2) (ReplayFast.packedGroup 6 0x66a400c50701811a5631e83a50a86077c2c3454f8a86153c34a46a78c76493a2cdc2f5230a43720b0c59b14d2058452d85ab14ce009452985ad143e28f428384951006166e0b08a5b0b5a17745308a3d0c72200450f83a50d4e299c7d087df0fae1ed42cd858909fe433c88589e28d4f201c0b0c161100228f20b0c02514a605845338a3d0d4e29a428388028d4f058453386a7219e17744f18a610a863e843ef87b523c6250a353c4ff004a294c40a816114ce238451e468b87b231b20b0c943147a009452985a514c21a9c30f881502c24b3c7f38a690a0e16c485d8f99143e17443d0899b0f0622147cd41618b4a29840128a5311961a9c31181610592278c0ef81250cb6239453485070cb21a2c76092851cb1239631f8d1f0bca1d4c0fb8e328d4f169453086a70c7228f2353ca610d4e278c2d88a1f1fee20540128a5311ca28bc1bf8a3d074a3e0427f8507219e29a2472c9430c3e058440a82af060a266c2e88f4d1c151a9e51e89f9050229842a18ff70c3e05840128a530d4e0c145e288850f7a1e5492a84f71491221621b88848d4f27e4140829314c2150c7fb86230c3e158c0b08815004a294c4cd85d10d4e29a431f8943039e077c0e18e0b0f521e6434d8435086e49b45178e6d094a161c1d28a1e8d4f141c35348e38c5a174443048e194ee3f8a442ca2f08760e9c524485da112094242dc4ef0f9521662528f6690030094529848111951a2e0128a3d0a46294c46584811f321e8c34546bd830a1af2345c66d004a294c53487b10fc220048938a670c4616ac2d28a5b14c2250c705899b09ee45d4669868a8a6713b42994815804a13bc52941ed9c16471459241bf83da06fa409c4a308bd2046251813101ea04046d4451389d605347c14371955a102218ac61d102507162a191e28053121c8fc402586e246bc23980290bba2054251802514cd00a61b891af08e600a453380250052299c0e28371235e11cc5308a0d1f421f8c3a4834d06121a4c2fe864711c2278c13e89f880530dc48d7847309f6204450f885b0946232c51780290bc642cc91c8183194e10444a184f1021e0ddc03b91aa80530dc431188e113f228f453084fb062a2834014816122e900a61b88811143e13ec8d7847314c228f4251862311c227e418a8a0d032a29a41d286390a5e22141f48aad11c610441bb83e1158e00a45e2431594d218e497e402993f228bc465885910ba045c18384f1021e00a492f8f811c22381c06b851302fa0c5421848e3945e232c50f840301be40840878e11225e34b2442c4fb1109238627d8cd3001e2216624840d10bf014c876481d96c60d3240ac8150b4a299a40ac371235e204432684ae838b071442f885b032a064c66841c5838a11cc012c025147920460e28a3d1196128451785b114ce1fbe278810f1c9211420e2c371235d00965348025038a28bc278915d221907161b884fb02c2189c3f78f1d19e61f3c2878309149210f426e8cdd18a6003c4fc8307062606541ab89e3038a0af20b0c66f0cda41740b089f9029a29223f7c8cb0c4e13ec66989f9102228341d38f5114923f248b2402594d20dc40658025145e189c27c91af0fde064c0bf845507360e344658a3d141a495c408840d13f2334c87648119e26203e7df910e8fdf13e40658c4902fe34fc1ff843f03ca47ba012ca690c560dc422487ef06ee31240c98025141a27e4657910e8fdf28f4278924114d11e1626b92a08ca70ddc1f48c4886e328f43c28a6709fe18bc1b88a2f08f233cc53485191492194c4654371885614ec27c87ef08120dc422e47ef8f0a299c51e84ff10b60e4c50f84830fde1464401ccf314d11fbe0c284f90a5a48242f28ca68f0b13fc51e87ef0946129c5178a1f0f0a17745348803101e1dcc7d1859f14b5203e31a8cf090071fbc25184f1145d1e1651e87ef094628bc21b84a7143e11cc27f8a610c720e947cd87850f6a298440188078b56296a401c5430b051fc605191f48fdf16c450f85a514c228f41dd83a517e6250c1dd88cb090a01dc6f48d80820b041478147e7860a0d623aec7ab0eea15ac33a90a28eb31864143828902ba3cca39ec05903a91ce61cf80531e811cd6143810318bd1c6632382bf25920b0a38bc61f0c422c32387c70f090623c2387c70f090e124c583470f91c611e44724707a3b2427458588f5090a2cea37fc4fd08b9165e22d85968dfb015c6af45718ae2368c6d2429185220dba37cc45b022d1bde251811688b3116408b46f585820b0c13381b88de313b431086671e56475c85d46e38c621b8630e8ada8dbf199c14090128d8f00d430a927c8d5b200c7c4468b947a28344fc85f3861a1a2a2f5c7590b950a667348e7d0532389a2e2c4370c5e41b22e1c1e50ac23de487445b9887a0fec69784608b3b164c6f0459b8c721dfc3cc8e0c8b2f015c8af839e8ae302746d18e23046a38d22acc09d045e36da28ac36f076112fe05c8c22897728b408788c8885f104427b83ff08151076322869288032f0434943ad8f9617cc2b443a986322bd417b43a7860a4af21b2c0f71da50c6e1b783b4862f29c453f42df96c22e3216bc03104ca088215cc55f00690ad6025808285634aec91942af89fa2f12152c5cd21190a7e522893b1326382c523429b86461b3a13ec30b25a909de2ed8c1284eb0e6c06242618be6)) (q (ReplayFast.packedGroup 6 0x60c653865b08221a5c620839e8e5f06240ae844516b9145e176872f161a175c58885cd19062c2c27785168e5f0bb42eb8c830e2e2d4450d8a2109e22e6401285cd0f961f6c397451796162c4c5cc8fb7160d13a62e88b991e9210dc50a448998aa137a196c01709ee18fc28c90b3032a0cb4957842518aa145a176c717173239c42448c130bba27ac2748b09161a258c5438b0f05da3b4a274c9eb1ce212242748c13802e175c1648329219e1b3c2f283592416079a274ca17117a285423d84e88913284c76689eb142e28640a6848918253b4e2a182810c76077c3e24ecd802e39c431184fb2466178c18387f1247242cc76585d70676329c0f347f1802e42e428e85d70fe23342765c63f179a42ca75ac5cd004939f62ee85b29ce32f845094c139826140450a4e6b89fe12bc8d74e5d89f646bc8fa80e121da325c00f8f46938717442e689c297c3286c4fc85d7004a17345cc8a2125561f64397cfa117c113a64ea8a1509d2475c75b44e9829a13a4397928c871b1b7c2b2880885db10ec58342e98c4a0bb430582e885db005c1fd85530b96087c93e8e551ede0bb41ce838f2609019e21e8f6f071a0e6c0334e55802e49f40ad8cff07f60bcc2f58c01014234aa5cccb990cc2288a3cbc21b0f2e01ba724c7391edd379623c8b1e9ba313dc66942e9802e4c042a98f8705d23dba692c5d700490ba601a839d043e0ba46bd4c8389e6207e28c881e9733175c5cc4067802e49f40ad8066976313d478d4b998cc60092482c4f5094623b628c853e856323b448241e19a3e17f418081e102b60564158488b89ee0fec67f84df088a057241ac017012a477c0198f0d0dff0e3437f482585e63f2240cc6490771202e5cc813082330f0475a40c386ba0e1205ac4490231005e40c8017106901a621b86de80cb3a646c281fd1d81008e0fd8bb08043356c6a981fb1ac9005e88a888b0186005c1828fa509f6320c89b880b00d2019472480211a4607ec692402183fa08046f24017802e00840898023039a222c06180b51ba216b44128e491016189c71883570a4d320e44583050186005c0118c830d05392603480651bb634840ff8ddc9c6b379469281fd1bb938b63138f749c37129c7ca4cf1883233c2708c4f51e5938368f48df89c0f34dc0fd8d349a2b07f471645719a2a36bc09e85709b4b3fcc354858091c311fc47046a388f21a8c2788da49bab3b8c72246418c8219726e8c06900ca43aa6e2c4372291369e27c853e8a9f13ac841454d8a9a153a6d2c4792251368e1008d5c9b43087c7ab42f58c360bd494e4d9f850227726cece750cb639ea5cdc753173642ca1e8c54307a11146278810f08a1366e8688d999eb247ea6cbc0df0815365604b905499d7466c6758a429b2713cc27c844681ab03546e080dd1b75035606a80d71d992bee059808487d708b46d6414b87d60ad2006cafb001a052a694cd291f5136460a6900a9b1f0c0c17b4d8d882a10b483e809e9b1712846c4c4f908c506467868460824706440914d8788d2119c76b41ad835a2b2a1f5c5ad07d535ee336861b088a110c0194d79a10209326afc479091625c23b0c04b03a50fae02583ea87a31ebc3b087b50ade0f440fe85869a9710940374d4380a2074a69dcd4b1ad134b6181821b049934a60af82fe9a2702647384b95811e2e52678c03b03fa3b4256ac46702510bc60c482f115a933ae52b850f146d2e1e8df8b8699bf140c2808b1e9773189c5dc4cdd864632be18082f6965b2ffc1634a9b801e292254ac9470386267a46dca4108f228ca469c8d3152a236c23c88d4952b11ec2498aa691a7234c54a84871535145e279851709bd0e2e1c58a2e963b024412a902891db438c596848111d924168718905163a125c5b44c97881a224c2044c518c8e14643494c4b8882044a622d2c10c2a3412621c6650cce27c261cc14d16f11f0e502814d13d117e630f91cc83cf1a040f342e18e5a1e4c17085f90f8530c60c58fc898471a4c3d184ff1f31304e8e491471f312f862ee8a1c97bf152c8f14bd18d0214fc27f80c0979b060c2004bc99a5204f46e84bb584d60d0a5d7c34d1f7e2fda5d5d1b914652e9e0f188c2972722e408789ec970723340878a308fab27a43ea89d296f30c2c9464b639e2a40ca37ac6170de92d7656a8f7b02b92d2e06f922d0821203e4078ce096870c1416a4b3b814a044a594d0d3049511be21d850f08dd2c865b08b8289d313a486d453388ee14ca57fc3f7260d2b96277816a95bb106c89c481389f2204a403c601100d2b6e335917494ff105c9a94a7789fa47ba534c4f32605299e069929094c300dc9584a5b827649a2529c46524cd287e3268a1e949313d466e444b8b9a112a51ec28b24411e1e3178786945f13dc5a54a1f8c562e4a506c30504a127e6387920293c7122484e499b8b9a42aa4a1c3011ef92476144906e91f70284882436d86c60db423048f5962e2ca42838b2091e3073c0e981af2571239630e8a4a919701547c9436f8226045c02b8f62825305cc09442bb805e04cc15982bb06dd221626c8f46910309942e38cb68d2f182c34b4105820a2b941e383c3077e35ea082c10511020f341e48d7e91033bf41e78d78820b041477f4815a26a3bc2403c6090c2e183c18d480389f60e54204426784ce07da0b0c49911023e62012c02502c2) (q (ReplayFast.packedGroup 6 0x3f6627789a8979b2f34349402989423794014490fa3e6243a575c4ef15d537960998873088236a2289c43b0a1e144a5c3c9dd0916275a5b2c48b23412abe2778aae95472a8c24388d896b718bc3188aa296770e4c27e87290152110459d84109663095c8904ab996b62e1a55bc6310c5a2ada378c1590de2137c30c8db88de305642704155860600bc00d89630de208540aa80ce9563003c26f4aa58aaa10ba3eac62d154905460a8850316c91f0e3e187d495332ac42458a98935f014459849ab957226ac2e689ae9573173c2e88ab893970c046f249c9939627242e78b549fab198c2e787ca954b18bc3188aa49f9f0cac57a4fcb9eb23cba178c51905e21a4a38bc18b0e2d3efe31586889f5f189491a4fa98c5e18b451d4fa181461032596c647165a433a7c9c10105813e2e27884ef14513e0e44484ff251d357e0648cb692d3357c4b4435186a21a0a408c0f501ee20427c0c26504452cc690a80a6922b191c19d8b3091ef23dc48a8b3c9efb0afc64b4f75a0c641441244aef8cce2bba090c12103712e1e5c38b769ebb170c94f4f59887a13d469745e18bc2033a7a6c0b7017614a215fc0b723a107be182885c825b193425840738c920afc16081ef025a01ca4b4c96708fe25a2799c339019d3cc61978331019d30be15f82c3065e30ba796c36318d93cae295818b09c12b8e33e8408815f0a1c70b80af15c5350e1248d4304993ca600f80829e3743240124b1f89362c7a789cf0d117e121c5124f0d88f2124c4604f098612313a783c50f1f3d3c1621590ce9e07199c87248ed89e623b2780c4eb1b2123de243847911ed3bfe2508f669dfb314c1634ecd8cc23eba5c8c6610cc62e42577c66315dd0c9e19380ce9c47141c9264de5863e258a4e0c4eb138134665108b1993aa1b3c58c8b1719c21f643eb872d13d60c4c946822725bd2c664fc86cf13aa27ac18987ce962b13f43c2c3051e490e3621c838c8d9f064451146a19bca2c52238c5cd24850cb647a85030a1e2c62113c3131e2a1cac3e484ff044e4a3214dc1250a1e1a82113c1491a7d064633481910c4e39f431f832d1d9a089c2eb82c91f2a0ca486792cf0d9e177468c85e50c26061479f8509087a2bfc217839b0e7206e47874227832239f4196822706024af431f829b1d9a3cfc68f42278bae064473e84711c4618fc33489351d96410c313843d044e073c4c68c1313aa1e140124471832239f41968ecd13d628644ea84ef08e13b3627c84a31e6a0d5c3348bc49c4739f40c8832d0cd20c141574471942a285c45e919d08e11e164f58a15117a04941058e22844f06f4113432d9cfa18fc0c8832d0bca3b3419991990bba175c3c28ee3050e0ccc31f86270cd2415c21e83211ef204c416392a105813b8e143818f0316204657182c68f0b0a1c199863f0c4e19a4251851d1e6a2044163878515c53b5e8ab82c69da7187c8494ecd9cfa18fc0c890051ce3128c0cd432d865a064473e8669060e0aba196c1911cfa286c73885d713fe39f430f8b991432467419680249d97148485981891a7d39c648287f1216d38a619183010c8e433c9668fc69b7b0c145dc4d9589de1b826bdc3070d0535262778a189a2719a45dc4a9b8bae146454d479186ee366a265c7910995334610590b488e30534238479b8f521e6c85a4ca7a13e0cf2641c5930b164b1a620c0bb0196065a609c1c314353006852832a966314743494b1ba2d21a4a58bca2113c722f42438a1491d72cc44758487163509be59388e7090e2c5a0c8ca13032209bc18083231a9239c48598be1053618fc2eb85e50c4630040e7894303164b3428489e3095636bc4c64c0186020c8c859829b0bae17940c28509141a217400f8059085d2f8628e8b13832a20ca4e1d1bb1a3d1c5e26b815f051e413a0f0c51903c106460c88a12865b173493b91d7262906464ff832d0e0e0642274c1c31c1609c43d987051e0906465f0862304de0cb438b8a1b032213dc66984e90bae270a274c4f709e22e6433b8715131a13a41bb841123da24d20c8c5d71d6a13c45cc87a50f3e286450a8f31142d005e00b81909623005c6894b0f802e3652586c0171af5232e00b88ca8eb3005c3ac459b802e166a2f5c0170bd5069e00b81a684ef005c13b4b0b802e49c2004c01700112a1600b8a849613005c9824a87802e4aba4b1c0171f950cae00b832a9067005c6684805802e47f23f5c0171b790c7e00b831e8e73005c90b472f802e4372378c01722e11a5e00b8fec8a13005c6534367802e3002067c017019d00ce00b8032865b0cb431f862304de19a428485190d2e0a1c2eb8e2918920d9c39c469784de0cb428484ff142a22f475b89d48a13005c2f185e50a1242ca28bc7b723c5142619b85d7194e003c7a0432d917a28843f78a1485db14648cc4273821e22f2137ca1305da13dc50d851704de27ac17687170cd209cc2d291750a1228541968a1c8a1312ac7ca432d8c7210dc49a8543173226344ea8e0b05023f52139d0a9065909be50982ed09ee286c4f582ed0a2e1c5c2eb869709e228642ee8a151d6a27fc49a8025143a2e643f4879b196a151423a84371e920e0c1be87eb0f4618e47948283050a11d45cc8833100a3e6437884190a1209bc1398fe48d2f005c31f85e30c4619a428c88ed0d2648e42ee872f24f6110c2228ecb1f9a) (ReplayFast.packedGroup 6 0x35126b3cd671db20f1476a4d799cb204e470e4b77a09221da4acc8b116ee25625eec5570af50a6e189828105352c5e1e783c51b8d24b65ee8d98925735e46ab491382723902158c2b121c6244a492cead027a38ba459cee5162d22ae49589251242388c49648a9916222ac45490af11653666779911b1ae535e675383c51d5535566bc91231aaa07fc73d4d799d42368c7364d5b9aaa3a541e28e909aa7354c0ff8e0c9aa737b409c8e329a9f39fc1e28e8083ab15e40ea4cdb99b6356c1e18d5899b70f1c1e78eb890c3357475d83c51d7d01e613d909900f116563ea88608a2b165428a4cc1817203240cc48f59aa2354c1de8d4e865b0cb447a8cdf165d311e6cc811e823304641e583c51d65046608c8eb8800300e401b8000967b0f2c1e08e509247257c49183bd1291205640a8b3d227e35c2489d1b5122612145b44bdd97ba35c41e18d6c97bb0f1c85343758c2e0dd25bbc12512ed2c5e58b8eea96cb01dc0a14b4d8c6a431259ed12d077a35aa59dd12b1df52c5e6b983c11de50e4690982c2802f03b4623839909fa0e442088051002e4bfc05380bb07fe3dc2551c4eb16992a7e27c84631c6248042b68f189203126c2418900952f13ac5264a8989e213ac5134a2f89e228ca4f4c7ab0f7e43448ed91fa93a713c459e4997872633024a8d1bd152d0eb632887d90fb61eac1d6438d8eea0e3248dc5cf10f523662758b7691af152c80048d581be0942469cb65144a11fc51448d1a4fe0f9a002c3030009216e2758a0488a3198c5ee42d38cc618748ca4005851a08647ab8af9000909be334839319822ee2014c0250052193413788d308a209bc169802911aa120c2d688d088a309bc16988d9005211cc46a862f0b9a198c63286e106ee13ac46b42d384de00a432688d3005209bc169849b090e16b454442d3805209bc24d848708e62a2416984eb1ece2a7a169caa30b9a198c8d486e084fb198c370426f84de3c4c014426f80520b4c13785ad10b509be014845105a618c433184730c9a09f445a84830b9e1b8c48d826f11d5246e7b38b1884df198c239864d0b9a3194370837709d63d8c137848311f9114601484511e2611cc59d885b917a120c460445180520b4c24392e685a700a424d848708e6193413e85ad162d09f631886631472173463283771ec63f6c51a4155839215ea014c029004901fe1c78a2e805300a445b807f005209f432682d308a2055432a87e30e922c944c341558caa1f64331891b0b9e05541a583991e6e3dc42d6894f0b3e083c556894b12aa0e9440a44518caa1f643d5892f254a047c4ef427d805209f44eb87ef13b10d2e955894c84fb00a432682d304fa066c4cb892f09f24bfc1cc859f082207d4107824721d509f6313802900fe198c13e84f919a6277c4e8880f13ce17742e6864d10f613ac4ed8eff0b6509f6014827d0b9a277a13ec6550fb6198c30e885a82ab1a544a8407f93a600a601486310c9e1f8c3a487d90cc619341698ee3033601fc0aa827d13d222d42e7827125560d2c45f8451119d27a6318864f0fb209f43f187490fc21b645928851131a267c03b8147264e11464cb830715363dc437982a19e8e003a13ec72d0cc624646e885cf25561b8c428893709d6251c54d893a82ab24cc4ff88bb00ee18c432787e10db24784501407f83361894318864f0fae1c8478a864d05a601fc150845104fa13ec8b08cd3119e22e42ee924702a909f615086250c9a12bc13e8cdb06063c72228c07f05421894318864f0fae1c8427c8cd304fa22e4923859f119109f6318864f0fc21b6413e89eb13de01dc8f042a190a209f44a3893106063eba03fc6310c9e1f5c39087d90eea01fc2288a0280ff22ec49986250c6213e466989e914060a0403f812514220a842ee8d78a013077c800c3a50b0d3fee2e786949ff312c46224ee38b5a00a26e8c91922a224c26bcc1df14152cc60ff8b30932f13e47d28ee31ff6336a014c6310cc61934169864f0fb21dd40148ff9132e045c86f8c07145635e4699827d148a37444fa49978c62193c3f187490c4e24fc27e827d13ea2c9466989969ff70f842db4ff98c62193c3ec8ff18f56066c86883770f7e31241f491fa969f229c0e188b48d2b13bc43d4029941218c432787d914061dd401484519176114450040298c62193c3ec87ab1fe2189c5a784f919a618c43278a030fbe1ed401489ff126622ec4f4869500fe282c2ee8a10969f2d3c2e6866310f53fc6504811f1fdb24cc0e1898a9dc73e9430885b708c2375c81c4d798c62193c3ec8f1b2555235e7b188d69983375c64f83d71c61216e42d89dc97bb173c97d40298c9a0b3c01488ba963313ac4614155941609f44fb4027804e0552198c3311dc52c263268b188fe314643f8446f8c6a11ba130c5ef04c10dce30a837285e318341784825831220923cbc3030f2d2bfe33d8d7895c313dc57f4a77887e29da569c663198102c616480b0875b187c1d6475989de467a2cdc28b0eb10bae175859a854b198c15242618ce209822dcc4f70b710dce1b98bdc92c748bc58448df89064c220ebc1d715c106ae12e81aa8a8f45ac4b1437b86f6151c2b448dd91ba11e424988de91bb23742438ad29fcb126c24189029fc7495c20442f18c320bc493d46a18d42120c2478b44970b13bc5c24fe189d62bf27edc4eb0dc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c41c685cd0cc601d48d4827d1466078454486e092070c04191916b0cde3c742fe8be11a3d09f61c691a909e2173413e46718ce20e342e686630dc73e2c3718b870d2a2772338d0a516260e3403a85450cc628cc81189e713fa0a044818a40871b00941c68627162a19c24d4c4f7017a17ba4d1c4f707f6446430184db1936062c7d08276871b19c4012830500ea422c2eb8a2f2046279c51989a314ae122c32887d9071a27f410d8d2d0aba3f7c05285d913950e36396861f21060a041c68a4d2232180c300927d006a052410482e49347422c684454189fa10f41fd85b925160ddc01685410ad119c6338802500ea46a42eb899f0ba22e0472686e1152e16e42ea8377202e2992338c075134600947c585d714ae28cc24586550fb226a44cf867121c926a652b848b1f39268e01290a51a111e5e1828f1f1bad159618284710fbd01d603a864d06820c24113c2d10fcd06de1c98a9e80eb06dc3cb82271352158c4d180750aca26ce78d8314844f1e5c0db8227135339344d48bf70fb2198430f8f8b0f49089e5fb87d90fae198430f89a300ea26a495587a51fb2089c27789c69353158c78d407597ee1f6439686610c3e174497d802500ea27724d1cbf70fb2198430f89a3136a26cc2e692fa93472fdc3ec86610c3e174497d89f28f2f13ec0db8bf70fb227a401245ef87f601bc3cb86151ca90c7e10d8cb91a963f7c18f456589d613bc4e641c59352268c4d3848b1e8506de2ea85ef0cd62fdc3ec86610c3e301c1828bb9200206dc5a387a4836f301c2f78305200219ac5dc8bf70fae3c543ef87b5205a40bc0db913b0aca28a20dbc969038a06da2b2cbf70fb21dd43eb8f150fbe1ed489d880914a224f42b291e2a05f291c0e2893aa05b277489d89daa00344643019000980f17bc5fb87d90cc2187c60387a51eb640347c54c078ba22fdc3ef87b5130e26640e289188bdf301c32682d10bdd301e2ea866117ee1f6430f8c070f4a1eac2b184eb053e40ae27d83fb1a5640a60708c96a01b10f4800ce4b19fd301e2ea85d10c9a261c8008e4d180d40064cc89190d4a2622603c4fb21ae4c9c1688117180d3f6e1bf8e589a13064c6844a9f89422a7a7d3c02f02bd25f6330866512f92d8e7d68b630f5117be84587e70bb2065400443ad8c3a0eb42f885ef21253e7e2ea80249f3b21f454a90669e6724e44c88e0b14752e0631386650cce293492889fc96e30ddc96e42e9a6020ba22adc54316e106ee0dd903e837f156c0df4aa98c4e2aa21b9c42506e515762ae8b808dff10fc37f4b5da0ba2d72039c28b00e5320e3248c82899713ac2654835809e20d2174c66b05d10bd682f82f4815713d40554811851e2042596c329165938a6714886885d7025c1754f1982fe34fa785d3270ba2437a4a8c95110f5371610a92d10bc6142263dc20b13e5240e30e84791b89134e5e98ccb040231ea24cc4d308fe126448145f58bea478a590c26116421b8277ecf2500492a7e7b18a9e86b30b441ac44df812e026c26f4ce7891e339a6c6cceb1f3d2c7e1438efd05f1241e06b8d8c91df241c243848311dd241e58f89069dff27bc772d10f1405305e08b866315e6305a771c0cd1f4d3b5e6088d591aa1343621e8e1118ce2d8237ac6150c1e1bd25b5cd0d16d62cba76ac4e510f506fe14481be84c70c741314eb9a41e2ffc15e4b6b89062daa759c32906b13a8614082e49d2b0f7c29f4b1383262c4a748c56d1a13065413b4cfba0461b825eacb9917aa33ec1e28d089d1f3b7c77083c51ad13a0e3408250838f3a0c7568ef9038e35ca73dc3df095139b676b90fe9ccf418c8ea4e59891e202272bc4f309b9212e240884a92ff0f844bf4e5189ee48ca727c0a3106539062848f409ac70cec799497f8d024c8a458c741069d22b645688b112ee12044bf4d59982235640fd8d628f371e6c08f4af995f2057a62cc28125a52a0e541887a96e318ec0ef924b1c152af633481bd207d2a0e54186e092e3070c62c45178a8a491428b48af915e2a9c31c8abc915f18ec31e8b70802f2ec400b48ad915e126423f88ac915f25c424388ae9c7f25a44bf897708ea25b256fc3fb15bd236627788d88ad70e942b54b5989f22d646d34e338c8e0b045ff869295e3199c3318af09c1b060c3494ded8822013c0538409017617ea118c03b0461347648a883296f3026c0598c9696032c0498543fd80660ff42f548eb8c9a24044754b59867e1b72590c5f118b115062a09218962f150c2c24aa389e22a8a580c61516b12346468840895db2de45768f0a95330f7c7b74a838c5a18c454c4a7586ee16e2185c30b14ea2a0a576c20902921b1a562d1c1248a1fea55ac61f25b91ffe1c987fe94df015c0278f36868b0bdc1a282f703123d5a18bca6f062e1a8c53c4aa989fa3c9254ecb171a3929c6066917a8ad7150c2c18f9d0ad50dd630c837492a31b8c4a842d78aba0b5c5c0430b95da2c041858ab4862f2aa418b831314e22b1253ec661239d05460a88b2094df2a7453e830d061e29ba6e8c66d2161316630f918a96ff31645bf4b8b82f6399a5c0c3f90b952d868d284dc82a305445c0850116e52c860a88b8a85bf2d8416f8b210a022dd269dcd3b1c7d372633c92b70821371e1e08e8e962f2c5c6e44d7f883e10646bf4d219a4207ec6914da3805e0e7a6ccce571c9e) (ReplayFast.packedGroup 6 0x1a9a58fc2871cce2c7a18fc309140d06ce180821b0e76350c0d9828d063d3b3e1438d8e9beb13dc5e24d5b8c3e286a6a8cd5b258a0f3c1e18d5095f712148fb401980322bea350cbab0d42380a6b7c5ad0561072e76789fe8393072c0e480328003000403d472f8e5e0bfa6a3c25703f637d25bfcfed14110f8e1f1922c80a70164029825096df35bc6ba84c11a8d2ae65bf8ab916dd3c6631586e088ff11fc8bf406f9a02185c0374edb88ea141c2768e779eee43c271ecaad1f66102271cc4fb13d138963128f1c9c4312840544d878fae3c5489d45918b22407259bc6a1166d356620a87ec883f0ef497840118d963fa4236841f002215fa69ad1d31e952dfe55c8b7e9a2b3b6c6c38e3d08ca38e2608cd15182234d40fd8d5908d234da69acd5108d234d2608cc11040207fc7104dcd830606148594d3d827e447c09e8dcc9a733a6476d81fb1d81345673b84691c4a345469c4bc98a76317c72b490992122f2409f813b1a79368e00d8da29e0f083c1284d658786359273bcd591ced3bfe1db83b501764aa2745c6430cb937066a38e65078a398a6dfcdbf1a360f146e04e8980ba018c6b64b3b967635d22e4c5c9049539561458f7a9c93191c1948eb9219d391e04692be831b182c0c6445fa492117a719c5c70bd938c61f48c469c3f38046fe83bd1bfd385e8d78d05095d3856831921305ed37160e580a5141905562ab81549b1719b427b91749a973d0c7c68d328e1b141c3864d2f9f26186a1fac4fb094238c40a1856d07ea14b267dc19507323cdc6848ffd002d32b63218e1498f713dc1fd928a8e1b18d48e0870d2189312e0f991d3037130e61c7839d0e71301e3108a2a97c32d1c0904af783222bda5c5c93b0386264a5c3cb7d1f6a414416080c902610486321862302420af25c0c661231d0db60f2836c851300b41448e32968f202c7bc813081630a1c18e80b110d129de0f28a7684c7093412881af04c514967828525219d2cf635e8f189647148486743f581760fd464b4aed89463e52572c4a1015229bc42d4ad18c86188c0c6c6150c320632551c43708ee410254bc5090499281e1438cb893a33a2474583c511e925c63238970937313d44dc49cd819e109464b49c7a2061172013cf31004d26fe0a68ad0937b13f420449bb99fe00d493e82bf03162c424dcc43d16c126b627888be8a27198445c88c10a26230a4d4c61f1f1d09d600f843d14d20e6c2dc8275009e10ba4d3c647066602ba4d2c0df0821268e05283971e6d268606480cb0bd925c61998e1690b71ca462580a88f870fec724451f8a3e48c22a0c5411716387a2a0c17302ee391a237c60716450c5e018914086170fec7e542eb8ba225c213ec4f113d9071618289a280eb0534677406780ea00a42eb856300ea019c13e830b0052408c32887d70fc63c540e283030436093c2ae82eb14ae1d6439780a51a590bae014821b0aba0c0c18b846f175e1d6418482eb05f511be89d8a04862f0c5c50341c5a046071218bd16113b90c2e03a827d00ce00a427b89a907f6175455f86510fb21f8437387a3062e10f45248fcb24fa13fc2398149081a02741858f9914ad0c2e3fb8ae506150c5e03a827d0052175455f86510fc61d243ec872d00ce26a47b783770c9a0c5c014846f13fa284457689e688df3e2c77f87f72482141c514427d80ce01d401485d5157e13ec13e8157038b07143284345874a120c23741c58fae3c543ec872d038a0d142a09161187227f22a0c9e713a23c1c4ec43458f86284213ec3030436334c2ed8605068907163eb8f15149a276c8b08a0482af42e427d83fb13463dbc20680530146091436385eb02ae09da033c06700ea02f62eb802880cf01d4014902310b6071413e899f09fa19443ec87ab0ba226842a080bd00cd09f60e280752046216c32887e30e921f64014827d134e261a13ec66121ca40347ad41c580ea408c01481c515463dbc1bb899f0ba228cc27883ac838b01d4811885b0ca21f8c3a487e10f46158c13e89a5038a269e863898a934b00a427b83fb0baa103464b869f0172193416681cf03ee43ac48c427d8cc2174413e485b938e06dc03a8029138e2aa418390b900ce216c4cf89a18ca21f6454b8b3c90b701d401490b915520c1c0338bf70fae3c543bf885b0baa268242dcbf70fae3c543ec866100ea43944d2916110b5269627589da934326944dc89a0934b269424189a6934b26ec8b089a4934f269c8b089bd137e479c4dd49a7934e26b48f389a4938f01d401489c720562734551caa30ca21f644cf8b3da1ca2c563328a4c939b2fdc3ec80750cc2158c326802920562a248728315059a073c4e68e4b235d27361ef8117264e37f42b38dde938f01d4014838d8baa0e324dcd16113710e362b181e18c9a16ca0a1c3931c62375c6c583d72042102a03ac9cd03c213f43138f5302860e342e6866300ea271a4e6c1e11c9a46a41c685cd028607844e684fd0b9a198c370865118ca3d6c3ec8377087a1efc0628cad07d234ba4e6c6631b2a31ec4ca49c794ae408c6ca49b586ee266a0a1c1430dc74294589414383c20e3403a89e72046173433185630ca2319437087e106ee2a5c36c843d1c223d8c5348a411bae042423986cf119e21cc0f2812507622cf40a146718e76371450641e1871a198c2e681e10dc509f67c58cfa83c3)) (q (ReplayFast.packedGroup 6 0x322c647818d0b19010601f809f1916323c0208de7027204fc7178ead030203fc1e99043031a16347d94041a042101c3f981810df2249201fc055008238bc01f8ea51aae249409c86f91bcd015601f8ea5013e31d2020d0031bce36c462981d0807f027c01f83bb079602246ab403f85ea355c6d88e9d007e1d4417a8d571d3a36c4020803f8d721d9c25c803f045608bc7348e9b035e220413282231d5216d487d40419d3a355c020808d204e411453090eb04020ff46f3805501ca02d4753900307da249205acde7016a030a072cde700ba00bc07280f5124a1a2c753835d082e0eac0618a7f070e18e42a68b170eba1eda1fecc8b191e04fc09c8ead1c5e0ff475383d901fe3f3401781010b1a0ed21fec35d070e158c6f58fcc85eb36c404f808907ca0f7475688211d4d0bce1078db08463027c04440f99a7e045a04fc0bb016e02e42848db11d3a03e46f3809f046207460b28e5e813f074435c80b7017202ec2848db101c6355c01b80d1013d074607c8de7016e02e405d85091b62038c6ab81d114da4114533813901fe38ba07cc0b7017202ec2848db101c6355c01b81d10c1a18645368eab0166322c64780f905e60bd40d888cb06b6074c0e685630af208ac7528c5b0d760e1a17ac0b7017202ec2848db101c6355c01b8e9d14da03448758e6914c208d45cb86aa85e73a7405b80b9017614246d880e31aae29b4755805500ae43ac7348ea514c208d48398c5a81ff03fc7e6426da6623aa2118c1d10c2e183430c80b9191608ac11782f51d35074654580e31aae08c475680b705e6074475280b91d3a038c6ab8a6d1d56299c83886a9045608d4117874b1cd23a6c65b85b50b8e43ec75441d19d3a038c6ab8a6d04da41c41158235045e39a474d80590af20742179c925027e0ff2136c0e31aae08c47568925027e379c05b87f48463038c0708db11d560bcc753826d1aae08c4755841714da034498d80bb01723a7429d84b9045608bc74d819b20364b3c35f42319d3a39a41189073007d145693c8ea885e709b46478c8b01760f6428a8bf284db3aac757826d0a623ab41798ea707db0f642c842f39d5e0bcc75480b7017202ec2848db11d3a0fb4115823511a90fb605b80b901763aac2848db101c6355c20c8a6d01a24c6c25c42f39d563a7405b80b9017614246d880e31aae1064536836105e612e435c86b5204e1d2c931850107d90bce7558a6d01a202e41158235045e39a474d8cb70b6a4c72136ceab1d5e106453680e11b62038c6ab8e9d006e1d9475482f3120e09b4768476581c6355c01b8e9d1d56106453680d1085a3b443b690eb0d6e12e4115822f0ec908c66ab90eb046239a2545c0e11b610bce6ab803700ba3a740468eab083229b406880b9120e10b4768822b045e1dac8758e9b172a002c80d8e5f05e63a8a536ca6d07761642536c0e31255256e3aa8e5e921741c401f822b11ab08bc734876591023a6a1fec7f51bcd001e20b80db085a1dbc8139045000d0e3e7d88ca3088d0b6e8e28e0a852b139433a8f8324e909ce1398a12820f310425f8b0f096e041a0e3cc4103cd06a623b9130834313ec620853b18ce3f8a0b1c92d038d018633c816300c215e48bc406182c64174063867b0c1e15ec1ca838f11aa4a54128866f0cd6436443b80610132100c051808112b6257c48b841501ba095c636836712920a5453d41638cf6092433c85790822028c33c8579081e08ac204816307fa19b43358f61204a0fa494a890b122e257c5638fff10ee105c0d4842500121d9416d817503410ff62d680de85c3140c0a682e082b7056c1fe49bf8cda13dc85641bba1b217940dd8f05219e40fc07982c7031e06bc4d4c509141925f686f8067170515561dd857b020a1554636495d9d7e3b640ff8d82835b164c0d648e38b220412456cc111aa922ae2428f9a90c3281c4fa47eb87763bfc7d983b5005e04cc6cc447588f611d4462465f8c3e301a294c01d18510ee666d8860863b12d429141519f8e171c7e3821d10d217640a881590a1234aa0a8c3011f8e087c14385d51c2a4ba419685d7043a39bc434831d0162455c163846f09ca05442ec8fc7043a2c3c4344151a2ae17642ea866b016e0cfc0af802f1a12142407183b9081616cc0e783df0cbe1fac6aa852912fa22ac0a888e305bd1fae5dc81228cbf2ae4294890f115a30445b645299aaa372c455432d8bae3f1c10e821f050e39bc9748869060202c43358553215a1fac2ea8e150bb216b40bf8b0f1a121424071895d0af62ef427b85291ade197c6aa88ab1b960cb46a88a9d046a359a4aec1cd1247016420547eb8b8e3f1a3e4c945254e26723b4ca9514bd197e2d684b085bb34ac7a08f4c8057007c015866f0cd226fc16e865f01023eec81d80088cbf19b4335801f005e00c47b087eb12450b76584801f137e19b432f86690cd619bc01780310f9234642d281f510ee25745368a8d12962a445498a8f0b9a18cc84d903f122e3eac48581fb0ed20b744d48c4709862a2a536c01f137e00c40fa8877143a19bc4ae86690cd6077c4b28313244a1d924aeca6d12ba077c56749bf8cd219bc06f808501763ee46e447c98cda19bc2d58b27137e1f22584c66d0cde007c58492e10f9319a43359295010a1c962cf9214853b18dc14e87250f9112362468d4a8be749642f946a78626) (q (ReplayFast.packedGroup 6 0x64429140079e56148a000c0071d56004401f80011d4a00346ab92db0d661dc406d8001083e3a92006c2f30006379c0e8800718a638bc0a78eaf0006379c07380011d4a00fc755800d00233a9c1ec8aac801b0ef420b857f08da1b543af8c1a8003001c0018de7007e100c6d880c31d4e3aac06b81651cbe0f846ab892b00021aa46298e2f0022053c757400781a600346d880b500863abc75680031bce00fc20192ad1d563a941e48531089a011c24e8467000e3cf471740478006379c3c486cb14b6011a069c00d1b62010c7578ead0006379c753846508063aac7528a7f0e9a243205ac04301ca3aba023c7091c5d010e0068db10086101404f8c8b191e06143f94043800600346d884031d4a027c6f380431cbe03a475580a70006379c756803f008e355c96d86ab0d920442021c00d1b62026c04f80431d5e13640c587551f92006c0178103014e22141b38cb8808700346d88eab01ca011c75685310832026c0018de7007e027c2018ea5008611341e480b5085a1dbc813900f0ea21e2c5298a5b070a0e2424f8ea71c5e0d6c033842118f2206439c8c2e816b3aac06e8e9c801b000c6f381d1016a039475784d91aae3ab407a8ea7078e108c0698eab24c23cfc0068e2e81eb02d40728eaf030a027c0d384230136000c1b580f51cbe13647ee8acd02be3f2400d8103043a272c08340f5800605946f340b581f6022c210809d1d5a000c6f38eab02ca397c07a8e2f016a3abc26c8f371e7d02d606b841908ce02d2045c09f011503ee11883bb1d4e3ab40018de7007e3aac06b81651cbe03d4717800d041a3abc29880fa801b11a420b803f013e322c29780fb1d5e13640d387550a7230c4129802f001a3d1c0bc8f2505ce3a8a07dc4170022424207ac17f24c23cf407e92bb0a7d039675680031bce355c01c803f022a3aaa061c3d3155902d604680031bce00fc04f80e702f621ac1298b0e800f027c003808b000e0d8c6368eab1aae036c0018de7007214bc01f809f07760f4c03d86a90d6642943658771016a10cc20985e1177902d675680031bce06147578a5b030238ba003c0071d4a14bc755809f0a763abc20c826d1aae0f6c0444055a5b62aac6ac40079d4a3aac297803f000e0f7402a8e2f1d4a3aac75683c90006379c2268aad160e119c7578539081101560c081351d4a3aac297803f000f355c96d80b50d661dc46ac8ea90b4e49fa001c003200638ba001c00301ea0dc4753400380aa3a940038ead013e000c1dd83cd01c9000e02a80070006027c6458c8f01863abc0c285391d5617fc6ab83ab1b623ff45eb8b1123be271c41a40c381f6397c0038ead000614bc01f809f08ce2b5436a86d10f1e1abc24e8449018600fc53391df1b6103ee02a800706ca3d8c08b40f580aa3a940038ead000614bc01f83bf01ea112427c845d01f6400c717846925261e247f486cb0022498c0948eaf12b63aa207ac0ff1b620fb407a8e2e87db027c0038ead00aa3a941df83a108d228543fc83e681ff000c41f80559d56021c75380071d5a00fc04f83c300aa1dbc82280ff1d52100c6d88a67018501560438ea7000e3ab41e18417000614bc02a8d5701b610b207fc0071d5a0f0c81380ff24c50eae01f80071d5a0f3c53386b30ee21aac35b80d3000614bc21684151d52242c74e43719916323c6264007800613ec00381170942116c1b84007813e000c3fc8d570a5e00fc6478ea707da3aac495841701b60eac7528007085a15f43b7904514ce4a8c6d88e691ffa13ec2bc8247178a16ca1f6c0030942045a1d5c0030a5e09b601f826c81eb03d48ef435d8856033a136d2db0d661dc43f640038006045a072d2371aad000e01f8eab00063ab413683ab11d20d7475380e506c63aac0018ead04da14c45f68eae81cb0fb46ab8eab00063ab4136835d1d4e3a947b180e5016b00fc96d86b30ee2356405a43ed84da027c91b43ab813e0f241e78ea51aae015c042435d80063ab475583c304da03fc50a426d80063ab475583931d4a3d8c1368ea701fe0d72136c03f07ba355c96d86b30ee203946ac826c86bb000c1c98f631d4a0eec7568eab089200fc1ae8ea707ba355c96d86af0f1a039424e435d87263a941dd80031d5a3aac224803f074229fc1f3875b0f1a12742988eaf05eb061496142aba4fe47c208ac4190a62309207fc46508d23abc6028e2e81cb14c47b28eae80073aac224809f08b63a94072800301871fe46ab4003800600fc01e92db0d561d3c06183d91d4d0396755845b1d4a000c224803f013e48dc6ab803d25b61aac3a780c3070a3a9c1af80b5955a3aa2001c09f077a0f2c75380031aad015604f87f880830b7c0338ab8807f3aac020809f111a01040c1803f0c26066a020c09f00aa00fc05a8196807f00fc10780411d4e060471781851d5e11b46ab892b124a04e46f381170942285205ac055007e027c6458c8f032602d46ab80e5204243b46f3801b027204c471740e5991e322c04f805503261fca05ac7f30d3d015601f820f013e06640c08e2f0306066c01f8d570272379c3f39020808300fc107803f1aae010402a8de701ca30d44928aad0169039601f80551bce40840278d570082027c0728181055604543cb819881cb355c1ec8924816b013c360840880ab355c09c8e2f1f9a00bc9908d57027238bc0c0904301fe) (ReplayFast.packedGroup 6 0x13dc118800f07ee221413690d7014200a43e48b7f05ba13fc1f987690b62169429580c1242a128c36e40c18cc203044d592a50696252c4a7894d12aa1e040d440a189ee06f40ac8231001e0fdc442826d04320b741eb84ff1eda0284184833308221da43fb82990f91013627b81bf043206f40ac82b9009a08c400783f7110a3db420883f31e620ccc17387ff11f60ada173c4f70cda06f40ac823107ee003c44283d704da0b740268f6d066606fc2088299050e163c2d94299850e19b42d88643064216942b0801d181a2d842e18812809b06fc16e84f7037a0564118866d001e0fdc442826d21ae1a0c1f983e904320ae42088ba105fe1cbc147839700ae013414c82cd1cb636b40b28dde8533021c5d085a505ce064409b8d510cb643ac14c8957188e254a173c5ed242a2c1409b82e71aa2285445682ec85cf14ec0ce41bf85ce028611881bd02b2003c1fb888504da0fcc10c82b9050e3db41998f31242a02840df86490b162c32176c94b12c22f444b242e7843206f40ac823105ba13dc00783f7110a09b486b82b917421cbc050819685bb06f40ac8231030a003a15cc4f716f1056e5a788c682b313dc1fd8b010d8e0ae42eb85cb02b6056430a827709b6028416e4297a42a325a136c67f0c0a3d5a0dec26d0cfe08c41fd800f07ae08641f982650cda088c0de868d221109b611883fb09ee0a5c00783d70cda08645e28bb90d0611bc173927b128621fc166826d18d10b9e3368bb909ee08c41fd8219052e1a0c302800f1b720fcc17c869707ee181480c801d056e43b420842b7873e169c90a429789b2003a136c7c925de2dfc0918110846334ac10c84f72051086627b830304620864378826d04a209240518b1084db086427b83030cda1a0c856823104da090c695426d8c0a0c0c127824d1b1e028c1b34253856e06e210cc231060613dc33684d907e6094c34183030c0a36e487f8f570d2e028c10c425384620fdc1f984d9060600b400d828f12c636e47ab86970146094427b866d215a37aa118c4f709be17bc00784f70cda0c0c44384da843b048c701421986060934128841104322c2a106c1c10f35074643991dd018906ee31a85070c4229f20d3c4a11ece0fd20d0c10f13ad053e6328024826b128453780a8822b18bc23f83e91ee1044687386550612308c3f04107809e45ba074c107022a041c07488b70b9a187c07e88cf0c6e4a2453e410781d213bc08388c481d31a0433f85b50222233409a89ad09de13ac53b88c5118603a44cb843d19a60c1445e88c111be0ddc7b181a1268504d608888cd0b9a0c54094c0fd119d04462e686630b6a187c0888129118a03f446787a50ff643c446041298b6a044408ac5cd0a8a198c8c186531da50446321867f0cf6158c4d684ef09d623144618aed094610f44828f5f06de233c0888e5481d3041c2da89ad132e13ac4618115118222f42e6830705da233c088863501d22322083c5b5135a13ac46181151176230445b80670c7a233448288cf061e041a08ac0250d0219fc18290d7116a22e41058b4f0f35044601284ef118a22ec088810706120c3c18688b71172192418188b5135a039c4668f5f094620441b741118c6a2302083c6810d1227a43fd40ff81fe009207ec5d7004a177446480fd0b6222f42d580ff918e23042e6854b0c720e942b58583169e1edc922868113d103f62ee88c9119a18b42eb80250a96233432887d901fa231433188c1230e1e1c45e85ad118e173476a89e881fb175c01285dd119218b42a586510fb238e446385ad117a1e1c46040fb9bc2000a07ac1df000503a65a7856a81cf00948d188a681cb144460d40db86120c3c18688b7140e22e206bcfbf013e16f418488b904123b3a057c64d0baa0b540148649117617744678bf70fae3c547df809f061202bc45c40d38a1e2bf205ac2b51e0d027e186834081170c141948f05219e191c2f285d7030a06ec54b407b87aa3eca02ac3cf1cf1011e49c81c31321010e28c826b0d2500fe6ef8df30402349a001c03f008e355c00683bb0006379c01c8eab01b601ec359877100021452006ceab00023aa40218ea506be000c6f380471aae00e401f80db07964b6c02a91330d521aac29785630e9600340c88ce319be3aba021cf2d0085011e021808b00860f740008d96808700440c0809f0332010c00881811916323c821818d000636a475681810002379c04f81972086314c4348f951cbe4c445c188f3029a2372021c0110302000475480031bce00fc04f8fcd18a6006c08086c50332397c75784e31e76130449588e709422e9a008cea7013e38bc008846d08d23abc3628eac8023004471780011d523a9c023926300861b348478add096a02d475784c11cbe05fc1dd932f02bd02d675380011d520d8420d8e2f008e0ebc02186cd211e0fbc2a585b515ba12d4369869d0afa498c04f818516223a6c05a80c31d46034c72f815f1862006c01783010a8d034e1a480011d52322464684c316be18ec14b87c4818710ac3488af4816b061404f819d0a763aac1e18eac80873a9c71780031bce039c01f857f0252488c7578e5f1d46027c02140478006379c073803f013e1d6c368857f0252488c7578e5f1d46010e04b83668023355c49580031bce00e40008ea91d4e106c01f8eab01b64baa006c74f211e338c1c384b50ac6)))) (q (q (ReplayFast.packedGroup 6 0x22c4ca862d0bae0094105854b0b7a1f043ed91930c9d06d6239864d0b5a31145a840e593e6158c072808b132a175c012820b25de1e6a072c64d14a206d42a189f30cce18b430e884f1092213452b8c1f0fb21f7c3eb87750f6a3c5412985d10b9a26540128305038a2aa45218a2908723f6c1be838320260a0c14286990eae2ce45b380e50b05094e3df864d036a0ddc4f9861d0a9e420c5218f8b087a16e414a8024836b2954427862d036a1744328814f132a1f6418281c50eea2aa40918ec8836b016c52a41298bca18fc33686230652175c5918be081ff1b843178a3681f318947a9404390e63e12007c5dd09e6146400792b301fe010c07c8bcd11da182c5e440f9801e2a6c08b40438a32003c48a9199023603e2007c519001e466448a86470bc60bc462880430a1204a407f81b518f2317c0168252836b13cc28c9199122a12241788c510c8e03fc336927b06e6180c222880b05aa094c5be8b87036a092c6bd425385aa0e42094c00f11da129c85489050c46191c33680a11a3a0bc40708f370cb630346d18b7d003a2b2a007c0ff0a32003c31f8dcd00021002007c00f030603fc2eb802921521464279826b10660cf407182cf15362ac40fb80031706314c094400f81fe175c01480a10a3213cc349860b0bfa178c2f284db24f62c3c1f4800f01c2434c9198307049607040128c4714b904a66f98d271b9e07fc4ac40ffa1522c4a07ec3051d66191c1948b1f011503a600082a081cf3cd41aa90b281af03f4057c8cf01ce035c45f80af119a16c445e837f1182481c31a85a51192229c1d283d10ef226b47d140e781ce233405788c7014223144678e231181039e07385ab118d039e2d888bd01ce231427788cf09fa198430f80e9004a175446480ff1c9a2b6c09488b5046217445b841299186187c46088b90a2605342e8900b116a0c3456d88ba81d3187c2e680e9055e4af4337851281ff22f40cd80e789fa203405088c7015e233425185a51192229c07f8e91117607b445a815716b1035e46380a101ad036e2f188330a422a1a06bcf8b117e231434288c1251211d473b40af8c9a036c05780db0c9a035c46480250bba233c073856517ed036e32680db01ce04a206dc12901b6019c108808b119e2fdc3eb8f15101a3424462913b038a230a118cebd087a3844083927c84330b544d340af919a035c05788c881af00942a285cd119a019c10c88bb1d0e1f643eb87bf1e2a03f446780d701cd0866466862d004a15142e680671e463a1c0e087d90f7e16f41048fc71172334439d88b481cf233431588b501ce233410c88bb116a019c5fb87d902a222e478189ad201a2c6210cc349119a2fdc3f187491176086488788b884332fdc3ec8661116a43940008b188423054403340db9176036c1a041c99e6e083c46841bf84e612ec1d288c0837b173c18a41598af20dd40e44137850e39b2050c0a10c4a04dc2bc84fb1e6e2e8c3418faf00c2056209bc5ab026d065e000830682cb18cc31c8b7482c736fc6e08165229d04de05086250b5a065c0c98195037a022437184fb2172435c0df87e702c6273464b8cfb0af63cdc0668269022e18542fd90ed21d6004c00d88a9026e2f2409341bf8b6e497a0b1c1970b5a06f41cc859f1f66189427d90d72172065404481930142158c3f389cd01e6217c13484af13f2370c0b141bd814218941aa83571ba201fc856860f010215ec20184251925065e0cb80e11e6e167c0de86690c4a065c03f868301c2178c2d680a10aea079c682881e832f167c0de85ad032e14740c186930c12385a0dec0a1018348544d08196814316d498084fb0b5a175c2d58de91a120284060839910be15e420685c7037e46bc36e84ff01a2084416a8117170606f2108cb3905aa045c35041bf818216b41cc9116837b37bc01f8df30422377a060c62509f63c942a9857b17463cda050c5ab0bae154c2ec85ad0c4a13ec79281570d8646bc25783991a0a091c79b407f8a7a14e48d7404d87320e4c2d94001843213dc336800d039e42b41748001001e0132000c4f70cda003410c81cf215a0004026c579193d000603f84f70cda003410c81cf0c4a435c1748fb101360fcc44283d70aee167c2d58001050e186c32382bf0a56357c02640018052374c05082cd14c603040ef800083531a44038407f843200340e782e91f6201fc0d48885001d06a610c800d09ee073c1748ab10a3205662bc859f135e104203fc579189101367988f6c801b013417484f7009a189486b807f0b3e00a42d58a63059a16b405080c103be167400640c180522792050c029128901fe27b804d0c4a435c2cf8219014201fc14b89710b560b5203fc04d01820e7403f84f7214219b4312859f04320fcc007888507ae056406183190e5d056614383330c8e2b9c39740c1809a01fc27b90a10cda42b42cf8219193e15ec5ee83f3001e221406080b9242a088c98640c19e620e8a050c4f7009a19b42cf821920c60284060815923320a5a0acc59f09ee189426b81590172325a0acc4f70cda06e43238296818301342cf821909ee3db419982968143418c31286f3001e22141eb8f6d065e094a026c66d037a056411883f7001e22141eb826d009a16741438f6d065e1664129404d89ee06f40ac8231001e0fdc442826d21ae013428c819a809b08640de8159009a) (ReplayFast.packedGroup 6 0x136182819b0606071c035853b009a10f42648bc91a7e00b407b8bb103a501ae0e3867b060a066c340862706c60dbc6c48da90c161864220853f0dba2d6404a8bff016601ac0938691025d049e6d484410d0214fc5ff83050596049c06b436f838e0c140cd80a10fb90d8e0e38f2f1ec60e643ee41c7860a12fc620819b06060df40268d3f0a3614ec284824b1e5e08a4016836e809b0c1402681c6812b066c34083e106c5013633d8305097e31040cd83030c4e02540708509096e060c0c283811686265c53b80a51bd20ec41ff83830732369c22a838519662a140264385805234647478a79083a16ca1c1c3051892066a1c0c305216e066a1becb0f24de2ca21bac02b189d0bfe5ab800f16910bce3178cc88393464c05082f303923c4c48081b713c50bce0e482f3121e16b487142f383920bcc1be41c99e26072424c8fe513c606dc0e48fe513c61264179c26f1e2507268c985cd1e26072417f8473062a17e41bb8f73087e0bcc54f88ee85e7178c1ff8c48839311cc1ba84730c9a07247b382b1001e0e020e4c4f708e6193409189f9001e236c17988f7072a168c0e442f38cc60bfc179438188e610f47b18f6725820ddc4f188ef256a24021bac8f91fca3d9c4f142ff86ea2a241ba837305fe13ac24184870702239a17fc37506e60e0c24d82fe870728541c0c26f036d0dd6012837508e60e041c1862b18ca0ddc7b1870e87070dcc00784730c9a2cdc7b18377224a31921c0c37306ea0df605088ea86eb11cc7b38373001e28bc1ba837d08f20e041b983830142169c5a9438386e6139433a84730a9614fc47b84ff10060fa47e8438186e602845aa437d804a2fdc3ec837989ca27a21bac373001e19d42398f6706ea274c1bc862b17ee1f643df837d089631941bb8c490b4e0fa44448b3e86fb13c45a0437989e22d121bac0a106e713bc077436b86d618fc32382d10bfa38841dd84fb0a5e19a478e8de106ce000c3468e951e6e2e8c4be8d271c02377c6788e0486e3175c72e436b8bc613ec850836b001e20cc2eb80e121c10dae28e8e0c86cf083c0718c751e6d0d7e1b28d3d06be04ec70343659c6a348410081ff1bb50d8e07186dc86bf34f488e435b880e48ca1a5c65b21d50cf608f80248617128c18542e9a16e1694174432f94ee0e6407489bc85b70b6c7fa4321859216da17fc4eb11f90bce2e68f1885e30c140308bb885db043c49b40fd8bba03f2174c4bf188213ec35f81850a5a1b7472083fb24290b9e651907a85bb043c24641c5a116071214ac60905290b3e3178ec682cb18b40b242b989ee147a15bc7d5115d0a9e79c866b0cd248542d3808285431c5c618429989ea343214bc4790b890a5630086f483ab01640ea4283807636946a342799bd6057a0eecb891565076e2bc8407141903be02d819b04a6295449e80e513ba019c1688a4f0b3e29440ef826c81cb094c52a819b00b60a0c528862d01de293c07281511c9a009446985650c9d03be2d6805b03360c1405a80ef00c2016a077c05b0336094c50c8305215a03bc5068bb9080e12cc2aa40ef80b6066c18290ad09ca094c462893d14aa0a0c50c849b00ee2944316864f0fbe1c0c3ec87750c4a0d241158849109a07042bc81ad040e08140ee81db052a28a4259895d020a407c6be80dd076a0a9c1c0837904f2366438d80ef00290a5602d82859b7a066a141c59f04a629540cd85dd14ae2fdc3ef805b060a293c2ea84710049094e46285a50b62016c0cd830504a63e5414280b505050a166e98a810e750a0e02d819b0b4a16c450c893d00ee094c7ca8a5113ba077c311830510ee357434184fd0e0d09b63f3826984ce000a129c19b00b6303c32d85b1143224f403b8623060a16dc34184591a4e066c02d8305055e043c514420b86123b3a0cbc6331039053e1948f0e81ff353c6a6405b81fe29440068a55132a16ac2d88a4f143224f42a18e0b0f521e6402d8a3681ff00342d28a54815709c487288b080b718e487e400d932a053c52880ab149e174402d802501fe198c3168e9f0dc207040068f5a815702ac02dc5d700b502ae02d814f14a218b44ca80250cc6173c05586e109ca3d6c0cb923c8157053c52880250a96189402d862d132a16b41058a19036a193c3ec87df01561ed471489dd127a402451b420b804a016c0a78a510c5a26542d6820b01561f64871864e84172864312805b029e29443268e291c9a277449e8fb11ba62d4451b84a9076a077c8a540ab8f7e1cb42a585cf0cc618b430e89f304a6367c10582e5202616fc0a4814d086a0fa464d8a4280b7295c330814f14a218b44ca80ab149e174402d86e106ee3e2c7ad80010b7203fa055ca570cc2053c528862d132a09a413680250156173c14186e084db295c528862d0b5a286432887d70efe3dbc5218a3721c6479a0a7c5dd0b3e24f44ca8a4f14ae18ac8d18f9e81ff265401285cf0cc603fc7c58f5b149e00942a2899513e6082c2e784f5087a09b43e085bf07d23d642308a3706ee18bc0a7426d804a1f6c3d690d106ee1bac7b140ab932a00944f9820b14ae09b43158f8b1eb60a1452780ab0ca23d648f587d8850b26541368f8b1eb610f452b80250b9e005c9608f5908e60fa467087d90f7e46ca141c0011eb509b601285cf062a295a134c377072a0e6450c8f8b1452339c51b425393e6)) (q (ReplayFast.packedGroup 6 0x31c6fa40b1816205b443140c7a0ba031a0b6c031094620ec0a786e90eee035c8608840829f13c4047808d022605b2058c0b104da053c40b80b104da053c44d8093034a22520a7c847029e00c404780d71076129442088370876140457487950f0622ac2d28856829f00c423981130f8d02c60588863029e13dc8d3414f829e362c27b83fb192e02dc7be888a829f094c2d584ef012602448c041298b9e0092058c26d10c613bc047808d0122035c0b586e50e5602c441582e5050209fc414814f0592164c2d58128816318fc18080b11a3e4af441484ff10763adc420426d84a6227a0f8c5d103e2070c1b983ad06ee0dcc077826d12d221ec332866712760004498426d84da24ec3328fb7127109b67b1847310f6198c7b7802483e317441b98b20838f37cc71b81391ac106c61928326835f13dc7a941a19aa20ee40fd81fd1aaa359476b41358a8e3e9c17d4133a0a60942093ccc10451039e19a81d28193274447a83cb1b8d02a60f9905117b9029e2a182ea80cb056c86f932703860bb2024c18506b900fe0d881af15f23da2018c04906ce3e5401f8031009213ec39b835700ca16842d78e251c7a0b72032c0a9007e035c7ca803100921cdc1aa8909032a0d5c09a830b04e6049c943862300ca16a41b581c703ea068400e80a70ae102a601f83570616012413984fb0bfe045c6228f9500621cdc06b81350c463c940a1806580ca21bc78e4065a54a3e14609898c8093019417a804880cb00c401f804901ae03bc240862312f60d5c5e284f706c5012602484f70cda2f141ab803e809300c406b80ef09020c2c09a8f9500ca14a43e98049198207c46aa4049809240e2032c0650062035c0778481026a3e5466080e720ea3cec67591071a710196018803f01ae03bc240830b026a3e54032826d0dfe02a49568f4f01ce0ec41cc8ceb1a2a073c6c282011d3101968238133208642cc0168ca3019233ac0f8806486173e546c5830b06be13f41b6836f0e6e09b608b803101ae03bc2408f9501ce33ac6bc826c86df0c142d880b486db0d7c33c830b1b160c1431183639eaa149a1afc03101ae0c2c07784811b16188c7a9917519d6148c688430b9b160c1431184fb262e48d401f853f0ada14b41aa8423010109ce27d80311f2a073c65185a10b5e04cc71e82b504e60b764bd886d08d22522139c03f06ae3892136c5231b0a34c46a288ff024a01aa133c0d704e6354c69841358062035c133826d0902121449a885b026a03ba136c26705ba0c141368bb90c2225ec86a903884db099c7ca830b04ce0b7418280d7006209b4092835e85bb3e544978f95007e00c413382dd0616035c092835706bf30f45dc430ba3ba2fa216ec9191f2a00c406b88730a521f4c13681251c5640846d582351c7509b67ca892e84cf035c176811700623e54133892f024a1cdc6ec426781ae00c423d8936806300c449c41f78d9e284c16e8a16806316940184049822e012442d40318b6200c20e3ca8119d2099c65741a1930e2624189899e8063035c50a8a3b1f2a01dc0d089d903be37a401f8f950c460d540e381f503ee00b401880cd189e0d5c660865924da364c5e241c79aba04ec39b8d368343285403b8a3b1f2a071c6f481a10a5207d413681df13b109b650a8d5d092e03ba0d0c0771a62125c55081df0342348a0e3c1c714763e544ec81df142a01dc1368de11a4509b601f8a1500ee3e5451d89d903be0d5413689911bee028451c426d822e13e48ba8611010221dc22e840315fd071e0ca8088836748b481c8462824f0d7c6aa40f7808e28e2025c20f17660942021c251009623c201fc0430b5600fc51c854312723e544ec88431e6a190407b8f330f521e648f140f7860a049c059c517004900fe2d88043016619047ca803f125e24d40d980d6807f16c42d580430166197430386411f2a035c0e380ef021203dc0e7803f01ea27549528afa807f07d4294803e838f19047ca852f0342071c28385b101ae19842d580430c823cd47ca830b01ea09b4277884b130e43943cf430b93be286c0ef83a508fa3aec5f98ec084db141c182824f024e00943868ac51435071e2d885ab0086190479a8f951446279c52f83a503be156c136899e836704941d284850fd6394c4398e12807f07d46e981f7003a02e479c803e834333040fb41278fce06cc0c1826b068d042631186fa81ef16c46f440438c8206843208109024e3e544f080f7145a25041dd865d0c16204c7ca8de90086035a0d0c5b11439049e12981091e6a190453280f7145a1974303860b0e524b0427e8a1d14b245d423e861f133217442778b808213190451d40f78c8228ec7ca86410cba182c0598f3514ca278422480d7022e049475b847b1bb213fc283850f18fe03bc72b8a46816703dc0598641097503de32e810901ed02ce32e81090c162fa408980b31f2a167400181df126d044e08780d68167042432e860b17d202ca07bc60b17d102ce7ca806b8342035a02bc057060a066c620806b097e02cc6e68e4081670c140cd806b00ae128c18283031f962d6202bc681060a066c03584a30ada02cc182819b188201ac02684bf0a12128c18183050c4e015c1858b5880af19ec31f8f3700ae044c0169211190e1722059c06b009a175c182819b09463d7c5ac409586da0ec2035c3050336028402685d50b65) (q (ReplayFast.packedGroup 6 0x49c2d580a1036202140ed87e702aa330425b8f450a1a2d4447181ae824f02847a7406f8b560b44147812702b2167c13382650b5a08a418286250fce20940c1834721ae0bbc03783a90852076c40a82b501be2832147c1590b3e418c2d585ad024e24d44ea828f0fce000c18481df14c60d04599428f8b560b42133c265084a38ca0acc5ad0b3e407411481270c4a0c1412680610b3e1a0c2028bef1342099c0af873b0b56422c113815904d60bf41a342678c4a0c141268061024e08a42cf8683080a2fbc4d0873b0aee16ac113826b068e0a3c17e8acd240908a618289be835f045c13341278c4a06bc17886250bae1794334908b0b56178c093832b06461a3c1148fde858300944cc85cf0582009433181c910f50b0605084ef00b50a260078326820b0a2400c40a981ba10641ae40198b560de41b986690c8e18941b780190aee186c7d88ca3088e167c2f29051165a0df41c04019814217941b985ad16a2167c1b780190676191c80e86690c4a041486783290a4a02a42ba861b1016133c16083572479041605085e506e616b45a8859f0032407417980a9815204146aa893485e70df431282f3060e0d6a179c0a10bca0dcc2d68b510b3e006432385d706fa03cc33486251b5e0e0c6258b1b1aaa0c244ce892105e6247a1c1c6690c4a0e061838f86803316b400c83810b5a037c19d85d7106602ec552833b106602ec1c085ad01be175c2bd8fb1085d0e062d6922c86df191c1c085790c4a18641b780511f620cec85288330176175c217426784ce24d21c0c617214a0e0219dc33b030a465a1c0cc390af50df605086470bae4c3c8cc8331106600047aa437981420dcc2d684a886e70e6405083731ec616b42d584b086e7175c2f192291ee10dbe334891086db0dac3ec861d0f4a0c5458a436b86d61954328862d0c5e2fdc0e485d516e50dae32885dd1f5102360469154801702340054367811a10c21b1c08d17390d7e046876286bb02348344015811a0052175c08d1f8109460469006840f02347e141a9885606a20cac38d0ac60644511802517ee38e43ec4133814216ca069c0d31605049e144822680ab04cc0938685026e158c2ee8a051326073c5c5829f12761ecc1388705040e01546ce41339b9a00c409981950a760baa099c5dd024e158c0e780310a4a37841928c0f21d624ea093c32704a200c4182908b0bae178c2f28dcd1066142432d8fdf02664b3c09342519b9a1a142b181370776178c12843358cb62052128c3270cd22c1428485d703ce2ee41288317238610ba193c5e30fe2175c06390b91b9a48e4067404381be010a114d34b23a608a2192c65b00610c2e018900485f7196c6c0426d85920ca413642e5894600c209bca4d026e0b940c882f58b62292a175c5e3180242ca172ca170b5e292a09bc137142d0a2607e808a826f0a242d682e5148a019c32383290bca1774175830501163dd409b42eb83e2264a172c0a1032202842ee85d704df0dac137811685bb022c0e7428985ba0a245228c430bba291c3168e870fb2175c01285cd05c70de437042dd8c9a175c10c8028851316b450b427984f221a2136c63f0d260a245658eb88467171c205422f845e08cc11a8ca8845f31841178c62843b36dc2ac82331ce905b6256821c82d704cc3b040f182be03c42fe8e5081eb2a9c07a8976829f4a2c30a85ca826b3f240af801b0269031e05190e08163003c09140939972086c18487590d5902461aa819a811f13bc2858534811b024c058808d0fb23a1c136408d811a023c37380930162209c04880a110a617442eb8865062a00040b64091816232c4006408d811e053c046834903360c0c049866b1f49023e3968093011a023c048882b1e4e175c4324093812602c401280c71969024e16e808f012205ac452808d01622fdc3ec872d1e4e21d43c988a101260284000889d19de226216ec0b105ba031e3e087db018d0b76058816b05ba215c17185f10bee19443ec872d0f26167c046808f012602444518d7710e2000444b84cd11210b8e04980910b8105ae42985dd10ae05ac3ec87bf016202341a480290c8e02840e482dd0222227216ec093012244f2136c5d510ad023604680b117ee2194058808d0bba3a1c42b408d905e1f6416e826d029e0e9c4298711011a024441385d11c1e08f20a7c83b0dce053a136c7d90f7e09b44298cb5004a175c55480b1060a209c2e8886502da0c5216ec2dd05c61f62136c79304d90b8e180866f0f2600045dc826c81fb0284196828706023d3c2cf80fd07510b763ec82dd01421f6407286e7196109b6047809304d90b76396808f012220a4750882a84db20ec655884684770544012416b8162031e0e48654816302c441780c7104e206c047808d012209c4136823b0cea05ac3768747164909b638987451649031e063808f0126023442388410876132a0b6c4eb108d031e063886502da218c058800f105620bc129830319624af4376883b0e8e32f4136427390fe13448cc416d82da09cc00780ee84e7031c432416d811e024465886e50e560b8c184816c84db32c437787a7216613fc7c8884082db031c431886519621bbc3d390b309fe21047cc848101ad031e06380b102ae066a063c025018e02c40b6808f012220ac793882e82db1cc439987bb0dda32d46588853014203ba063c30310c6) (ReplayFast.packedGroup 6 0x28541a480a70126143c0cd8157142d024e1a48633014e06444ea809313d6072c92c8f88812701d43118cd3050e13ec04980ee832301d42d58d5b1436029c09a8b9f13d5053e03a85ab1bd606441a480a7024e1a041818241142a27ac0e58d91142e0fec0a7419180ea19ac98b83490335029e03a85ab024e2e6450d8935014e26320b6cfd306b905662d58074824f049c094ca2300ea16ac0c841278252049c2728075131a27540ac917516960c820acc68500ea352427882e91425055633a903316c633143fe81fb0f722c5a094c155024e04a44f5415580ea16ac3398a1b142a24d409ac54306260a0431981df0d4e0a7439187270dbe1ed423585868253139403a862319a600044e0412789ca01d42d58a1b126a049c8d381ed13fd049e093893500ea16ac50d81290692072c16d412993aa01d44ff8d4909e22bb45094127926a01d409385ab1435049e27280751c1613a43d487210d4e27fc8d389ea80eb288403a8135014201d66a48a2100ea049c30e8b9906d61f643d281291319049e09380851435049e03a8a210c3a2e642b1819106d61f5c3ed8f151a921f2c2e68b2b166a43c450a407580ea286c5108127032a05646a481351441049e5108075024e06444e2815509d613bc09b8157165d055603a81911442286c1b5815515ee1f8c3a487e10f46065450a862f11062cbc5b5834d1f32453429b817d0a0a023612c808c82ab288403a8a1b032a05540d1816d0d9d068e2728f8b0c4e1e120b6ca2100ea286c0ca815981de288450a850711c105565108075024e263209ac1951435049e50d819503e101d651081270142175c115836b0fae3c543ec87930eea154c5118d49026a01d40568d05036a0ddc509844f101210d47888a16826b028407785d714460dac3eb8f15000244ec50b4075814203bc2eb8a23202227ac1f483fb00ea285a093ca21024e0dac3f187490bae2634511806113fe443c5d7831f13d5049e51085d713aa18c4050859f126a19440778a23143a361c3528a17000227aa082c65b0b22453a05ec5d7004a02f4082836b0fb23e2c16941058bae0414088c0f9010a0062082c5d7017a02cc08880ef09160412088c00d0bae02f40598a29140207240884105801a03e40728111141103ee1468da0818f123c56040bd801e187405e836b0fb2028406385d71512272417f87a4818f02841b587d9017a003c2eb8f1b235a4aaa05ed0b9017a17942f185d7122a003c06380ce8167175c07d86e3016503ee31f86470c8a03e453182cd00de03ea07cc00d005102ce0598647017b003405e40f18a86152c5c740b39f1618fc43c80f10166021452e40b38c7e2514323864514c601bc4f28de100060b3418285d7016503c631f899d0c8e1914531806f128a28fc31480f10f5a1ee47058a5d0bae16b401288d7144103c631f899d0bae3f5401240b19b6e08741f58dba801b02c4030800c80d300941608bdf130d00362eb81c9001a049c56480b101e203e400c8a890bba1f54327887b00d21f6207ccd0509fa03b41cc8dec81e3175c0588ca301e241ec00b40f1824e02c40788625001a04142bb80f8820b041405841278bae02c40788625001a0c041918d1f0542250a07ec66505b103e665186691a6a0e3c85e40f1816202842eb85e50c1a03e44a18cdd044600b496880f081f318a40e4864f0fb202c41b98f8b0c8e19140068ac900d22a0a058c5d7024e03f4006868501620eec09b86650c3a03e41b5808b0fb203bc2738f1b0f4903e600681270bba03f434280b1077604dc0338ab70392193c07787d90f2603e44fa41278bba09bc05840fd81fa0c8c180800d0bae250c093813502be00b47c0412781fa175c0bf894281fb0034338890325a2178c79f89c31bd6494a07cd255147102c62ee81e0801b193400680b10a4203e484b85d70d1a177441985b309ea10f4313866908be23ec7ae40f981fa19fc05884f7001a000429085d701f22de4570800f06921a3441981a90bba03cc0688c0b03923fdc3268669022e12b40938b471be237646fc8e091c32068c709825d02f2105c1b3815504a103f6058800d000214842eb80f903923fdc007864d1ca2045c2568127182903e6182824f106617947ef8ccd25c502c62eb8001016213dc7a984df0c0617f415c84dd0d260cac8698fde816313dc07c8001219e019c0068aef001e137478d80b081f31774867800100ce0034007814909ee3c6c0e48ab70c9e1f643df872d15de02c42ca84db155e2e1457583e918b2273c2dd40b1887a3e2c4a840698faa187401282c10b9e152c4c38989132201a44c7400d81f2003c32684ad01f203f40078f8b0c4a193433484f71ea63e1c05890d715be305c093800d02aa263c14b899082ab3fec01241279f164c9c48d8af281fb03f41ce86690c4a3e1c27b8f53024e182c87683530d26135469541278c9a189407c86691f0e13dc05880fd001e0e54259839d21ae045c7a9835721da33040938daf264e05b2093c221044a00b463d40fd8c4a03e432680b10cd23e1c007857b0c1203f41a98693024e04143a94127824e041483b41278af615442ab81170c9a32cc0fa8dd500d605b207ec00f095903e627a80f906e502160508061033501be4f281df1289018603780fd045201847ef80a322b2430c50640618c4a0c14030868300de422c2d68dc505e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c312867f0c0600ec93e853b07ce0ddc2018397049a42240118109124e366c494403b8d7a002a01cc00b08561b0c1f4800b085600dc03c86250c0a19fc3118627017a175c34883ff05f20c5c8ac8023049226044c187c9188d00de0058097031600dc26c8cd50bae45dc419403795c600e433e805d00f2008c1bb80390412018c2d3800b0c4e10ac01b803d017a0c6201bc063010e01e401180450776002c27f8037197e3254638825700764484115805e806f175c2da800b031600e458882650856021c97a850900f2008c03183bb0016030c01b836100f900de01b803b17c501f620d807d0d521d2c19f84b507e1030e03c802300c60eec6618c9918e62fc412b803b046a4482043c0390016062c04b804500c60eec5e38bcb08360d8404385b504ee034498e8bce810f01e410480630b4e002c33e862715c60ddc2158319017a00f4011805da10e103201ec6250c46260c4cd89808073002c0c580630c02169c33e86250c0a19fc30185cb01860bdc01c805d001613fc33f8bad0492017a01cc03d0cfe018c30085a70016172c061818b09fe021c124803900be318a01cc00b031619fc30282f7007203dc06c4039807200ec08d8bf881ef19fc124806307762cc442f810881b301e4011806307763244640825918ba00ec1169120810f19fc30282f70cfa1894301805d9bd64a2c694403d80ba19fc3028063008a180403c85a70016172c06182f703160eec01e92f5010e036464a8c9d1922105c12c836302f2314c61040d980c60eec00584ff0c4a07fc12b8b310b0208ac35881cf0e3a09ec1a4805f22c5021e03180450c0201e42d3800b0b96030c1dd8cc7197e32ec6548c85082e096c1b1817918a6309a01ec039007a046c6044079808a018c1dd800b09fe19fc2d381ad1bc2418c124805f175a31dc6318c71206e3184634805d082e095415682a9183a31ac0bc836280bf1894311862700bd0116031800b09fe189433f86230c4e01142d38079035a418c5d6824900bf1f2405e805e80f301e400584270cfa0614043826b0a121042043c00b030a018c2d385fd0c0a021c16382c52641021e022867f0c460d6498f407987aa018a02fcb390ed1011603183d507b2169c97a8079077618943118627032a48fc93f8317008a008c03e86b30ee2021c71f92f500c60eec022802300fa1acc3b880870a5e036402f825f19d9017e03183bb25ea008c03e86b30ee21aa47f986250c4603dc93c8c9d18ee30dc12b8b31269e0a0c09e805f04564b543e440d9986604f406b408780c60eec68392791a0501e6005818f058a0652031c079023a010c03183c7079e33d203cc11d0086018c04392e480c704740218bcf07860f245e380871785017e06c80788017018c97a805d00be053c33e86250bfa188c301800b1996336429f8d071a1e30ec82382d1055a10646298ce50d26328426e817d04b20b7c55c81ff0251002e03192f500ba049c1dd805f0c46189c256852f02b230ac6138c37187e0b5420c8355086630b43b582590015056631385a70776189439b90031f9a0a4c0168deb1596008c06b82ed17f2300c1418bfc80c7049c1dd805f029e188c3138bb7179e2f645d28bd302b210641ec8bc700c612b46298bbb0a5e2ea4823843302ee2efc3b5825906bd049e0a7811d8c46189c2c881270086188c31384af25f103de6638bb703f2330a02fc14f01ee06b402f92d90c4a28e408e8627017a05ec3e78a4082f717f43028309058e019a02fc62501ee0c5c0ca81cf045606b402f8d0b17b2333c67e8ca504ae0f1420b81ff0e3d017e02f817b08da06420cac42917b5064667a8cbf178e32540ac841904ae07fc17540f7829e189433f86230c4e03dc0c880230b26418c91f8249032a1f2405e876919e611b465f8201178d065663e846d18e106463118945023a06440ca8627017a287c32787df0f6a068c4b5896f0a8633cc23685828347189c05e811d0322287c32787d90eea430406b41958c4a24fa0c8c6250baa17742d38593008624fc3118627032225b44c184f1154506462fe86050c4e019c16383090f9e25bc167898481ef1894311862701ee17542ee85a70b26010c011897312ee259c4ba897906fe4ad207bc9390c4618942d9805f029e19fc0119063247e092426983df01ee2eb463b8c7d18c631846388c6f25ea05ec20c8b1d204e29fa07bc62501ed056697a80dd176d053e33e84730a7e3dfa094c1f105d5008e0948023175a07fc62e40238402008a094cbb718c607f46424109845e2fac5f1822d17cd01160848bc3008a2eb2093c4af17a5042601e803b18dd029e1078c75082101d618683688087010c50e85a500e9024e425879d1e2a43c2021c0751732049c053822b025218cc0498349060a010c2a58d8b142e056450d8d5b0b9a0a948c187e914fa3b3425e89350d3605f428b81aa8127024c021c0430049024e08489350f6e024c5ef89d4821301d42d58a1b0c3e010c0938b991d6a1e92049c1290c66010c053812700ea16ac50d8d5b0a8600942e68ad301263b34104820a8127072c76640438252010c0498a1700ea362c053409380ea029c3358043021212d4049825300e9024e03a85ab0086029c335917509fa07dc06b40438086053c4ff4043926a024c33580a70afa27fc03a85ab006245d4182873b0086418c1a54093926a) (ReplayFast.packedGroup 6 0x69c6eb8f37000a110441a40a78f2610241f484c51471026e53b85d70135013e02785dd1ece12841c98001167a0a62027c04f072608c2027c7ff004e0e4c70885ad0016013c33681071a7e029c3468f5c814f002c336864b1eb901ce1b587d71e2a03bc08a913b1481009e1c984fd014e1ffc107802711a212840528409010a01cc0e9819b00160e9c86b91590e7501ce05387ff041e0e4c27e802711a21284052802d22ce1844142405580163c92013c027072613f42048a770baa456a013c00b014e1ffc05180a509fa0e4c20784090cda3d9c708843d10b20e2c1f984a1123a00cc0138dbd05aa01cc6b18054814f0e4c2d680a71c221ffc7b781430cda041c0618fbd1371030e005804f0c8e17747ae40a7814e3ac48f840a7801613f41c980c308c211043ff80c5081e10241fc80a70cd6031c2c98c8306a23f3409740c7801613f41c980c308c21ffc062866b1e4a43b400e8acb06ae0632062c0c31c42066a061d0210ffd02be0058d7a814f186439c804f0189015621e8f9700aa34fc959815c813703a48f8406989ee005200bc0950b3e025404d8085002e02f402180a1018e187455f864f0fb21f7c3da80ef004a029c2288068814f114448c409b812a021404a859f013602b47d883b5002e02f40e080430142031c3ea864f0fbe1c0c2ce805b014e251c53289e703be046410240a7812a005c04d8f6f002a010c05080c70b3e1f546c3864e8137025400b80430142031c2cf87d50c9e0ddc04d80950b3e3ecc2bc859d0c9a005c0508f8b0086031c1fd8d2b1cf6037c0d08d5117aa359c48c823710f5026e00a87d90fae1dd478a80bd101228a489d8a32802f025400b859f0136154c6828fb1076a15e432680a109fa269402182d1096222ca00bc0950136029c27e80171ffa3b0a053c09501360dcc392409b810a0256033805d80ba021e01c89de80fb1f64038c0150c3a03f2031c00b21ad0176021800b00ce277c02e800d14be13ec86b90af13e901760068a5f17ee03bc24a87e10f4642bc4fa80011e86005202ac0710312137201dc815008500d61bf8042802b035c01d8035002a04dc342804300aa0dac3ec87e30dce1d2488789f1036e2e9c5448a2702d205bc2498149010d00d600a82f5008500560318a4b03d6126c32787d9012a291400a803513262e2c13090e4806b00540318a4b093601f401a8a05012a291402a81eb0c9e1f8c3a487d909f2239402b89f12106443c2e68d251499015e0058cd2802b002c04d807d00c6292c24d805d012a291402a810d021607ac32787d90f5613e433a816706f600545c58cd300c6292c24d807d006a281402e8095148a01540f5864f0fc61d24085810d013619d40b387d90f560dec00a8b8b077627c48878a4d00ae38b200ac1eb006a281483f864f0fc61d241a682590fb21c443d58845067a3c8474f8f23148e15242f38015149a1c2c407821313e208f45cf89928137018c525849b012a291402a81eb0c9e1f643d581c1067a0eec2ea8132812b028402a405d80c6292c0f5849b0c9e1f8436c805d028d021e01a8a0503d6193c3f18749069a0c2483f887d10a208e44ed9101132501f60318035174e28145258a89144e07ac24d80bd0fde193c52687d90fc2203c42886e70db205a40a0817301d604ac0a940799bd234c2031c055146a01e42518a2721821df436d805d00c501e651a893b00ee01e4513806324e6430203cc07900aa3a2c49d8077146a121401a83bb09f206cc620809505f60e942d28a4680f328d4242805513b6049403c84a31bca391432c830a80f3289c5d391892181018e5138ba70922051a02ac035033500ee502803580aa00ec01a8a4b06d61f643d580ef00c6009405085d5053d018e01a8a4b001a293402a8993007603bc31580a1148a468c49d405f8016471a02ac00b00aa0c1401a8a4b06d61f640308a4509f638e477e405581de00ee297803514960034675816101ad00de1648e490b2609b201ac03b006a00dc02180ef0062035c16485a5127609b403b919b0a46303c6ba403b806a386c021803109460b242d2826d127602bc08b807703c6349c99e83e31c3d00d602a8a4b00ce2914030899313b6017c51380a101de003452686610c6216b48a985cf004a122c32787df0f6a1c0c3ec877500863d6c49d85d5148e167435281df13e20c0401a8063015a07040e68203040a014411c803b1b65018e1bb85f5089d017e0068a4d1c9a167c4f88a470d4a24ea02ac03108e600dc02180550946276c06b8a27146a2e9c86081250efa24ec36d8b6480ab28d402f8a4d00aa16ac522405f806e010c018847304a6276c06b884b024a1e8436b814500bb01dc49d4037877600dc09b4045854e245a01ec1c3245500ee5fb87df0f6a18ac1e08588806f00c425284a7144e03bc76d8a348053193401485d7043100a6342803900ce00dc01440398526019c01c8a08806b157c016821f051a03ec01a919080730a4c01485d70526019c52f830f068100de2eb8aba8017002c071867d014d008e1e48042801719f4301803700461384005842b030a1b0c2f285090819008e005842b00c600dc03c80450776188c313809b0072008c2f286910a42003c06780d10a12048c2568d0717a632846658cf919ca2fd462b81ff04ae105c0ba8e46804700dc031804500f2169c133803907d2)) (q (ReplayFast.packedGroup 6 0x1f8404a8f8b02221874012809f037a263c07785ad008614cc4c8409f804a3f9c41c899e812f066c04ac0a10089005e0028016811b0114002843d025a4b02022c09f008a04440068095011a005452f8e4b1a7d02560228111012a0054046c4eb1366023204ac09500022b8204ac1c9008a04440068b91012a3c6c34a805a812b0444069808d013e10f482e8097012a0dac3ef87b50086003451c8025169a296400082750e7203aa069c005013f01140888f1b06d61f640068b91255628aa022c045022202360068a5e808b0464022808d009a19347358b38811b011418281110b4e0302022c11f02322fdc3eb8f150c560444006810b002a3f1404f80d30776169c90a8b3906822d9c025817d009e268c022895f111e0232069c0f9016a050439d8a0d009e43640528b770089027e08c810b002a047c5fb87d71e2a1f643c98111001a051404f8fe1029a280c06984c6828b00345b38ad88283193418b804f0b66177c7848340823f017c08cc0ef0232052400a866d023e0c1427b8026823f2fdc3f187490fc21e8c006811f1dca2b6208fc4ef1e2d04665fb87d71e2a050204dc5e3001e026c85c81e71c9e0c1a088c111017a19340028e7c81f304640a28153023e006407c41538bae047a0a7c0150293140c59c4145810a04620a1c48b19c21f843d18f428283000409bd13b0029047e4a3811f1c4624e208fc0ef01420466006893e81cb16b400b407190d213d40bf827880cf384400a404786060a1c000821b23223402014c5b7009d0036006819b001a0464335806706d600a42b1864d09f6175402381570bae013c02b801500e219d47d480e5014609142ae93210b66176c2ec8277077600140b8856d07be0f9420480d705aa045c1f48e89023e483425b8d3b030e071c20c808c81cb19342b180290232175c072815703d1047e3eb8f150fb21e4c34384c51481039627d866b009e055c2ea82471e6e17642d986c31d29003603381190cd600a404380e504220dac3eb8f15038a005489d80e5001a0dac3ec8793013104661b587df00520094238836b0fb2009401483051fe102664fe92551481011e1b587d71e2a00a404b80991a2e175c85c8867105a20c43638d8c8053050408f802900ce00342b180470ba207c411d802509f642e416b8e91062a0464806812f89d6005208cc11915321f0a023c11f004a17540a08137131e403400a8005008604bc1b587d70efe26641a28046826f04bc0a0866106d61f6495585670d462642097c12f0ac60dac3ec87ab131e050c1bb85d51ede266400a8fad1e1604da0a1c36b0fb21eac2b785430baa2662097c14106d6403400a812f13210506014800d133e00a408f836b0fb217443d5800d0ac61da40128fad0baa299208fc02906d61f643d5800d0ac6047c3b4862b06d61f642e6866305c50496308812481fb136c00a407d9a7e0052014c36b0fc61d2403e852f03e200a418380fd028213f404d898b221e267a0a0c0fd00520c1c689836b00fa14bc0f8802909de1f843d189b71e2e26c207ec07d0a5e07c4014898900fa14bc0f880bd133e01f429781f106d61f8c3a4910f131501f6014856301de0c1c27d807d00aa3c6a03ec029060e0dac3ec861d021603f2038c07d06d500a62b1802900e104de3ba8f0d1a6501c60008071002904be3eb8f1516cd01c6038836b0fae3c544cf8b67132101c6000836b0fb2174403840fd81fa005208cca8906d90416253803081ff11dc02140fb80020052071c4971e85021e27d808681bb3bb477384c11cc1030e2d581370cb6030c253804309460a2406e80e30b4a2fca071c1cf022e03fc032914e81bb25fc07d40c3826e030c253804309460a2406e83e10b561cf42cb86e305961644082806501fd037609b84a70086196c2c88de91029030e09b865b0186245491c81370946003c31f86690b160a5408c87f501ba15d407140dd8186185c48a81370946129c31f82c30e321fd46d180e2818704dc253863f0b22466448a923909460a240078669025e030c0a0865b0526010c1f081d51a822cec07f81190586000c7f580d70a82061c0e3841901ba095c0b68d468233164c08c41418cd218fc09b84a70946030c34985910086003c19a814101c60a8c00880830036111a071c137094e010c31f86930b220cd406f82892332128c3348e1f20b2038c058932681c72b5c56880e2828304dc25380430b223ca419a40c38086457c0618c6d15864a0c19a41378512003c1b8413385da229a097c63f0cd22e6c48a81068257003c00a400b80163942094c00b0521049e0058d2e824b002c0c6411d8016395208dc00b037104660058c4a822b002c55e410d80160c6a085c00b1ba1042600582a0820f002c40540fb801648d207bc00b16b903d600582ba81d7002c2c740e38016075a06cc00b24bd0346005926c818f002c51e40c380164842053c00b1239021e0058f50809f002c78e404180163d2a013c00b0d050046005861a800b16c42d68027000a004400680868023009c572800500ce2d6c02788d9121e00541c984fd0082193c05387d8800b035c013839303a22b94002804f002a47c41f480c30bba0aac53182d11bc2004407a81a503b9030e06181a5147d031607789fb24aa28fa043c067010d030e4f98ab316d20a6c5c6409b801648ca002c04f0726026c7eb84a11c42) (q (ReplayFast.packedGroup 6 0x4bc046812d00a213fc34387fb0f5627a400c914480a310f45248d3f19fe0fa463380250f224d0a01fc0a1023100ce27580fa805713c404b401994ea0092005c2fb1ad90006000800f0335000600c800b0bae00ac4a18323060219a40008bb90166042468f40198056177400c8033005600642d8811f001a175c01280510c8e177433480270f36082402a8307066646647b68331000200fa02ac5d70b6200940158019001a047c3cd80510cd2009c180811c80a3175c015801909ca01442d88041804a010400640518056177400c80338b66003c136819a8057175c01586470c7e012c005402b810a016400583030cd22ee432f80010056015c2ee8033049207a49718209080e02942028055100a09fc80e85b100a1016602d800f0116066a02ac0551b7220ca02ac693066e20ca028c025002a1994096800d01e20adc08890cb216900fe0af8acd020600fa020c11f231900ae0428303049d002e020800b005618fc0078b1b1b9a329c200404180560104005866900a20d4c15740518c7e003c58d4041805616c4018800f095500fe7bc8010801713dc015863f0bc642842f2800b01b602dc284802b0c7e13dc850800b01b602dc018865b0082177457085ab0cd2014402185d7001e104437e803f01ee37a40b1403f887a12aa005c03f060e002a020c5b1005500fe01585b1005613dc33491750c7e00fc2eb85e30b56003c85085e500aa033c20080a3081a104412583d71bd60104585405589ee19a48ba8ecb059612ac79a405182520ed201fc5d7005618fc08a843d01e640fc00e84430b5613dc00582450b620e7c208402b8bba37842ee803f005200aa01fc5d70bba04b401280f90a96026404f8073023a18ec14085cf007e21e404b85bd0f821ef421b80ac807f177400283730b6500ae09682cd00de000a007c0c3015a003c2eb803f0056030c050800d004a151471c87b70bba04b431c8583074a010c1ef8c49023e38c2015c5d7018619a402787f1005601340598692807f46bc3f88e5c80670c0c042824f000237ac18b803f01d200cc05289228097017c024c029033500ae042800d009200ac0c180291ce600a40c18049178200ac2eb8339004a067487a869101c2012c1258e83041226d4208404b83823334623824d25720fa424481e6809300ac0c1802906060674070824d1a5a08240128085001a15142e6916d15a645f47c5402b8052060c02f8bb50bae01fc04d4029805200ac043804b0056021c33583050216005c04084251926034c08b820f0f9900ae00b802900860c1406b84b316a202d406981171a6201dc02e4017874e00a4015804900e2022c29180e5060a2ee4182806114f6005c7834049805200ac18284f91f4a015402c804904c500ae182802b00a23e9202cc081084a29dc62740518052089c025cfef0093037c1aa85b680570e9c00a8029060a0184113826b1b6a16cc2ee85df09fa018c013906100563fbc80a80df00d900a602c8029004a012402882170baa0c147ba804b000a045c069836500b90166014802500a2090c0a0805904650506028824300c207ba028c029004a0c1402a908b00c209341248051080a37ac2f54049805200940308fdf0146050c119402980c2003418280291fbe050497140298092032c212814506aa0c147a7804b0051051604080870331050e1cb81ee809300142d385b52116050c1328319009202cc543414380c2169c182908b0b6a3f3c3f3873b049a014418b8547189e021c168819905ba26820a0c209041901c603180611f8e21a410a80711e9e05fc4d44137814200360068a5c818b003406240f1801a03c2037c00d00dd04b60068a62823f00343e4411d801a486a08cc00d16f5044600687e481f3003457840e5801a0b7a069c00d170502f6006905a815b003451f40a9801a283a04fc00d13f5026600689e4812f00345184095801a2dd2047c00d171902360068a6a80e700344ce405d801a251202dc6470666465c19885dd050e19a418190ff010a015c26b8273023a057a022c43d002900e633782870021005e06f816a801b0174022805b002e00e40068a5f10aa0dac3f18749147201cc00a85ef038a27d48878a0880e70dac3ec8793001a13ac28787f7098e0c240a6886080bb021402d40398bae011200bc05b00e6011407c800d002e02f401c80e514b221544ef8a5f0bde1a944fa403980b601143358015007202840778073008a19ac02d80150072167400b80bd01f219340a789e714ca077c0018061059900e6006805d13be001401c80bd1456021c52f814301dd016e02d800d1472023400280bd1456297c278910d08f21984785887a811b016c03981e080b7011403985530bae028402d8c1f0fb21dd404680ad0b5a34140da837700863e2c04780951c46289204ace59089e005421a89ba811f28cc7b58a40811b01142eb80730142307c3f087a30fae3c5402d85b501ca16b40218095133e208c047898b065a0232047c62b0cc2365424a808f09de00347cc85d3199241fc29b831101510256050805b01ca011403985d7183e1f8c3a487d71e2a03e404a800102a2005489d8b251421025602285d700e6028460f87d71e2a1f643c9805b20220fec00a8099011b011480883fb026d01ce2ea8045812e011404a808c808b005404b8095008a04440394097812e0114030836b0fb2) (ReplayFast.packedGroup 6 0x275c0098a01144a00ac30f8937003228b42748135131e017c4f6402b80620012005c937000a011451485ab005628ac00280c31466004c500800b144a198431a850f0156263c02d92fd13d900ae0098005008a28a42d880c3144a2804015804b17562e4c31a92fc809700140618a330026280406b89ed010201dc024c1470e86443a015c0050b5628ac0228a290056001400985a501860302015c0050b620a1c33785ab0c861754086805f25da073c0158047830a00140098c41097e030c037806d1c8100ae002802b0cb63a12022c0130a5e066a005c005144a035c49b84e50b62020403b8b4b0b4a28b471e807f0015010e0538ed68083011c6f58b9e806f01ec6fe80991c01007e9168089010637f470080bb003e010c1d98dfe806718cc31a8a3a806316ac5154013800a005c0098031022e12ac03184fb16960c942d28e011c7a00be69380a31bfd004e0028031094a004c16482e501223d3c1ab8375055d004e0028031005e115c25282e500323ecc00980df006e224c20180b7234e000415f8c5501d200ca01bc005006200bc22b830500822f12009c03700250106002802f0062129491685b6806f001401783050b56014c42e4013802600140178031094a48b42d28fb31d1216ac0e780010b6e116c22a82e50692195c06887370d7a000c07880d521d6035c079911301d6071c97787691afe142c68d8257046a081a009c00500621294017922d0b4a01ec00985ab039e056c06d4013800a16940178031006e190c252922d0b6e115c22d845505ca16ac660811b008203640094041800a1af40e786430b6e004406387351f9a010403e402f800a00c42528de9000a011403385a50062196c25282e500020c7401d8aad076e0ed4065802f25320372022c005006212942d281e5076a196c01d404181e6444c3b4850325dd00fe7d98edd01323b82015ce931d32029c74b40198b4a001200bc5b1000900362d58005801a028402480050152005c006802b0732039c0308059000a0cbc0574017802e0034015800500e20cba00bc0cf013e02b41868f00801b003430f8005007e02a2003c5e9000d0016002802b002e167c2ea80190081001e27e804500da001c014c06d00650016014800505ce012a002c005014200ac2d68ff8809700ac00280ed0056001405085790b5a12c49564033808a0252002c5b3000a00ae08b80d3009600cc0158001095a048c60c83570d7a009c70e808f00d100ce050804b005200ac0e7811f00c6045c5fd8357009d00ae00c804b005202b4000808d006621e401581cf014202f407740338002023401980ef012e00ac02a80ac8067000405080330096018c08b8dde809700040258f8b10f200ac070404b812e012c01580c5003202b421b8f4901fe028400685a70191012e05488790056012c02e80ef00020234039866101650176025801906ee21e401580a1001a01cc02e80c51e6e19dc04e8715047d03ce6a68e270272377a078c1cf030e056c74040eb8146244c6ff40dd810e037404c8b6e81d3021c5b780a31dea398c2608eee80b7016c02b40e780d201b420440e59c863be409e90391ae1038e0428d6c814b3ba46b880a51de1038604680ef015a02f60918b80810f02f477b406380c60384071808700c602840698065039e03943408b4b064a16947408d4d1c7a028c73f40e5809e038e03180e100c637a406980310cb616da070c10501a5018e00282e50142018c2d940db9cfe35340518e8080c7175417280250142003401484f900e6036c031809e81b733443e087ad2596017205ecefb0982399204ac06101f900ce019811e811f02f40478501012901c602e8001006601cc04680a901b6003405085ad01de2c943a387a3015a141c0388f9881b70004019807301b6382c2ea812c81b7187c046866100561ebc00c87d0818b1984332812b011900fe062804b00e6006400080a1011a003433090e5007d03160628661019f000404640c9956a04b2062c04b00e603bc01580b3a5f600fe3a0803e80870ef402140a78786010a052c3c10085028e1e2804281370f1c02140998796010a03bc0770085022e2488042810b0f3c0214081890a010a03fc3a5008501c623e804280df12d4296401589ba0052036c3fb0029018627a801480b713cc00a40598cda005202ac4ed037501461458126809b003c90a404b800200ce02580290152023404f808522da1984015801900e900ae019802900e6000404685d1001a0284077802b0cea16b4158853500020234019802900e61744006859f025a18cc05080ef00564442019c001011a02a401980730ba2003405085ad01de00ac1588f990f461d1c01fcb2500b900ce000808d007e01340ab805f00650136054804b01de0004046809f0be602b201fc0250b9e17340398085001900ce00a8033005201cc2e8800d014203bc06285ad00861e4c3cf80e301ad00ce33a809f01520c346c880ac8057141c0564019823204dc27580150232042c2b1802b000a00cc570843d14d20ec401f804309ca00641688b4b125a205437e914f009a217c0b38dbe803313ac00a81190216158c0158033007e00640268306803313940158005169610f43368019014e039c08c803315c229a41d88043010e064c08f80c90736166c075403f8baa006608c800f006600ac096811909ca19d40b2803f001a)))) (q (q (ReplayFast.packedGroup 5 0x17400c801b0b6e0edc1da8807005e03d4009400980060054011805d0032006c2db805b0012007400f82b3021a00ea00fc01d002a008c02e8019003600348758317003d007600a80030046017400c801b001a00145f280388013008c00a8003000a017400c801b0b6e20f40178295005a00dc00e82bd0026002201bc003002a001400c802300ba006c01b803a807300dc875402f80060054011805d0032006c2db805b076e00bc0864037801a4c6428640138006016c01b80390196004c01f402d805a000c02d80c72426014201fc107057900de0928002805f0a1c00180cd002601ba00ec00300b62df414380b700ce46da00dc00300b6022404180b9016e007400d81f302622df402a82bc80071cdc001401f876a00ea001c015003200bc011805d001e000c77f83b700d200fc6b440038046011400f806b097600bc02e8003006e06fc76f807504d100de0118045022e003c69d806300e1000e0118045003e01ac25d805d006e000c03ac1df026500de06f8a81029602c41259326803f008c022811700ba007c0118045022e00bc6fd800f00ba01a41db8010805f008c022811700ba003c03a801f1a4e00dc0078023008a01d408b805d003e0046017801080eb2eac035830f00e7044c02c4023802e37a400c80230021015614380548047008c039807b01c63bca011c075004602146b540759dd602646b94073814e028c6b940438c42002a010c02100863552010c95d1dae026c010401380263b8a038c01314e50016656800480df0484002406d80263fb2034c01314e1019e009921c80c7004c8ff40618b52001202ec4a70009016e321800480b3004c500405580260d0a029c0131415013e0098932809b004c504404b8cb60012023c0131315011625180048067004c16540318026280a008c0d7000a005c0088031030e039437b80158026066a008c013000a06040188d7118a6400c09887371c02040409f8ef91ce200143218cd70516004400b8031095614ec29e8015010e2ab405285751b4500c60028cd7006637a402284a70061011600980051bd22c14940819f030616a40904033800a004c2ff80bf1bd23804721813b1df2129c0cd4031800a3be474580311c0221cc721813d0bfe35c2018c13f027635c405f8e428057004c5084029802600a40cd4007800e00a600284a309fa001400991af0b4a1b74023804c800f03bc003809301ad001e00280130b5603bc277868509fa19845018939147202ac30f899100ae27bc8878075061a1d0439f85cd05c23c540128007005200cc762400b944a002c01580311452004c500880113ad00c60008a32805700140618a330016) (ReplayFast.packedGroup 4 0xd404585f9004a281c5c991aa803f065c004401d8c66002400e830d02a9007601484e500ae09f2008c07701ad002600b8009001a0132004c01900a600240148543009e016401a8011008e174403685730f521e642b181cf0c66160c2c283a103b2035c04580031d1a0f8c01040118002003400885d5003a014a008c025002e00ac00c80530052013402c803521a21ea43cc85450c6600442c1401d8052035c026804f00b2000c00b803500ee022c00e80b512f635f40138be5080e3a0a00ec02901ae0164045857d0d0200c408b807f021e38f4709401b805213c449b4013928e43340274005805200149934007800e13c4005401180fe00c2001c04b0005003e0198002800b005400780d70022001411581170086003400b81cf0036002c4a3808b0cc213c4009801d046e08d467b401d8006012c6f1401389e2004a00dc22b001a073c00b80d70022001408b827100ee37740e18a2b011646c45924013869e1d04872893e8023035c02c8005022e000c027801700ee022c025807880130004015400580e6035c00285d515e604cc138822b001a018486f806500ee47949654005897604cc00681ed21bd000e0008023002a017400c801b002600ec0018013002a008c02e8019003600342cb80108007000c00a8005001204ca009c0150046)) (q (ReplayFast.packedGroup 3 0xd448c85d109e23d22001c003002e00a40038005001a035c03b90df022e01e2003c029000a003451580d708f628e2002c0290002006400b80051466299401a8543000e035c04580090ef21ebc2b48675175646aa004c0290002114c5194007802e0042002c029002e006400480d700ee001c002898f145a002c7054005800e005c06b80770032002401a808b001e26642a1801d0ad219d400291aa803b035c3d8877b08a5003e85f800b8e0200f2003c017001e035c03b80190016001c01480d7145a00d404580090ac617e40128041097601244fb400b8052005c00780d700ee002400e801f06120c34005802901ae) (q (ReplayFast.packedGroup 1 0x3400b8003126e24fc4a38035002a24e407f8635000a006c89487731e2a017c0098688800b00a40018937127210dc0008947002e03fc330800d127e) (ReplayFast.packedGroup 0 0x290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32981 : (runProg 6 (evenMask 217) (s32981,get4 s32981 0) p32981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h76 h78 h80 h84 h90 h102 h104 h107 h116 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u118 := (R u120 (R u119 (R u116 Z2905 116) 119) 120)
  have u88 := (R u120 (R u119 (R u116 Z2911 116) 119) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R (R Z5342 u26 26) u90 90),Z982,Z982⟩,⟨(R u102 Z1955 102),Z6124,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2951 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4506,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),Z5435,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,Z6402,Z2249,Z2249⟩,⟨(R u126 Z3209 126),(R (R Z7526 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4870 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1530 126),Z5637,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,(R Z6656 u104 104),Z2402,Z2402⟩,⟨Z3509,(R Z7808 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5181 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1727,Z5831,Z1727,Z1727⟩,⟨Z2633,Z6865,Z2633,Z2633⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4162 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R (R Z5361 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z6182,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7202,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u102 Z286 102),Z4679,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1365 u28 28),(R Z5474 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2279,Z6434,Z2279,Z2279⟩,⟨Z3333,(R Z7584 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z499,(R (R Z5064 u84 84) u107 107),Z499,Z499⟩,⟨Z1582,Z5680,Z1582,Z1582⟩,⟨Z2443,Z6734,Z2443,Z2443⟩,Z3572⟩,⟨⟨(R u80 (R (R Z810 u76 76) u78 78) 80),Z5210,(R u80 (R (R Z810 u76 76) u78 78) 80),(R u80 (R (R Z810 u76 76) u78 78) 80)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z6898,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z6224,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z7250 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,Z5508,Z1390,Z1390⟩,⟨Z2310,(R Z6508 u88 88),Z2310,Z2310⟩,⟨Z3385,Z7627,Z3385,Z3385⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1602,(R Z5757 u107 107),Z1602,Z1602⟩,⟨Z2507,Z6757,Z2507,Z2507⟩,Z3615⟩,⟨⟨Z864,Z5250,Z864,Z864⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R Z2745 u55 55),(R (R Z6996 u28 28) u104 104),(R Z2745 u55 55),(R Z2745 u55 55)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5408 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,Z6354,Z2187,Z2187⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7354 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4822 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1470 u30 30),Z5560,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2346,Z6580,Z2346,Z2346⟩,⟨Z3446,(R (R Z7736 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z649 u78 78),(R Z5115 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5794 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R (R Z6829 u28 28) u88 88),Z2556,Z2556⟩,Z3656⟩,⟨⟨Z932,(R (R Z5322 u26 26) u90 90),Z932,Z932⟩,⟨Z1859,Z6032,Z1859,Z1859⟩,⟨(R u120 (R u119 Z2858 119) 120),(R Z7090 u104 104),(R u120 (R u119 Z2858 119) 120),(R u120 (R u119 Z2858 119) 120)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3978 u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5346 u26 26) u90 90),Z1023,Z1023⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6138,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2955 121),Z7141,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4582,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R Z5445 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R Z6409 u28 28),Z2253,Z2253⟩,⟨(R (R Z3233 u55 55) u64 64),Z7539,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z440,(R Z4876 u76 76),Z440,Z440⟩,⟨Z1553,Z5664,Z1553,Z1553⟩,⟨Z2408,(R Z6675 u104 104),Z2408,Z2408⟩,Z3519⟩,⟨⟨(R u71 Z745 71),(R (R Z5194 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1738 u38 38),Z5845,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6885,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4255 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R (R Z5375 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6192 u88 88),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3018,Z7208,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4753 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,(R Z5480 u107 107),Z1372,Z1372⟩,⟨(R Z2289 u107 107),(R Z6450 u88 88),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3351,(R Z7591 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z515,(R Z5069 u84 84),Z515,Z515⟩,⟨Z1586,Z5686,Z1586,Z1586⟩,⟨Z2451,Z6739,Z2451,Z2451⟩,Z3579⟩,⟨⟨(R u1 Z823 1),Z5215,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5966,Z1787,Z1787⟩,⟨(R u116 Z2700 116),Z6910,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4285 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5393 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2136,(R Z6252 u88 88),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z7258,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,Z5514,Z1427,Z1427⟩,⟨Z2319,(R (R Z6516 u88 88) u104 104),Z2319,Z2319⟩,⟨Z3413,(R Z7648 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z5088 u84 84),Z599,Z599⟩,⟨Z1606,Z5764,Z1606,Z1606⟩,⟨(R u57 Z2516 57),Z6794,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3619⟩,⟨⟨Z897,Z5271,Z897,Z897⟩,⟨Z1829,Z6004,Z1829,Z1829⟩,⟨Z2764,(R Z7027 u104 104),Z2764,Z2764⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4330,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5414 u26 26) u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2198,(R Z6362 u28 28),Z2198,Z2198⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4842 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1478,Z5565,Z1478,Z1478⟩,⟨(R u62 Z2354 62),Z6602,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,(R (R Z7743 u28 28) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5150 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1695 65),(R Z5800 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),(R Z6839 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3670⟩,⟨⟨Z942,(R (R Z5327 u26 26) u90 90),Z942,Z942⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R u119 Z2863 119),Z7100,(R u119 Z2863 119),(R u119 Z2863 119)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4022 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R (R Z5351 u26 26) u90 90),Z1046,Z1046⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6151 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2959 121),(R Z7153 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4599 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1282 u90 90),Z5450,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2257,Z6414,Z2257,Z2257⟩,⟨(R u119 Z3257 119),Z7548,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4885 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1562,Z5668,Z1562,Z1562⟩,⟨Z2415,Z6692,Z2415,Z2415⟩,Z3528⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5859,Z1746,Z1746⟩,⟨(R u119 (R u116 Z2645 116) 119),(R Z6890 u88 88),(R u119 (R u116 Z2645 116) 119),(R u119 (R u116 Z2645 116) 119)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4264 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1080,(R (R Z5380 u26 26) u90 90),Z1080,Z1080⟩,⟨(R (R Z2054 u38 38) u56 56),Z6208,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),Z7220,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4766 u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1377,Z5489,Z1377,Z1377⟩,⟨(R (R Z2293 u76 76) u107 107),Z6468,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3357,Z7598,Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1591,Z5696,Z1591,Z1591⟩,⟨Z2459,Z6744,Z2459,Z2459⟩,Z3594⟩,⟨⟨(R u65 Z845 65),(R Z5226 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),Z5978,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4290 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5398 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2159,Z6268,Z2159,Z2159⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7273 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z334,(R Z4801 u76 76),Z334,Z334⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5530,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2325,(R Z6524 u88 88),Z2325,Z2325⟩,⟨Z3427,(R Z7698 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z5095 u84 84),Z615,Z615⟩,⟨Z1633,Z5772,Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z6799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R Z913 u84 84),(R (R Z5313 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1842 u52 52),(R Z6012 u104 104),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2790 62),Z7044,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3839⟩⟩,⟨⟨⟨Z156,Z4399,Z156,Z156⟩,⟨Z1193,(R Z5422 u107 107),Z1193,Z1193⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R u62 Z3181 62),Z7505,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4859 u76 76) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1485,Z5582,Z1485,Z1485⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6620,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3489,(R (R Z7749 u28 28) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z705,(R (R Z5158 u84 84) u107 107),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5809 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R (R Z6843 u28 28) u104 104),Z2585,Z2585⟩,Z3696⟩,⟨⟨(R Z964 u84 84),(R (R Z5332 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z6078,Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z7114,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R (R Z5356 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6156,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7163 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4635,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,Z5468,Z1358,Z1358⟩,⟨Z2261,Z6426,Z2261,Z2261⟩,⟨Z3319,Z7561,Z3319,Z3319⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1578,(R Z5673 u107 107),Z1578,Z1578⟩,⟨Z2430,(R Z6720 u88 88),Z2430,Z2430⟩,Z3546⟩,⟨⟨(R u80 (R (R Z806 u76 76) u78 78) 80),(R (R Z5203 u26 26) u90 90),(R u80 (R (R Z806 u76 76) u78 78) 80),(R u80 (R (R Z806 u76 76) u78 78) 80)⟩,⟨(R u102 Z1755 102),(R Z5910 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u119 Z2652 119),Z6894,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4274 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1092,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1092,Z1092⟩,⟨(R u57 Z2089 57),(R Z6216 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z7241 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1386,Z5495,Z1386,Z1386⟩,⟨Z2299,(R (R Z6496 u28 28) u88 88),Z2299,Z2299⟩,⟨Z3375,(R Z7613 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z548,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z548,Z548⟩,⟨Z1597,(R Z5753 u107 107),Z1597,Z1597⟩,⟨(R u80 Z2484 80),(R Z6753 u88 88),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3610⟩,⟨⟨(R u65 Z853 65),Z5235,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z5988 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,Z6978,Z2738,Z2738⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4297 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R Z5403 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,Z6280,Z2175,Z2175⟩,⟨(R u116 Z3106 116),Z7287,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4807 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1458,(R Z5553 u107 107),Z1458,Z1458⟩,⟨Z2336,(R Z6554 u28 28),Z2336,Z2336⟩,⟨Z3437,(R (R Z7723 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z641,(R Z5100 u84 84),Z641,Z641⟩,⟨(R (R Z1654 u88 88) u128 128),Z5788,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩,⟨⟨Z917,(R (R (R Z5318 u26 26) u90 90) u107 107),Z917,Z917⟩,⟨(R u116 Z1852 116),Z6018,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u119 Z2854 119) 120),Z7049,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,Z3859⟩⟩,⟨⟨⟨Z162,(R Z4478 u107 107),Z162,Z162⟩,⟨(R Z1206 u56 56),Z5429,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,(R Z6384 u104 104),Z2245,Z2245⟩,⟨(R u126 Z3198 126),(R (R Z7517 u88 88) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4864 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,Z5616,Z1496,Z1496⟩,⟨(R u126 Z2386 126),Z6638,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,(R (R Z7759 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5164 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1714,Z5818,Z1714,Z1714⟩,⟨(R u116 Z2602 116),Z6856,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3712⟩,⟨⟨Z969,(R (R Z5336 u26 26) u90 90),Z969,Z969⟩,⟨(R u102 Z1903 102),Z6114,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2947 57),(R Z7124 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5343 u26 26) u90 90) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u102 Z1957 102),(R Z6126 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2952 121),(R Z7133 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z189 u76 76),Z4509,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1253 57),Z5436,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2250,Z6404,Z2250,Z2250⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7527 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4872 u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),Z5642,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2404,Z6658,Z2404,Z2404⟩,⟨Z3512,(R Z7823 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5188 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1732,Z5837,Z1732,Z1732⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6874 u104 104),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4189 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,(R (R Z5362 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z6184,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7203,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4691,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1368,(R Z5475 u107 107),Z1368,Z1368⟩,⟨Z2280,Z6436,Z2280,Z2280⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z500,(R Z5065 u84 84),Z500,Z500⟩,⟨Z1583,Z5681,Z1583,Z1583⟩,⟨(R Z2448 u107 107),Z6735,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3574⟩,⟨⟨Z811,Z5212,Z811,Z811⟩,⟨Z1771,Z5960,Z1771,Z1771⟩,⟨(R u116 Z2695 116),Z6903,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5390 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6240,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R (R Z7252 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1391,Z5511,Z1391,Z1391⟩,⟨Z2313,(R Z6510 u88 88),Z2313,Z2313⟩,⟨Z3386,(R (R Z7633 u28 28) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1603,(R Z5759 u107 107),Z1603,Z1603⟩,⟨(R u57 Z2509 57),(R Z6759 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨Z877,Z5254,Z877,Z877⟩,⟨Z1823,Z5998,Z1823,Z1823⟩,⟨(R u119 Z2757 119),(R Z6997 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5410 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,(R Z6358 u88 88),Z2188,Z2188⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4839 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1471 u30 30),Z5561,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2347,(R Z6584 u104 104),Z2347,Z2347⟩,⟨Z3447,(R Z7737 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z651,(R Z5128 u84 84),Z651,Z651⟩,⟨(R u65 Z1689 65),(R Z5796 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6832 u88 88),Z2560,Z2560⟩,Z3661⟩,⟨⟨Z935,(R (R Z5323 u26 26) u90 90),Z935,Z935⟩,⟨(R u116 Z1860 116),Z6046,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u119 Z2859 119) 120),Z7091,(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R (R Z5347 u26 26) u90 90),Z1032,Z1032⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6144,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z7145,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4590 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),Z5446,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z6410 u28 28),Z2254,Z2254⟩,⟨(R Z3234 u64 64),(R Z7541 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4879 u76 76),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1554,Z5665,Z1554,Z1554⟩,⟨Z2411,(R Z6678 u104 104),Z2411,Z2411⟩,Z3521⟩,⟨⟨(R u71 Z746 71),(R (R Z5195 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1739 102),Z5846,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u119 (R u116 Z2640 116) 119),Z6887,(R u119 (R u116 Z2640 116) 119),(R u119 (R u116 Z2640 116) 119)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4259 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R Z5376 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6194 u28 28),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z3019 57),Z7211,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4754 u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1373,Z5481,Z1373,Z1373⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6452 u88 88),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3352,(R (R Z7592 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z519,(R Z5071 u84 84),Z519,Z519⟩,⟨Z1588,Z5689,Z1588,Z1588⟩,⟨(R Z2452 u107 107),Z6740,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3589⟩,⟨⟨(R u1 Z828 1),Z5216,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,Z5968,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6913,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4286 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5395 u26 26) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2147,(R Z6256 u28 28),Z2147,Z2147⟩,⟨(R Z3069 u107 107),Z7261,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5519,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2320,(R Z6518 u88 88),Z2320,Z2320⟩,⟨Z3422,(R (R Z7690 u28 28) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z603 14),(R Z5090 u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5766,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6795 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨Z909,Z5273,Z909,Z909⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨(R Z2770 u118 118),Z7031,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4367,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5417 u26 26) u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2200,Z6366,Z2200,Z2200⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7494,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4843 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1479,Z5566,Z1479,Z1479⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6604,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3455,(R Z7744 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5152 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5801 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),(R Z6840 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3689⟩,⟨⟨Z943,(R (R Z5328 u26 26) u90 90),Z943,Z943⟩,⟨Z1888,(R Z6058 u88 88),Z1888,Z1888⟩,⟨(R u119 Z2866 119),(R Z7102 u104 104),(R u119 Z2866 119),(R u119 Z2866 119)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4035 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R (R Z5353 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1977,(R Z6152 u104 104),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z7154,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z5453,Z1341,Z1341⟩,⟨Z2258,Z6416,Z2258,Z2258⟩,⟨(R Z3260 u128 128),Z7549,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4887 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1566,Z5670,Z1566,Z1566⟩,⟨Z2418,Z6713,Z2418,Z2418⟩,Z3531⟩,⟨⟨(R u80 Z794 80),(R (R Z5200 u26 26) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u102 Z1749 102),Z5868,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u119 (R u116 Z2646 116) 119),(R Z6891 u28 28),(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4265 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5381 u26 26) u90 90),Z1082,Z1082⟩,⟨(R Z2055 u56 56),Z6210,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),Z7223,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4767 u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨(R Z2294 u76 76),Z6472,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3359,Z7605,Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1592,Z5701,Z1592,Z1592⟩,⟨(R Z2475 u64 64),Z6745,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3595⟩,⟨⟨(R u65 Z847 65),Z5228,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5980,Z1814,Z1814⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6963,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4291 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5399 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2162,Z6272,Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),Z7274,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4803 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5542 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2330,(R Z6544 u28 28),Z2330,Z2330⟩,⟨Z3428,(R (R Z7713 u88 88) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z625,(R Z5096 u84 84),Z625,Z625⟩,⟨(R u80 Z1635 80),Z5774,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2538 121),(R Z6801 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3641⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5314 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1846,Z6014,Z1846,Z1846⟩,⟨(R (R Z2795 u38 38) u56 56),Z7045,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3841⟩⟩,⟨⟨⟨Z158,Z4406,Z158,Z158⟩,⟨Z1199,Z5423,Z1199,Z1199⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨(R u62 Z3189 62),Z7508,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4860 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1487,Z5583,Z1487,Z1487⟩,⟨(R u126 Z2377 126),Z6632,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3491,(R Z7750 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5159 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5810 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u52 52),(R Z6844 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3707⟩,⟨⟨(R Z966 u84 84),(R (R Z5333 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1899 102),(R Z6084 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2942 57),(R (R Z7118 u28 28) u88 88),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R (R Z5357 u26 26) u90 90),Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z6172,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R Z7164 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4643,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨Z2262,Z6428,Z2262,Z2262⟩,⟨Z3321,(R Z7568 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5058 u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1579,(R Z5674 u107 107),Z1579,Z1579⟩,⟨Z2431,(R Z6721 u28 28),Z2431,Z2431⟩,Z3547⟩,⟨⟨(R u80 (R (R Z807 u76 76) u78 78) 80),(R (R Z5204 u26 26) u90 90),(R u80 (R (R Z807 u76 76) u78 78) 80),(R u80 (R (R Z807 u76 76) u78 78) 80)⟩,⟨(R u102 Z1756 102),Z5922,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u119 Z2657 119),Z6895,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4275 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2095 57),Z6218,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z7244 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1387,Z5498,Z1387,Z1387⟩,⟨Z2304,(R Z6498 u88 88),Z2304,Z2304⟩,⟨Z3380,Z7614,Z3380,Z3380⟩⟩,⟨⟨Z550,(R (R (R Z5080 u26 26) u84 84) u90 90),Z550,Z550⟩,⟨Z1598,(R Z5754 u107 107),Z1598,Z1598⟩,⟨(R u80 Z2487 80),(R Z6754 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3611⟩,⟨⟨(R u65 Z854 65),(R Z5238 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5990 u28 28),Z1818,Z1818⟩,⟨(R Z2740 u55 55),(R (R Z6982 u28 28) u88 88),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3789⟩⟩,⟨⟨⟨Z88,(R (R Z4298 u26 26) u90 90),Z88,Z88⟩,⟨(R u7 Z1141 7),(R (R Z5404 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6284,Z2177,Z2177⟩,⟨(R u116 Z3117 116),(R Z7310 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4811 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R Z5555 u107 107),Z1461,Z1461⟩,⟨Z2342,(R Z6556 u28 28),Z2342,Z2342⟩,⟨Z3439,(R Z7727 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z644,(R Z5101 u84 84),Z644,Z644⟩,⟨Z1659,(R Z5790 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6813 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨Z921,(R (R Z5319 u26 26) u90 90),Z921,Z921⟩,⟨Z1853,Z6020,Z1853,Z1853⟩,⟨(R u120 (R u119 Z2855 119) 120),Z7082,(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,Z3860⟩⟩,⟨⟨⟨Z163,Z4486,Z163,Z163⟩,⟨(R Z1207 u56 56),Z5430,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2246,Z6386,Z2246,Z2246⟩,⟨(R u126 Z3199 126),(R Z7518 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4866 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1497,(R Z5624 u107 107),Z1497,Z1497⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6639,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3501,(R (R Z7760 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z5168 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,Z5819,Z1715,Z1715⟩,⟨(R Z2611 u118 118),(R Z6858 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3713⟩,⟨⟨Z971,(R (R Z5338 u26 26) u90 90),Z971,Z971⟩,⟨(R u102 Z1905 102),Z6116,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2948 57),(R Z7128 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3895 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5344 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u102 Z1959 102),(R Z6128 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2953 121),(R Z7134 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4566,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1254 57),Z5441,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2251,(R Z6406 u88 88),Z2251,Z2251⟩,⟨Z3211,(R Z7528 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4874 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),Z5652,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z6664,Z2406,Z2406⟩,Z3515⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5189 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1734 u38 38),Z5839,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6878,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4190 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1073,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1073,Z1073⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6188,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7204 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4719,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1369,(R Z5476 u107 107),Z1369,Z1369⟩,⟨Z2282,Z6438,Z2282,Z2282⟩,⟨Z3339,(R Z7589 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z503,(R Z5066 u84 84),Z503,Z503⟩,⟨Z1584,Z5683,Z1584,Z1584⟩,⟨(R Z2449 u107 107),(R Z6737 u88 88),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3575⟩,⟨⟨(R u1 Z814 1),(R Z5213 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6905,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4281 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R (R Z5391 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6244,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),(R Z7253 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1392,(R Z5512 u107 107),Z1392,Z1392⟩,⟨Z2316,(R Z6512 u88 88),Z2316,Z2316⟩,⟨Z3388,(R Z7639 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1604,(R Z5760 u107 107),Z1604,Z1604⟩,⟨(R u57 Z2512 57),Z6760,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3617⟩,⟨⟨(R Z885 u26 26),Z5257,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1825,Z6000,Z1825,Z1825⟩,⟨(R u119 Z2758 119),(R Z7017 u104 104),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4311 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5411 u26 26) u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2194,(R Z6359 u88 88),Z2194,Z2194⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7357 u28 28) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4840 u76 76) u107 107),Z387,Z387⟩,⟨(R Z1472 u30 30),Z5562,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,Z6586,Z2348,Z2348⟩,⟨Z3451,(R Z7741 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z657 14),(R Z5137 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1692 65),(R Z5797 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2566,(R (R Z6834 u88 88) u104 104),Z2566,Z2566⟩,Z3663⟩,⟨⟨Z938,(R (R Z5325 u26 26) u90 90),Z938,Z938⟩,⟨(R u116 Z1864 116),Z6052,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u119 Z2860 119) 120),(R Z7096 u88 88),(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5348 u26 26) u90 90),Z1038,Z1038⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6148,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7147 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),Z5448,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z6411 u28 28),Z2255,Z2255⟩,⟨(R u119 Z3254 119),Z7542,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u14 Z451 14),(R Z4882 u76 76),(R u14 Z451 14),(R u14 Z451 14)⟩,⟨Z1557,Z5666,Z1557,Z1557⟩,⟨Z2412,(R Z6680 u104 104),Z2412,Z2412⟩,Z3522⟩,⟨⟨(R u71 Z748 71),(R (R Z5196 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1743 102),Z5852,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u116 Z2642 116),Z6888,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4260 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R Z5377 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z2052 u38 38),Z6198,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3020 57),(R Z7216 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1375,Z5487,Z1375,Z1375⟩,⟨(R (R Z2291 u76 76) u107 107),Z6460,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3353,(R Z7593 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z531,(R Z5072 u84 84),Z531,Z531⟩,⟨Z1589,Z5691,Z1589,Z1589⟩,⟨(R Z2453 u107 107),Z6741,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3591⟩,⟨⟨(R u65 Z840 65),Z5217,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z5974,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6949 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4287 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5396 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2151,Z6260,Z2151,Z2151⟩,⟨Z3071,(R Z7267 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5524,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2321,(R Z6520 u88 88),Z2321,Z2321⟩,⟨Z3424,(R (R (R Z7692 u28 28) u88 88) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z609 14),(R Z5092 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5767,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R Z6796 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3632⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5285,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u62 Z2777 62),Z7040,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩⟩,⟨⟨⟨Z141,Z4390,Z141,Z141⟩,⟨Z1183,Z5419,Z1183,Z1183⟩,⟨Z2207,Z6368,Z2207,Z2207⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7497,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4847 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1481,Z5571,Z1481,Z1481⟩,⟨(R u62 Z2360 62),(R Z6610 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,(R Z7745 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5155 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1700 65),(R Z5805 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2583 u52 52),(R Z6841 u28 28),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3690⟩,⟨⟨Z958,(R (R Z5330 u26 26) u90 90),Z958,Z958⟩,⟨(R Z1893 u38 38),(R Z6060 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u119 Z2877 119),Z7103,(R u119 Z2877 119),(R u119 Z2877 119)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1051,Z1051⟩,⟨(R u7 Z1981 7),Z6154,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z7155,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4615 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1352,(R Z5464 u107 107),Z1352,Z1352⟩,⟨Z2259,Z6422,Z2259,Z2259⟩,⟨Z3317,(R Z7557 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4888 u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1568,Z5671,Z1568,Z1568⟩,⟨Z2427,Z6717,Z2427,Z2427⟩,Z3534⟩,⟨⟨(R u80 Z804 80),(R (R Z5201 u26 26) u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u102 Z1750 102),Z5890,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2647 116),Z6892,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R (R Z4266 u26 26) u90 90),Z35,Z35⟩,⟨Z1088,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1088,Z1088⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z7227 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,Z5493,Z1384,Z1384⟩,⟨Z2295,(R Z6476 u104 104),Z2295,Z2295⟩,⟨Z3372,(R Z7607 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1594,Z5704,Z1594,Z1594⟩,⟨(R (R Z2477 u16 16) u64 64),Z6750,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3596⟩,⟨⟨(R u65 Z849 65),Z5231,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),Z5984,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,Z6964,Z2719,Z2719⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4292 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z6276 u104 104),Z2164,Z2164⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7275,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4804 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5550,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R Z6548 u28 28),Z2332,Z2332⟩,⟨Z3430,(R Z7714 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z637,(R Z5097 u84 84),Z637,Z637⟩,⟨(R u80 Z1638 80),Z5775,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2541 121),Z6802,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R Z915 u90 90),(R (R Z5315 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1847 116),Z6015,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u119 Z2852 119) 120),Z7046,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,Z3854⟩⟩,⟨⟨⟨Z159,Z4407,Z159,Z159⟩,⟨Z1203,Z5424,Z1203,Z1203⟩,⟨Z2243,Z6380,Z2243,Z2243⟩,⟨(R u62 Z3191 62),(R (R Z7512 u28 28) u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4861 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,Z5586,Z1490,Z1490⟩,⟨(R u126 Z2380 126),(R Z6634 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3495,(R Z7751 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5161 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5816 u107 107),Z1706,Z1706⟩,⟨(R u116 Z2589 116),(R Z6845 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3708⟩,⟨⟨(R Z967 u84 84),(R (R Z5334 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1900 102),Z6086,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2945 57),(R Z7121 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4131 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R (R Z5358 u26 26) u90 90),Z1064,Z1064⟩,⟨(R u7 Z1992 7),Z6178,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7167,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z247,Z4659,Z247,Z247⟩,⟨(R Z1363 u28 28),Z5472,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2264,(R Z6430 u104 104),Z2264,Z2264⟩,⟨Z3322,(R (R Z7578 u28 28) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z493,(R Z5059 u84 84),Z493,Z493⟩,⟨Z1580,(R Z5678 u107 107),Z1580,Z1580⟩,⟨Z2437,Z6727,Z2437,Z2437⟩,Z3550⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R (R Z5206 u26 26) u90 90),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨(R u102 Z1757 102),Z5930,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u119 Z2658 119),(R Z6896 u104 104),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4276 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5386 u26 26) u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),Z6220,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),(R Z7245 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨Z2306,(R Z6500 u88 88),Z2306,Z2306⟩,⟨Z3382,Z7615,Z3382,Z3382⟩⟩,⟨⟨Z555,(R (R (R Z5081 u26 26) u84 84) u90 90),Z555,Z555⟩,⟨Z1600,(R Z5755 u107 107),Z1600,Z1600⟩,⟨(R u80 Z2493 80),Z6755,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3613⟩,⟨⟨(R u65 Z856 65),Z5239,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z5992 u28 28),Z1819,Z1819⟩,⟨(R Z2741 u55 55),(R Z6988 u88 88),(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4299 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5406 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z6350,Z2183,Z2183⟩,⟨(R Z3120 u128 128),Z7313,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4816 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1464,(R Z5558 u107 107),Z1464,Z1464⟩,⟨Z2344,(R Z6560 u28 28),Z2344,Z2344⟩,⟨Z3443,(R Z7733 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z646 u78 78),(R Z5103 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5791 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6814,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩,⟨⟨Z924,(R (R Z5320 u26 26) u90 90),Z924,Z924⟩,⟨(R u116 Z1854 116),Z6029,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u119 Z2856 119) 120),(R Z7084 u88 88),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,Z3861⟩⟩,⟨⟨⟨Z164,Z4490,Z164,Z164⟩,⟨(R Z1208 u56 56),Z5433,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2247,Z6390,Z2247,Z2247⟩,⟨(R u126 Z3205 126),(R Z7522 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4868 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,Z5626,Z1498,Z1498⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6642,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3505,(R Z7798 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z5171 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,Z5821,Z1720,Z1720⟩,⟨Z2613,Z6859,Z2613,Z2613⟩,Z3715⟩,⟨⟨Z973,(R (R Z5339 u26 26) u90 90),Z973,Z973⟩,⟨Z1914,Z6118,Z1914,Z1914⟩,⟨(R u121 Z2949 121),(R Z7129 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3903 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5345 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u102 Z1968 102),(R Z6130 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2954 121),Z7138,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4574,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),Z5444,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,(R Z6408 u88 88),Z2252,Z2252⟩,⟨(R (R Z3232 u55 55) u64 64),Z7532,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4875 u76 76) u107 107),Z436,Z436⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5663 u107 107),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2407,(R Z6674 u104 104),Z2407,Z2407⟩,Z3517⟩,⟨⟨(R u71 Z742 71),(R (R Z5193 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u38 38),Z5842,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2637 u52 52),Z6884,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4191 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,(R (R Z5374 u26 26) u90 90),Z1074,Z1074⟩,⟨(R u71 Z2021 71),(R Z6190 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7205 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1370,(R Z5479 u107 107),Z1370,Z1370⟩,⟨Z2285,Z6440,Z2285,Z2285⟩,⟨Z3341,(R Z7590 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z514,(R Z5067 u84 84),Z514,Z514⟩,⟨Z1585,Z5685,Z1585,Z1585⟩,⟨(R Z2450 u107 107),(R Z6738 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3577⟩,⟨⟨(R u1 Z817 1),Z5214,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z5964,Z1779,Z1779⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6906 u88 88),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4283 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z5392 u26 26) u90 90),Z1119,Z1119⟩,⟨(R Z2131 u107 107),Z6248,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3057 121),(R Z7254 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,Z5513,Z1393,Z1393⟩,⟨Z2318,(R (R Z6514 u88 88) u104 104),Z2318,Z2318⟩,⟨Z3390,(R (R Z7647 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1605,Z5761,Z1605,Z1605⟩,⟨(R u57 Z2515 57),(R Z6769 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3618⟩,⟨⟨Z887,Z5270,Z887,Z887⟩,⟨Z1827,Z6002,Z1827,Z1827⟩,⟨(R u119 Z2761 119),Z7018,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4312 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5413 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,(R Z6360 u88 88),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7359 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4841 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1476,Z5564,Z1476,Z1476⟩,⟨(R u62 Z2351 62),Z6592,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,(R Z7742 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z5148 u84 84) u107 107),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u65 Z1694 65),(R Z5798 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,(R Z6835 u88 88),Z2579,Z2579⟩,Z3665⟩,⟨⟨Z940,(R (R Z5326 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1866 u104 104),Z6054,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u119 Z2862 119),(R Z7097 u28 28),(R u119 Z2862 119),(R u119 Z2862 119)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4014 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R (R Z5350 u26 26) u90 90),Z1044,Z1044⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6149 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2958 121),Z7152,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4597 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),Z5449,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R Z6412 u28 28),Z2256,Z2256⟩,⟨(R u119 Z3255 119),(R Z7547 u104 104),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4883 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1560,Z5667,Z1560,Z1560⟩,⟨Z2413,Z6690,Z2413,Z2413⟩,Z3524⟩,⟨⟨(R u71 Z749 71),(R (R Z5198 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1744 102),Z5858,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u119 (R u116 Z2644 116) 119),Z6889,(R u119 (R u116 Z2644 116) 119),(R u119 (R u116 Z2644 116) 119)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4263 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5378 u26 26) u90 90),Z1079,Z1079⟩,⟨(R (R Z2053 u38 38) u56 56),Z6200,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3021 57),(R Z7217 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4761 u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1376,Z5488,Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u107 107),Z6464,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1590,Z5692,Z1590,Z1590⟩,⟨Z2454,(R Z6743 u104 104),Z2454,Z2454⟩,Z3593⟩,⟨⟨(R u65 Z843 65),Z5218,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z5976,Z1791,Z1791⟩,⟨(R u116 Z2706 116),Z6955,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4288 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),(R (R Z5397 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2157,Z6264,Z2157,Z2157⟩,⟨(R (R Z3092 u52 52) u64 64),Z7268,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5527,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2322,(R Z6522 u88 88),Z2322,Z2322⟩,⟨Z3425,(R (R Z7693 u28 28) u88 88),Z3425,Z3425⟩⟩,⟨⟨Z612,(R (R Z5093 u84 84) u107 107),Z612,Z612⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5769,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6798,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5298,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R Z6010 u104 104),Z1836,Z1836⟩,⟨(R u62 Z2781 62),(R Z7043 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3837⟩⟩,⟨⟨⟨Z155,Z4392,Z155,Z155⟩,⟨Z1187,Z5421,Z1187,Z1187⟩,⟨Z2210,Z6370,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7502 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4848 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1484,Z5573,Z1484,Z1484⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6612 u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3458,(R Z7748 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5156 u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1701 65),(R Z5806 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2584 u52 52),(R Z6842 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3691⟩,⟨⟨Z961,(R (R (R Z5331 u26 26) u90 90) u107 107),Z961,Z961⟩,⟨(R Z1894 u38 38),Z6068,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2938 57),(R Z7108 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4043 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,(R (R Z5355 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u7 Z1984 7),Z6155,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z7158 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4627,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1353,Z5467,Z1353,Z1353⟩,⟨Z2260,Z6424,Z2260,Z2260⟩,⟨Z3318,(R Z7558 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4900 u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1574,(R Z5672 u107 107),Z1574,Z1574⟩,⟨Z2429,Z6719,Z2429,Z2429⟩,Z3545⟩,⟨⟨(R u80 (R (R Z805 u76 76) u78 78) 80),(R (R Z5202 u26 26) u90 90),(R u80 (R (R Z805 u76 76) u78 78) 80),(R u80 (R (R Z805 u76 76) u78 78) 80)⟩,⟨(R u102 Z1751 102),Z5898,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2649 116),Z6893,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4267 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1089,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1089,Z1089⟩,⟨(R u57 Z2086 57),(R Z6214 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R (R Z7238 u28 28) u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨Z2297,Z6484,Z2297,Z2297⟩,⟨Z3373,Z7612,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1595,Z5707,Z1595,Z1595⟩,⟨(R (R Z2480 u16 16) u64 64),Z6751,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3609⟩,⟨⟨(R u65 Z851 65),Z5234,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R Z5986 u88 88),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2729,(R Z6972 u28 28),Z2729,Z2729⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4295 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z6278,Z2173,Z2173⟩,⟨(R u116 Z3105 116),(R Z7283 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4805 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,(R Z5551 u107 107),Z1447,Z1447⟩,⟨Z2334,(R (R Z6552 u28 28) u104 104),Z2334,Z2334⟩,⟨Z3434,(R Z7715 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z638,(R Z5098 u84 84),Z638,Z638⟩,⟨(R u80 Z1644 80),Z5785,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5317 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,Z6016,Z1848,Z1848⟩,⟨(R u120 (R u119 Z2853 119) 120),(R Z7048 u104 104),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,Z3858⟩⟩,⟨⟨⟨Z161,Z4408,Z161,Z161⟩,⟨(R Z1205 u56 56),Z5427,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2244,(R Z6382 u104 104),Z2244,Z2244⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7515 u88 88),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4862 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,Z5597,Z1495,Z1495⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6636 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3498,(R (R Z7754 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5163 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨(R u116 Z2590 116),Z6852,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3710⟩,⟨⟨(R Z968 u84 84),(R (R Z5335 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1902 102),Z6108,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2946 57),(R (R Z7123 u88 88) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4154 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,(R (R Z5359 u26 26) u90 90),Z1067,Z1067⟩,⟨(R u7 Z1995 7),Z6180,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7178 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z270 u38 38),Z4667,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1364 u28 28),(R Z5473 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2268,(R Z6432 u104 104),Z2268,Z2268⟩,⟨Z3326,(R Z7581 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z496,(R Z5060 u84 84),Z496,Z496⟩,⟨Z1581,(R Z5679 u107 107),Z1581,Z1581⟩,⟨Z2441,Z6731,Z2441,Z2441⟩,Z3551⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5207 u26 26) u90 90),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1762,Z5942,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6897,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z6222,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),(R Z7248 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,Z5502,Z1389,Z1389⟩,⟨Z2308,(R Z6506 u88 88),Z2308,Z2308⟩,⟨Z3384,(R Z7623 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z561,(R (R (R Z5082 u26 26) u84 84) u90 90),Z561,Z561⟩,⟨Z1601,(R Z5756 u107 107),Z1601,Z1601⟩,⟨(R (R Z2501 u104 104) u128 128),Z6756,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3614⟩,⟨⟨Z859,Z5242,Z859,Z859⟩,⟨Z1820,Z5994,Z1820,Z1820⟩,⟨Z2744,(R Z6994 u28 28),Z2744,Z2744⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4300 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5407 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6352,Z2185,Z2185⟩,⟨Z3124,(R Z7322 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4817 u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),Z5559,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2345,Z6576,Z2345,Z2345⟩,⟨Z3445,(R Z7734 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z647 u78 78),(R Z5107 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5792 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z6818 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩,⟨⟨Z926,(R (R Z5321 u26 26) u90 90),Z926,Z926⟩,⟨(R u116 Z1858 116),Z6030,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u119 Z2857 119) 120),(R Z7085 u28 28),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,Z3862⟩⟩,⟨⟨⟨Z166,Z4498,Z166,Z166⟩,⟨Z1235,(R Z5434 u107 107),Z1235,Z1235⟩,⟨Z2248,Z6392,Z2248,Z2248⟩,⟨(R u126 Z3206 126),(R Z7524 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4869 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,Z5631,Z1499,Z1499⟩,⟨Z2401,Z6644,Z2401,Z2401⟩,⟨Z3506,Z7799,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5176 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1726,Z5827,Z1726,Z1726⟩,⟨Z2629,(R Z6864 u104 104),Z2629,Z2629⟩,Z3716⟩,⟨⟨Z976,(R (R Z5340 u26 26) u90 90),Z976,Z976⟩,⟨Z1923,Z6120,Z1923,Z1923⟩,⟨(R u121 Z2950 121),(R Z7130 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32981 ok32981)
